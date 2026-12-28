import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1b432863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b435865) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1622bc5588f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x19623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639471863)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba36c668cb)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746689d)) (.fork (leaf 0x16224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0x17a2844e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbd5732e4)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda1ac32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635c698c3)) (.fork (leaf 0x105177) (leaf 0x12b826))) (.fork (.fork (leaf 0x109145) (leaf 0x6604c)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0xde1b43584b) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722d452835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2b45288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be35c4f897)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x2022043f87d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15222414809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459833) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2cc53837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635469893)) (.fork (leaf 0xee19c2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7)) (.fork (leaf 0x1622bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10613f) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45582d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644a889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5788f)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11e23445883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b839) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d895) (leaf 0x125643484))) (.fork (.fork (leaf 0xce19431843) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2f45682d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xb255d2b8)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1be36c4f89b)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3646b857)) (.fork (leaf 0x2022043e841) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c457831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc357f23c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10e1c5)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc53897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d81b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11d80a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x120890))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c69893)) (.fork (leaf 0x10a177) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7506a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb956b236)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d44a835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15a2944682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb155b2b4)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c428831) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14227c4e89b)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x2022043f861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11e88c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1b23542c855)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4e01c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11b806)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2e45a835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12e25449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3544e895)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc05792f0)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da394568a5)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0x20220438841) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc3d802fe)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x20238460881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0x121892))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4e899) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23544c859)) (.fork (leaf 0x15626c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1cc32835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca29451825) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235469855)) (.fork (leaf 0x1021f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x120810))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x15226444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc5d8b3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x6704e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c698cb)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2b45282d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6789f)) (.fork (leaf 0x16626c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ee35c5b897)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1822c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e80c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x10f1cb)) (.fork (leaf 0xe21bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc59897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b635469853)) (.fork (leaf 0x1ee1dc33857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x87)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2c45682d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc6d8d3)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d44e895)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea35469855)) (.fork (leaf 0x1021fc3783f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b817) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e434859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbbd702de)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c6589b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x1da2b44682d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10915d) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f636c5d89b)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043c861) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10a163) (leaf 0xc357f2fc)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622bc568ab)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc59837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x85)) (.fork (leaf 0x17e2c45782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39471865)) (.fork (leaf 0x1722644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be33c4f88f)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11d88a)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1922a444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b44682d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ba36c4e89b)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc2d7e23c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda19422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635469893)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d232462889)) (.fork (leaf 0xde1b435863) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c45682d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108a0f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc4f897)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc0d7a2f2)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235464859)) (.fork (leaf 0x15623c45883) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1a233c668cb)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbcd722e2)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc558a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11a804)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xc4581300)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fa17ac8df0e3e16f42ba42f38e320bc6541875085df23740b442ed95a60bac59f832285d70c9c56942e9832a137a173cacd12b6170c2f842e5950a1d42170c1750e22197432a42d794ce293216acacf0cf61b52167c39b072e05aa162c1ad159d0b0e0048a9f143229f455c42c1912e2e6c44d42bf95ae294c5d58a4e857b268c4d281688577229c450816c85730f5c24a42b78bea2b32159c905120e05b2158c5f915990abe33d89a50ca90ab656786df17061b62155c4c309150aa6245834b0692059a153c89915a50a961a3834502cd0a867aa8f6483ab07546e7429f83aa3732149c1d51b950a360ea8dc8851707546e340f781ee33aa144c0f719d10a0e07b8ce6850303dc672427f81ee338a0cfc19f19b909f60cf8cda84f7067c66c4279833e335a13ac19f19a906860d08cbe84db068465e4269834232ea12bc1a1197109560d08cb684a7076462c425183b2315a121c1d918a909060ec8c52846b070461b41c7838e309a119c1c71849073e0e78c1883db073c60b41a3981207b40d18bfa845b07b45fb42199596207210bcac5059d02565648094841725045d189448413234c4ba893e840f2b3c23086750db90816569845505c60c7a101c6330c6a2b8a100c7fb13ee270a0ffc7fb13ee20da0fec1710b0223242ba41fb9bc2378c0fbc81b05ca2b4a0eacdc3000237120e2c75f0ec21d8c3b2816d116a22e457141c383562b3a0aecac90d0205720d4cc2f010630c20d0ccb302ea32d20cfccd10d02334a0ceccc1163e330a07bccdf03023382067c0f71911002e0058c991912066400581d703b232640678c4918b231ac0058c9b190231ca0cccc5d162a317a067cc89187e2c24620400b83ee033c0ec8c5b03ae31340ea8c3d038e30b40cf819d034206a40e1819900163d8c7b08bbc8017002c5e5419983322f620e1c1c317c506a60d48bf083430684600419d833a30420cfc1c5183d033e0ec81d70382071c0e78c6f18e2317c62c8c491896310461c8c27183207ec0d1819f17f22fec5fa8be9019e2f9a0fdcc090c0e30120fbcc8518e507b60f68be502de2f9a0f6c19f17d10766627817f18a1075e0e081d5187507060eb81d90382068c0cf8c0b181a30145fc8bfb17ea2fa40668be683b3073c60d41d7838e30a20eac1d5039e071460e41d5838e30aa0e7cc13000630520e3cc2102e2308a0e2c19d0382303a0cec1a1033a2ffa0d0c1a903422fba0d4c1c303522f820e1c1c3038a3d847af8bba838b002c5e441c383322f5a0e0c19d03462ff20cec1a1033a2fb20d0c1a903422f7a0d4c1a903823d7c7ae8bb88383002c5e341a983322f520d1c19d033e2faa0cec1a1033a2f720d0c1a103463d747ad8bb68347002c5e241a183322f4a0cfc19d17b6067c0d08f591eae2eca0d0c00b1781067e0cc8bce833b06740cf8f5b1eb22ed20cfc00b178506765e8819995922f32005cac5177d00260048b5d0015065e0048b5b001506560048b590015064e0048b57001506460048b4f0015001e0048b39001500160028af3000d06060028af1000d05fe0028aef000d000e0028aed000d00060008aeb000505d60008ae9000505c60008ae7000505be0008ae5000505b65658ac715bd05ae5648ac515b905a65638acb15b5059e5628ac915b1059655b800a82c72a4c00541619522002a0a9c98b0015052e4c4800a828b20d4003413d9066001a09cc831000d04de4178006826320b4003412f9056001a096c829000d04ae41380068253209400341279046001a092c7e70005048e3f1800282431f84001411f8fbe000a08ec7dd0005046e3ed800282331a5400341158d26001a089c691000d04463478006821f1a34003410d8d12001a085c687000d041e3278002820b16bc00340fb8b5a001a07cc5ab000d03d62d4800681e7169c00340f18b4a001a077c5a3000d03b62d0800681d7167c00340e98b3a001a073c56f000503962b6800281c7159c00340e18aca001a06fc563000d03762b0800681b7157c00340d98aba001a06bc55b000d03562ac800681a7155c00340d18a3e000a067c51b0005033628c80028197001c28b80048193001c28a8004818f001c2898004817b001c28880048177001c28780048173001c2868004816f000c2858000816b000c28480008167000c28380008163000c2828000815b000c28180008157000c28080008153002427c800a814f002427b800a814b002427a800a81470024279800a81430024278800a813f138c004409d88e6002204dc2f500090266179800481130ba40024087858a0002040c2c3000101f615f800080f70af4000407782da001203ac169000901c60b3800480df0594002406b82c60012034c1610009019e097800080cb04ac0004063815a0012030c0a90009017e053800480bb0294002405b8146001202cc0a10009015e04f800480ab026c002405380d60002028c0690001013e0338000809b018c000404380be001201fc05d000900e602c8004806f015c002403580a60012019c051000900b60268004805700b4000402980560002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x65c559456b90d62b42194c32915a515a618f8ad28acf293c56b456594a62b5a2b1c009157115865258ad68abf295456b452994a22b5a277ca4d15ad12362468ad684d305c42ba4243801213ba0ccc269159a06646538c9d0c56327a0e7cc5d0ba6317a0ccc529048632246398c790332073a2aec29704dd10de73c84371cf5156e4ab85c30415156617d82fd02cd134e56b8a830e32134a2abcacd0f4a161c15b4549959e05540e14543959a14e41bf453f927e2e844a2453b9a3e1ba4690432387c2059a01fcad3063e0c8c16c803f02d514462888c068487090c64845058a0a3ca2296c5051e4d14a61218c92835306a461944f789ee310a293c1bf0df22b3a292c6d7159d118e4348ad088a3118c2288ae08a4735b43b38d6e8a4335b43b68d6e8a3f256c2228941108205a228ec86d0a7a2b3228dc2ff1281146637b81d302da00140b545179b521f3c6d345159af635b459a8d6e8a2738dc4548e3888c3118450f8ad2836306c4567446994be296c571432584ee09aa172c59905c909462988866846b166430a41d9959e19fc23441d78aa2154c0e0c32515a506860b78526833f19dc3b08754833b2324462816881ef0e641ca8ae0819f38dc19d8e388017067428980f7033e071c66781a104a208d400581c103ae07646578c9d1962317463980cf18be327c61885d91599033e61b8c4b019e317c64f85fd1881033e62c8c4718ae31b464080cf192908d611a8c6718e631f2128cc7304a2320464b800b1961144e6768cf6833b34246838513033a33e2289c1c7199609f4144826d99da33d20e3c26d0a26090c64b81c704a2320a289ccad048632446448cab193e2c6464e4243838e31f463941cf8346318a0e3c1a3046a31a20d1c2430a2614540e381cf0a22068a28ac1a91869144e27b8c448a2314446018555180914465698511180a154c6014511959e30140258c028a1f36d40038db68a1b37bc0028df08a1737f417f8dfe8a133a8c1d18ea48a0f2b4477d8a0d1df1141679284a71e45140e7a281971e8d094e7a680091e9d094611a8c6d04a613dc0eb8c48846b094428181a90469140e27b8c468a0319fc3e1875889ff05440db81b089fb2b3c0dd803d058913ee6b6824f1add13e656b831905de292a27bcc3f0b36310227acc9d193e191c320816c89e738c47218e451c6e38e47158b451c4113c643e887713dd13b633f87c305e513ae03c806c89d3256c56b8a4b1282210418c41ad95a221044ad852f10cd06ae56b8a5314aa237418c406b959e06ac03581ac89cf2b5c531870714a5138e16e82fb058d12e656b88c709711386422831089bf129c515849289bb1d8c3b082ba89b7133c2d885b302d113664548ad089af270c5cb89c489ab02340b544d395ae292c5d38a52891f123c56b44d1808a0c7a253ca65094e2b5a267c61908fa132e312816c898b07740ef8166897329844ca8a54895b17dc56644a9960a084a24fc23902820852215c42b085a05aa24bc3f507e6059a242c44308922b82241c8b3117a05b217fcad5108e0bfc569447d8c3203ac30a447589420f7424a4473847605aa238c6430c8a2b8a237c9f913ea27cc4fb816d0c7a18fc571446d9dc227ec771446b928e2dec4a444698daa2b3a232cad5087e2d0c21c434f89860d3a1d6c57f0be102265678ad3075a117c1ab831f03560224035816a85df237c177445d8e2e1c5422cc83f02d1111646e8444889f2b4408e8445907e2502220c5bd11be250221bc917122205b2218cb23035d0fde1fb8ad4869b0d342db83d688530c8c569441b9a4a34ea20acd6d047e35ba209c6270c520e7a208cacd0c0218242fb42f18cee0bc2207c58d0ead101633e8404881b2b541f4845507c5048e51083e4823b2b4408e812310cd0c9e3e685930e3e0c9a205c5bd11be251a17ac57705e90ebe4ad83ae880f2b3c0d98b250589101654182bd07ff27a45cd89ec87fb1a7c1f3c65f0ca90f961f28ad487a322bc1e843e5886e2d4421d437995aa11541bc420788be081a1f1c43715a90f6e78681931e1d0ece4ad83b287b30f7424943d79076251a1e9ce79073a39ea1e8c62913250f3e3fd89c6879b0cfc24743c99caa39921e3ceaf03223ac21d4cf2f07510efe1f4848a876f2d2424843b587ba12321d9c5b71076251c1d8cbab06210ebe2e18aa51076250a1d6cad308be0c8a1a3c3471e710ea61a38f36874f27d44f98ae2874726141e38ad2874316dc2f942e18d3219ec170439f94fa29d4571437b86f6186a1c3cad1026e04f4432438384ce2cb4131437f959a1ea42da85f286f72d9430e437987aa10da1bbcaa114fa1f2c55c413193ce2ec44f540f581ea04c40b643758b6215d21b9c66702d90dc6252836d83c2123a098cad1026204e4432436b8e1619521b1c4a5091d0c76545831c86c3170c552894486b70d5c56a413181ea04c21abcacf08be0b121a7c1e109290d2e5688867173e21921a3cf33032a3cd21a2c7230e4205a2197c2bd14950c9e541831d8cfe1d4218dc61516ea185a18cc71f0e3a05a2182c30515990c5e56687a90b6a17c204bc5bd0be1006600c8096862b19fc56741b383662b3a189c75b17221d4a188c5b7061f25f44a1430d83ce0992183c8a3114a2b8a182c5f116ea17ba098c13102d90c0e5698895173e224a17ccacd0f520b9a17bc7ff14c2) (ReplayFast.packedGroup 6 0x129424646df8dbe2b52372cad10a72282c2b745958b2a09a2370cacd12c614e456685870f6616b236fc45f07c51b7633f859915161d42365c7a90d95037e07180df0b511b6e56686230b060ada36cc6630d111b5e3d186970f351b56230843a8da325444af83a68d9f118422f84e48d9b19dc3ac46cb8d361e6a362cad709860dc235fca6115ae129c0f0848e8c43163431186208d7314bc0d046b78d4a1a8c0b446b18f7a1f2c1d346ad88fa186407186628d3f0a5413746978d421a7c0b445318a62068234ac13b0b3d1a4e2e78acd0f4a188c2c1895b056d1a4653987ff13810f9e34f83e68d1f2b342c28623056d1a362e78acd12ae161431187a9056d1a2e0b682bb101e1682344c9c7138a1fec334816c826f271409b89be8d0f265c4cc81688d0b1fcc2d746838b1a1d8c337c75b170a1d5a266c4c3099a1582331c9f713f205b232ec47b0cb910c656784310589197625384ee86470f7c191465595ae12940f7848e8ca7129403c836686e30dc456b465185960b1a327c1b703760b3a326c1b7037605aa325c5c704d119265b08acc8c8f26744cf81688c8b25745684125824a04844f2464387a63a0a320c8b315a1179672d8e6e8bc738ec72745df9c22389a287ce111c59142e287850a8bbb35cc6c345bb9ae636322bdc5031ab914666a48d5c8a2f35246b143d187a234ea12ac2551a2d143667e8d1685170954688427999fa3442119c1fb0a2e38f20fdc1fb0a1a38a20fdc1fb046609e41458dd883f707ec70942338a2208cc2f28d9e8a23141c2f18d888a0f14142ef8d748a0b140c2ee8d5e8a07140c2dd8d4a8a070f442bd8d3c87a309fc2888d2684ff095413f8d1284ab09d412a8cfe832325840c883d0880b1bbc0e5851886d71a8c4cc81750cf619841b5437591b615f40b887130b2a0dd21fec0b3015a101217ac1710b160bd21e5c175133e1c841fe43bb954e2012168c3cb077507b61e582d08347068c64681ed0a0e329213ac1a304ea140c64743db87b614122f4c3db0bd1142628485e88c773b7477546399dbe3ba231bcedd1dd118d67628ed28c673b1476846319d260a4a317ce771d0d18b673a8e868c2f39dc74246119cea3a12306ce551ccd182672b8e648c0f38cc72345fd9c6a391a2fcce351c9117de1418e1c83ab364c0ea45f59b2a07522f9cd6b1afd17c66b48d7e8bdf35ac6c0400b801634ca2f6c00b1a61068e2f681a318c917b66308c7a84a73cf412942899e76094a13ecf3d1e8109b679d8f408333066468d422d83323462005c199001634720e3c22d1a0106662f6826d051209f40cc81c7199917b61168d048bd708b468142539e7e094a1a3cf31068d141679085048bd33c7c282452d9e3a14b22f3cf1b0a590f6e77b83da8a133bd41ed44f79de213da14fceef053d0a4e7508292851b3a7c14643c79d3a0f1c2848ea8878f0f1c75a45179c4a14360fd8e0e8507377c14142819bba0a0213dcddb04f5142e6eb827883f70a2c285850d1baa07ec6f2450d8a1a37ca285c50b1c0107566d281d484af368c12b42419b420902287cd9d04650a2e2f2828b0a1e366c28b8daa8a1f143c6dc45e59b0a178e6b885df9ab617766a385bb9a7215ee69185119a1e09fe12a8cfa84eb328c0f642558a0e144413f8275198a328412a451199da33ba283cc8b0a07318463b41a997ea06a2150cbf30351094e15082530a063d2a129c2531ea50a8615085070a063d22283c2531ea10f6e1ed8f0b0a0e3c021edc3db1e2913de27b8f090a0e3bfa27bc3db1e250a7e14f8f070a0e3bf214fc3db1e210a4e14985091d590a4e1e38eb8851b0a342848eaa851b0f1c75b428385060a340fd8dec851b14346fd42838a163822140c281050607ec6f542838a1a37e2140c50b1c0d09ee13d828103f637a2140c50d1bed09ee2858e0484f309e413d81fb1bcd09ee2868df484f3142c70141d583aa09e428b8db284f3143c6e04257853e095c28b8db084af143c6df42418526090428b8dae8483143c6de4233851a08cc28b8dac8467143c6dd422d845a0a0c0cc8cc904f508b66768cf283db07b4140827904ae331a0f6cced19e106a612084f7035208cc0f6822d0a2115d678184611e09138e4cf86610e2215ca154cad7097e0aa2099c17502aa04ca254c1710af615d224fc00109c511c611c81410952127a1eccad709420f621f3c17507cd11be4f989f508e211ba1d6cacd0b760eb21bbc17106e90026004837683ff00140ff45db95ae298c4ce8a4c855f05d415745d9993e32743158acc89d70e3c5a08390811f02fc0b8808f0682079427545d58baa1c340fe442d87262c1c1c64173959a17cc5b682b082a325045bc8948828706042168151036e050c0b942e1934a0b82057c17f015d175e36f8ace8923124456b448b89162b5a249c49315ad001e00387d88b631b7456745af80021fa20c9c193144d06560ca8a9689cb224c5694197832e13922d6c5f1159916ae2f78acc8b5317cc56642c392f60b0a04ac59b01290b1e00082c68b4f06444c945a590de2b422d1c86d15a10b061608ad28b432274569459f82ea04ca2cec1810d2d01b60b8806c805f05bc01741af835e2b3a2bbc18102e510fe21f8ad4887310e456a443d887a2b5221dc43b15a915ce0ba8654856b001c15a432186422b4a2b8c86515a115be4338ad08adb))) (q (ReplayFast.packedGroup 6 0x217456643399c6e0ce471c43359c7238dc19a892795a6144c56844d99c6e2d1471c433989b20ce4569492391061166420845892430124567449195ae12345a584909197232c567491f959a171462f885d18e609d2484c5bd0afa1c14484491b947e291c0a84099813205aa48cc20d00ba084a48bcd590a4635846bb491389ee1c9e436872689e713cc41c44ff89fe2b3a43dc5c510f524464a98ad088e708e4239490d894a1252485c8d111aa05a2484c8d50b2e09a23bbcd6d1ade14843bb8ae2920b173c47845159afa14546ac8d6088eb0cfc261847491fb265447cc66313d923c646989790a7d10a656981c1167a10a2328c2dd067a1942477c0c1005d211e463884691d71efc3b9816c91cf2b344ad85390b51238646388d992ae25023bccd6d0ef235ba46bc86d1d99233604988b29197117c0e147a78f4e281c2b648c58b3622ca461c445128221041a248c1829226f245cca8514ad22ce1c78b3d071920064008ad0915b28544f648ab8f8a1d42452c1f705c6228e4f78b8313d121d65678875113f2b4c567804108be10a40218356913b1e942c385ac913710a4175846103ee279244cc9c116fa271a44bc7191506295a44ac59b012613b2415c3c510560e242cd84ec9127205c2d7488f94c6295a444c99d066d220e2e1887b92b6250243ac04901110cde41f868483a30cdc57041cd839a074407b42f9959a14e417c482d932a2a0452b418b8292062a0a6c14d0b3d0aae541856083a72b5c0fa82aa8397347c69081cb03a605aa415c3c501260e22265c62309951cb60c38071031106ae56b8a830355187630c8b6f0c391c8e41d865592b6250a2bac20d00ea08422aaca0b15a10ed656b84a10769012e025855515a50cbe56b8a83065d124e56b849307ea15d424b449395ae1294248849303d60a922bac2a50ca90d961b28b4706cd0a86150882b105a39147298e3f0e59071e2ba8d0d159e33e43cc81c71a2a34a2318c2a10e4517ae4158630853f0a8414f43c790560f1a285c5750bd5141e3b3850a84f71d9c13d41a98aea06a42838d8c85031d9c14045f78ece17da116c575045921ce2ba81c684ab06a42ba8254833315d40cc41fb8aea1d9c0d481fa8af715d40d4857a8a0b15d40d48504846706a42ba87670466393a145c1a90aea0a2a288c57503521442438c1a90aea141c6c343d18aea06a41e8427f8aea06a413f42758aea06a413a41a38aea06a40d145038aea06a42818d628a130a8428443db85420f6a2f4c2a10bd113de15084f68c6b20b431a4633905a18ca146c82b05190a4e4158e95052521be4168ec090db20b4761486b92ce15b20acc1590b3d00de0c3803703191dee05e8545099d1de63bd877902d921a60b68663101e27aa433c9650ad91f6e5418a610fb521966b6824d1add218e56b8719150a15821b6cad709860db2430ca830cfe1d6242ecc9f0c5632723d5ce5907a61eaa42dc9950cc6271242cc29504d5214621c8b530875212e4ba894a90932104423c953128120e67118e45106f38ac41ace0b1c2920ce7208e0b0bbd20a61a385e7075220a2418c75317161d423cfc7c50e2e1e7a417c7630b1a1d522f6c45f15a9002e2ba85ed00161e64685400b845a002a416cebb13363af22baccc10292330a150c57515a906a656881a9159a14f415047678ece2b42415ce991d2e1f9456648299e86094a413c5c90b2609a22e6c5cd0a9614c2412c53b19f100ee5238a3b13c900c601d8031005d208e2cd8599071920861d189790725207616d839708591fae3f5880b0b5d04b609689ec903725f456948138b9217340b4480d8c36035430a4809959a189429a86f9100f2dac2d447098b1a1c22402c6270c522b8a37cc6f915991fe6311858d0c3d1fde0b68547099d1fd6311858d0c351fbe56885a30b4a14f4506818686ef164c1bb47ed959a1ecc29c830487070a6c1c1412f88c604bc2b747e98a7a00ba3f3cacf008e2b3c233815b03850b7e16f82c68fcb25a456847e38b320c6a3f0cacf0dc619d4292412d825a27923efc44708711d0656882bb0e8205b2396ce511cc639c439647dd95a20aec0b687fb0b491f6e4ca85668fb32a0c3a747658eca16923ebc33102d5130626084948fab0a5413147d38dc605b23e8c7ed0b5d1f0676b8ee48f7f35b43b88d6e8f6b14ec68682788f5739743d1ce6d1cfd103e15d84dd081d1e7e2c98750834731cc0d1479d9c2a38aa3cccd1f037e34821d5ce79075639ea3c9cacf0cea27b408a85b08f1f09b4144475f959e076433f875e8f1735146a64113959e19cc2d881130eb51e0e56786730eb2044c2d8477f828e08323b9cd6d0eea35ba085c75702161d423b6c1e303ca059a3b5cd1f0dde34823b3cdd11002374a32bc6570ae50b96542859905ca042c3ab475f81ae16c2396c62f0c8618c47478633051a1cb23a5c75f0e951d965b185a28e9f1d84366474d8ae605a23a5c76515c51d2673087479ce23a0a3a1c29b04c51d063fd856a8e631a043a8472d8c6e3b0c39187279d9a1c9676c8ee68e47142427b83470bce09b41d482888e371d8c0b647098ec61d5a37fcacd15a214d423180df01c62dac25646fd8afa09a2088c9bf0222271a295c52b03411bee33987610eb1043608c810d0eb11be629a862509591bd656a844708c9163e311858f0c351bc656b81e70dd3) (q (ReplayFast.packedGroup 6 0x20a65198e528e37258c29e85ac854f2b4c407868b16ce0a9a33ac67513f22afa119c7610e3507ee57d8a33039e07ec2f184d9046517a658185e910512c7620a8d58963335e46a28518962f19844d34b1595f6073c145879908352c461228ae0961f14642ddc5bb0481262e56b8a6313152c3602581c296170e8c4bc838a8a5314a45d78a4484870f0c121499195ae231c4c84b09828e29e2583c4bf0e322b5a26cce2109b2388a581cf2b151a3cb228acd670a292c0635b87c90f350ac615b8b6105610936126824902d52bfe0f389ce95f734d40f48d368c8338dc3208e3895f3202c0b44af791ae3b62421c843108a05a257ac2cf06d12bce4fb89c695e3255c47b45dd8bba141a577c297129a098a576c5c112b621044a14aeb93ee2262574c39116160e4a573c129027a228a572c2ff0d722b420a2c1cf1256154a095c12b028a228a56fca75087516be0b4890b0b5d04fe09f813295bb20ec17f86df15a52b6e0e78c8910ba09fa13ac1cf04ea2b3256cc083056d0f3626183cc9597254c0ce8150959325a4717437189860cfc1b84ac787ba273a562c559087509d642e827495872b44297884112b6168a560cad507ba1bd22e6c8410b99214e42988550b592afe4f58b9d13d92af60a48147137d2aee331866709ad1b763e686dc957309dc0f38264956f170435c4ab58736022c275409381262072559c2411aee362a558c33d02cd2abe03b816a903b0e245a3838a8f571eac1e34767859e20741c7808b02d50d9e0a4818680bf0d9c02f836e84831d9c12045078ece141a12bc76704ad17d63b385f483ab1d9c0ea41fb8ece07ea119c76704652ab652c8804929716dc4ad894a955719a42654aa9899202341c64aa78f9a19fc2c6883088bb210422e41378b9604dc08c816c95432b541ea8a97888e10f254ac04f00a60e22549c04b0a96070a02cc39300b20e2234fc2770d3d2a464a18a8f9756251a1d9c97d07652a2656689630a7216b2393c45f07c9182670a8e3109e617e472986091cc21844738893d1d0618dc4b387270c6113ce71884f285af2b5c46382d6950f051c13b876d00f2083253fcad7154a234c2b04a7d8b6a1e943cd478b9af61454291878a94f312c41064a77894e298c10647838a9628c2089c11316e61e0a53aca0d15a129c64f28bad13cd29964bc8a5494bf1f3433f875c94b738dc71c80cf0fad295640981691082251a529c00502d91ab6356827894a30a1c3e7826a8d3302b405986990cbe19e45164897954a225a482caa51209293e4ba83d6949b08f411b8ae083fb1c4c0fe41c195a60ca457d81c08e231c4438981688dc738dc2418e388ccb19943b086e30b39292e5698467009215a2523c67d0ae529161a185608ecf36641438d9683331d9c0cc8a3d1a2906660cc8d2c947b347c6908d0d1652342a519ce4d0686392a518c5bf0d7128b6323874c945319ac3ff8a27937a2eb44df489f913e0f8a23cc4a708f21592512c2cf072105660ee83ed02b1288e019802d805a063a324cad10ad619242d24a2188c211544f64a1f8b3220324e0c8410a551ba656b82a50dd1172e4e08b95138906f62e385cb02d106e60de81b915c1016e0b5847300fe016c0308055015d285e67c850d1a5234ac3cc8d0b04f123660ce88d88ac72a242b147f18fe206742d745d38ba60bbc49f469f83b61a7a508c7cf052a1d5a507c5b50f35280e04184ac94032b443f986e493ff2b342c28623095927f610989e3960a08524e9c8c713a5278603f816a93bb35b41248d6e832f12bc0cb49d7859e0e324eac265162609aa4e9ca610abd273e56b84a3092117ce53581948bdf17cc2f78d6d1ade359459a8d589393125c24549a794c626fa4d2c3430a7d22ee2d480f10b5921b60f3826e8abf2b5c2778b910abd1ac655282648d5b32240e781a28c6b38dc71c88bb15a118ce35886ac8bd717ac31a4293852618d213dc2930c650906120827a845b08b46964767833234ba31ac86d0c690a0e4368ece85030a043b382831c3d268e1408e1a92d30a0470c428d9d220a3244fc46115a9226e176889a8d171a2c569431f87fe2b4c4f689e9144207dc18f4089913e02224b0c0bb12c1230e5c988c291132b5c0f482aa8ca315640b383230ca11a761d1899c829b0fcc4b44135826a05322e6c69d0b991dee05d877a8fb71f6c56b47bd8b6a1ef431386188c971c342c0864a8a3b147456842df85f60b7a1efc8dd11110b2e1ef833d0596127a4d0c4a7145e123a401c801158e200a286c50b0a1926764ab85b71289264e1d3846f0f5e0ada4c8ca670a51263e5428528931b0fac1f6816693171c3c27749898d6e1e6a4c3cad7092e12324c2c2730909260629a85a292ef1ffc53988f692db170c4b5c7c30e321b2a4b4cad713362a0415f45c5928e11ac13385c515990b7e1f582de92cf3a3c146402f808e00ba4b0c6630cd227024afc6610ae525764fb881113d12556096816c8baf29c42b640e181c203542eb48b98e0e22e24a6c0bf0182059a4a4c7ff0dc924f62f5863286730cd419c8ae08aa709fc1e8841b0f32342a025c04b0aa62b3a02bc9571289015602a80570421085e400821690df39fc1e3c86f1d1a0f1a031c9110a35018602f80630421016e02d8061042124d656682b716be12b23e9c6e70fa524c63e2879a925b1c5c38a81689257) (ReplayFast.packedGroup 6 0x2b3a483ca75035923de2c2890711ed0d3e252833f069d2f0613b820c828b2cc43068bc0822f051428c811697cb385c705852c97c70f245f0cb21178126fe0b486870cc226fa589cab916261dfa5a7c5b7169d2f7e0f383628e7f1c04119873e97bb2a0c5384bdb8cb615ca2aec2770ab92ed633f812c85132a0c5a287c5167a2d02136c26d05112e6633f8b98968b2d145da4bd990862b4a2aec94d0ab92f5e0f38277177b25345de4363867e0d8a48bc91716d51bb64dd8ec68dd71bac3768ae296ab196c0b647f1959a258c297875489eb2d5424641178bba1efc43287f1193e327427a8117000a2ce25eac1a304f12f4e7218b2097a323ac2dd4bcf8e0229f25e6ce0b0a592e8619f80f7071d225e4ca8896950f342c5678cf90b1614b43208331150d2e66545881914e12d965988b64962335146a685171741177e7398e828a5b143c2c5852d0a26388c2ef4a8796e214142ee43a99dca0ea2283cd450a0a177458e8506905335b46b784fb16211fc667c85dd0a0e1dcc377cb991a3d1ae668f86ef1a410dde05a80ab06ed1a6600a800d150d17de41f80b70fe116ce41e85b30d7117d605b871d0d310a062fa8280868f17d42fb41d583aa17da13ec34704f909b61a3826c8c1b20a43064b319052398a590c8291cc108b61168b208333066459042579b22095a58fcd2b163d2aee5988acc917b282c71b8e39117a2aec2414ae58b822b924e4c9c915ad05ce0b98acc965f2cbc566471b8e362b32294c52915ad0dc61b88ad6879b0f3456b47838d4a1e0a4e9c99b087d258606389608f6f274c56b465d933619721fcc99b07f1175e3db85d68b0323242c0495f9332257a581c57d16050ac61588acc956f210455b413587da04d25e5c715133219f41f3421983ee08622cbc7170b2e1f0c18e45418cfa22aa295c5410a5522ae2cc88aa90e311bc2d383a685a72b3423786630b0a0ac2163c2d3058d141e4388506966f38bc72149658f5a1e841d34955927a3a0c4aa45d792ca175a44ec7c30e021e6a120cd770b7502f605e8b36835306a41204755913a2b32381c67d0e061d5255fc59915161fd430d880d0cc62afc4f786771022132a5e4c471094a016a5e3c8310c2a19f45e2c0d102d12f0e25084908eff09dc0f3826a89c719ec27144a389461dfa5e0c6111ce224f47418967177f3b54763846d0e49264e20d851684c70a5c0fa82628a4b264c566429f89ee0a7c2924b23951616643e6867f10611d26414874912cd1e8e3d1828c838f071c58f4a17942e2c7a296ce4116450f6e2918d76863710b41c9882307460c6a1d4c3db053e0d1c296827d0752094a5dec29b04dd192e2c9864a96df1a0c3a7816c833f2dbc0cf4b8190522e025ddc18114b52ee640282b0976f31cc5668cf9191221740e74bb5819602f4064886897670a0c76c495f8e06257a0a2cc7319f205125d6c4cb06f5036e06d85ac974f2b3c68687990a092e5e67c8acf1a1a1e645cb4ba39c56162a5d0cb6d082a35da57fcaff15ad2e7e6c782568133010c04c4b9d9a522c7a5ccc4051a4116062c087048b1738fc59144a98b1612a2101c2030cc52e5e13c841a9727397473647058e0a209a5c8c0fb11ed2e3e33b89f90cd21d842ce4b1b841e2c6c1084b8d8836353a5c5cc8910ba140a5c4c41b0a31135616784d4970f38dc71c8635116e2b8a5c0c60d05410cc671b83311c7120ce4198b2296fb1d7c3c94b798cc627aa5bbcb39000a23aa5b8cd1f1a42072c0bf86ee96db353c58c45e991ae3c642f44b199ab2245c6b08b1889ab0e4c1c782d909a92dae6c5824096d331cc5668c8910ba15ea5b2ce710c5e190c49e895592ce18dc46b85e99db23b9c27b85e88a23144428347938f262552392c63711ae1c943184b638a6a118a5afce5f1cda0f4c73f495f8cfa257a0dec1bd02d215340d049c18a8227022f1c5df0bc5247648e819496bb1c0c382816886ef0c641bb4b5b800a132a0b9c5330c4a05ca3e8c80b0fa12d1e59e8b4696b319e42b94b5387922d4a138c29104e209aa5abc4cb02e52d4e308893c968b2e145a249839a16260c5674b4f92fa251a5a3cb451681036e06d82b693070a2c5a34973930625cc1d34b4d83b62162292c3db0a5a14921d2c3ab02d639e41d28e7a969307ac5994b47883620940e748339c46385c7158832968b02f40648b3496831fd43fb4b3f817a1fda59ec0bb018e2cd259dc57f06ed1bde3fe8af28ddf1bbc37b816c82b304ec0ac4b399ada09346b74b3789961dec2a28b710c3d2cd633189ef07fe203c33b816c966704ec2cf4b31926a12b429e8186854f0a9c0b6427384e60a3c1354b2f8b8214bc2d64b2b808a23ba594c53502d92c96139829104d51ae62a686b896071c141bb478f8ebe05b2292c34707521e3a06ec0dd0a49179e2f383a895f7255c45f8a338b6e25e44a34609917e25e44ce414595f605122a9ca33160618220e7cafb039e154a150ca3316060a82318cb030c61178e51985e28353073c57d81a88c1b28cc30643c994660f2212ac1cf04a915ee0e78afb0af514160e78afb0a090a2e0e7828a8a23073c57d851090e3073c57d887087a3073c57d83d084ff073c13f41a3839e068a20dcafb0835140e57d81cf0a05002e57d800b1a86355a1a3cb03068d0ea658183a8964728cc7284b2195f6350258fcafb1a7d)))) (q (q (ReplayFast.packedGroup 6 0x41c5e241438472050a166c3d502d610ac16684169873049c4e34c378e1e298c2b24b6180820b1227ecacf053613f2518c17b080d083e03f820e8b6720240b6456b96c215aa016c64d02d600b416244fb946216cc02588cb15a510c6567845f052a10c40d8804109f500ce0d88033038530d63d285a9056e14d42c18662820722ac08081030d02070a1b7c3a30a7d017e02f809906dd255656b8aa510c7234c4aa8baf10c513be53084ee8a932a942a44a198f8a28642b1488183ee22042b44c3380fe2c6a618c74b0e0219ba617cee71db2235c4b383d31d0530b625384a50ac930ae0ed827708e1120e05c80bb09062b42614c3a31285309e5ce853b142d24560f384a50ae9243e487891515c5299605880ab015a2992449c7f31125209e38f882685c317341708168984b2b344ad880898472b5c3838a83057d308650e8a70855f1c8415743db87b62c4260bc50316d5300604182f8911f1c3c4474bf5918e26725e0c1491781156e1cb82d910411526463855a86172f9422f8bf509aa0b3c18588b30a9202442ac482d8b96271c506882c97eb06dc0a781b097cf2814503874a905b0524335818c8f8f234c416472b8e560652161c7c705852f96567845f09512e66230845508be279433d8ace915f19ec3a641c5825204f44f44115822a22bc0e2449f87e6127a5c8c50b159e343468a8c20963b35346b3878a95d728745cc4a97959a161c4ab82b6902705a440985308a0709d42858d15173a353c28183db03512a3e53a82f715a113be56b8aa5118e13ba544c53914161af20a2cec702891c363868268949b198c10185470c31283e221843a931f14d42b84939914e260249bcacd0b0a2e4415b492f81d619ba472c50517e904fe191813e8d0b2b541ea8457087d0c867058c0085d72b4c1908b4305d50a9640a8684801b003415287fd80f201b2155cad70e320aaa3aecad7150229fa254c1bb008210c2234ca830b1a1d720cac469032909465478722835309d42858d15173a09e420d8b111a8a14140d48b1d0b7504563a588b10389018e08a84a90b9e018c56887ff14162f2c12845ab959a258c29c85aa89a70f1410241158ffa12a408a899b09a520a61a284cc822b117c54b81148aff15fc54447d78f921b2a196c829065a074219dc33b0fad1ff608a83dd0dbd0af615e8a468ccf1ff457543ad8f8a1c644c74387868a13ba08ec8c717cd04565688acd0b6a1ea44b18a0b0ffe14e42b880df11760eb425481150dbe266c33184d70cbe248a08acacd0b6a2b444b187a90a720eb450587ff023a239434b8115141e0e1c4de865f116913ee0a7816a88e711cc1998a4c83a335b46b784fb1672091419981d08a6f199c4fc84d6895312a417f88e9159912a62aa8c17125e24dc49c8aa515ae2f941ee8bcb13362dec22f8ad10ffe117441d8459120612a429b8429090615c429c8acc982f23a45664be5954a2b5c5f28c17094a12425f2c45f07c52d5e45f8979182925262c58be50662033c59c85dc92230bfc488846a862f020c18b48e995a2258c4a48ad091cb23a44728316898f29cc2634a29925a22aa1b9c663138a1bdc1b94a0f959a1ea45ab42d795ae1c3c55282d6898f282c51444c5898e090a09fc167098a04fa13ecad714c209f24c7c7a9141d255656b8719131d13ce70a84f31c622c842fc8e710c1a18bc4aa41158cce26f408a86bc8ecb25e42e7853e832b0654571424b8eca2b42123c24b048e05aa610c7991739254e4a98ad0983f2f2c0b44c1d911a221c5c24ba5840205b24a9c569065620ec45485a49207199c4fc89c28567166415988111516240a45acad108b21b92319c4bd15c109465688ba51192067422c82508a6f2b4429f8a9d07ba282c4a9899b00960124023849702e2305432f84d70cc614dc2b888b50c65080e4f989f50405306e25e82429833012c0248614982f07ac0f785588e932efc4b48748937f29cc4df4c1592a611644a347b58a1a2e743da8b1e846b1f1411a46578ce2195a0b9cacd0b861ea434681730cc5304e6bb825694a71dc4529824c970b27bc5c289ea8a832a2c2a047499c5e1d221d5ce2f0bf20f2470a85531c560eac52d82a0982302ec334873e981f38e4371885f13fd1fc656685350c4a16a22dfcacd0b7e1fc2601cacd12c6300a5f9cad310761c045f9499195ae2a944c8446188c22b52606ce430c19302e6398acd19122da442e85dd0a46141a604c5070af6148c2ee4bfd888e09dc5fe4c0787ba1bd2602cacf0cfe1d7c086c751021a1d6243bcad1107621dc2d24c03965e0672600cad31c42144c2f14bff892e1192086c0ed02192ff60a3818c97f71dcc5fcc8650ddd2e067178e2b17012fde52d817f0dc52e062798b808abf04840b4412d90762b42086c9ed025a04340b64417888e051c258841684fb191c2af425384fa094a47bc8f70cc52fd629185ba8a9f153c51848fb83ee23ec1c941c9839205aa05ec0bb01792fce4be87c50d062b4c15d868b0a8e0b025f8c33f0de12fbe50289f3138d0a365af828c826704ec0994bed8f420ada5f5c9a31c5d1d26721874897772c843a34b7397761b8a3a6c6b70e99158e551897f0ac51d6e5b9875a866f1a1c19b816897d3198c34389ec97cf298444b46eb959e19fc3af85b10dd605b2169cacd12ca0b4a08bcd591a8a342c6398acd022e) (q (ReplayFast.packedGroup 6 0x1f142cc87570b321f1407c480d8d0206fc0d9420991aa2034552834f10c504b62e88aa5025a0822406c26111aa2b5c26183b68547119456a887508be167c0bb82a281f324c44bc80f9101931be46a82610e322b5c252849085932354164871918ea2b5a164c261059223546258c6e98eb0cfc3784c6f8f8a16640854bdb88ce070a164c8d504c20b2456b84c3076d0b264828ad0858f0b2416346718ce22f6a33ac675159d31b64ad8aa511a6146a3afc16908b21d7a46ac8d5120a2b4246acad518de31b456685d104be266c46a83e906e231d210ac785042931d64bc87c5151608d455f8c6b0d0222ac3cf87950e2a31645684c6f95ae2a946374aaf92322abc1094c718ff605b2637c86315ad31b656a80c1017e125c56b8aa510c51f5e6448b150fae2eda61ec0670385214e2888832842b0ac442986250c4630f2038c071042a01bc03b81b296ab2b4c7118a5b0c0d28a65698e2314b62cda46aca29159e23543ca83710db905860b085ca94532a9446acacf11aa05d456a8c6d1336174463783f3129a2b343e48979017a163c5aa8a29151a0d8a514cb550cf602dc056837114512d5633d8a81055e25745aa4c6f95ae1c843ae48d595a217444bc876511aa31645664c6d87d22b5c552886292e318a44b8861a98d7012c23086d3038531a64e38b7f13852ea64a18ba912811af633586bc98b3256c62c4be394ea1b645684aab94e61bdc55584d68ef31de42dd4bc39c862f8a5a8c79903510f865e183e107ba2b524a5c4030812083236bc147006d0f861f0871915ad11e654684788103020401581668d332a94566870d12450f862e88bc315aa2b3425883dd15ae2a945a8826104b22b444ad844507c21f2c0a38187004e31a419143e18ba22f0c56a83dd07c22b345688ad7154a256c22283b315a612c45a88259159e117c1f282ff0ab2110434c8ad7154a2b344cd87a50f8a308c36b873d05ce051c4a54c6982e2013458087a50419252e29e81868e1b2b343d28aa511be15f4386894b0a7d2f0e568826117861bd456983b31599319e2c182b098cb118421f4bc397862b5a441c2ef1105318e5b485ba98c3166c265861a91b7020c59744a195ae098425f833f09150ae625082b88b2b236c2ca407180e201a40d94b61959e06ec5b04c5f806e061c167802702ce014c02788b2861f20ec18746cd8ee21b325adcb5b02d50ade15b8ad085db288c17680430071317623083e2962b34345678acd18e6217458a4c5b972a118a279ce5907a613ca62cc4591285315e567864f03650ae625f82b8877f12fc1df4c5582d205244cc874c98a71d64076875096eb09dc0c345ab959a1b843d9858716ea16aa4c5cad7132a262a298c0ab08b214c2004ca1b00111b9e56785450dce0ab243acad50ab21b7a207c87515a50a9e56986830e9e103c1534bf397e61f143a74afd95aa15641f141b3959e06c457e81b2926316644bc87c50b9e186a228c7191261029605380a508a2306a16dc2db072e0e32628c9c714ea10ea627c7cf0f86099a418ca8d0cfe20c2626ca7508c9312e5468a85076d1d7e485889282272b3c18e8591151619fc089875f02da198c40889f08e93095c3a44af5849a2182042c57515e901ce039808500d9168e5ca85a28d0b111c3424c49914e0b02617ca830ac9292e56983c505c6292a318cb1114c6308a317ce5d1ce618bc49e8637185e18c2623c7cf0b321852622c6810cfe232a60bc3c707a639fa298c6a10a6113d656b84f5091d3046130825904212bfe56b83dd15fd18ae54684bf0cfa0ffa057c62b015d29b654684bf14e125ee2e18aa312f61c8a4faca6913ea172a436c27710d915b64b18a6d140e1eb42b64bdf95aa115c1f4843e979f2b541f683e2964f2ba41c8859b0f8a0bca151c2a3009206d2319c0b701660524516456b95a215ac2d24589896a18ca2bcc5790b1209a2107c4b1041d2396010801b06860b3c45948af8a721ea42fd47e585760b0211cc0ad047108b61168d1f033221cc67c8b271a410ee656687e50771030e56685b9018513ee3c184fa9027116440947ef91ca06a22aec0ad115d140e0ed855c8497092c3f743d187a2140a15ec0ad05792aee1e88c16929325245694a8f81963042529cabb1599265e2238a8e895312a4567400d83de0032152c9970549224e4cb8892927324e456844d389a62b4a3e5c5b50fad153e352854e8ac71f2c2b1436397be2b5a0eec36315ad04ce0ee813291031f145e743b795ae0edc245482785fe2202157c6a3055d1d6e46f8826893f1d6c3ac43498692127a2fbc77514a502c605885f6984f309c5c847b58f6a285a00fc01f0036072a5f6c0250042072a55dc62717d90ade15b8287157520a655282ef10510ca6552878306511bf638886fd0afa252e30082b086530bbc4a54035865200d42b44051809a014458d44f995ae2a0c27c4c43932a298c36c4bcd951a137a5e2cbcd15a128265048a5d1789310631186250cfe23f450a8a1b10090c5656a83e30dbe0c545104aad94ba2ab261fca6914da2b8a61ec66313852036406816c870f0e1c56b4aaf836200cc5574c3b959a282c10088e71206132a5e2c7b90ad919b633682ff08be0f8a336cad310762b42215c1490cc2084a20bc66d0cb61d3201cc039031d0f56238805a847319ec45789af13d9065e2248196820f) (ReplayFast.packedGroup 6 0x282c61d857d0fe603c40b44a7f8f8a1c041b1871b951a2dba1d5cad515ae0fa478c8eed13362b4c71180631cb22b3c22f8c890346142c0cc8b911aa62c546a78515159a2b5c1f48ed51e32002c2f7846d13363b1c5688e0b12b60d1c1ed87a905f2239c2aa87f10106188c33183ab0e7a1b621d5cd45162224541b1837104ae2a346ac896911aa14640198b7707551afe6a7837116310eae2dd83aa87b732240d1850b03322e446a98b151a9e145400585ef068e0f4c72c8acd10ba31cc78c8d0d159e33e43cc8b8b07b6095c4b4855313ce0dc46ac852318c5018e56a8acf15a6117c64481a30a1606645c88d53162a353c28a8acd10ba31cc00585ef1a1a3bb40318cf90f322d845c583db04ae0a045688e0b06ce25a44f38e231c5e17e441c860d159e1e64569885d1daa3434644846d1d8e2b447058e151c560f4c15081451c6e38e4320852d09061c6c198833f0ffe2b3c261814f0d7e2f244b08bf68e3735643e287f511d6198c0b685111a8a19a43484367959a255c3d286930b0e202453986630e36172c5f1836693cf34345678cf916a127363498c42931f06040b582cf05b219dc593495189960b22494cec715a638842898e2f0c0e2f0a490ca8309cd12e625c8acd075e2b42486c39f15c6296452b40f1959a256c17c86970f52150c32f80f10ce21fc45d248638a1606640058b911aa617bc1a38e2315a63a245678ec7172e053c52d8b5516a6115a350c08d11c918c655288c70a7e2b4225cc4b904be040418182610ba209643e28a8315aa2a944cd8acd0fea18c4273888f07d2237c5688acd184a3164331867d13d118c63e28acd0fea047438c8a8315aa2b3c569845f154a266c6168ad10a7e2694576895b05de250c33e82ff08762d8453a84cf11aa27a40968c570842218a267cad1159a27e44fb8663099e034c06c86f90ae2020c400808489732a9474481011912068c285819900162e446a985ef1a1a2b3c77683e108da0c0c4cd80f91cd23b1c546847f083e30dc25c8f171daa351458e8acd18e62c5442e863104ae0a041518cf90f321fbc4d18e0b09e50a8e55282ab17960eb435082ee82032b54181899b04be174406080bf159a125c490807d129a0404181890d15aa030405f849713362a344c689291599040656782a30201248656a80c1060602fc24b899b121a2a34566898d124224a64518ad7154a1c64155867f0aca237c46e89af135a26ac35b81ad1459248656a80c1060602fc24b899b0ba22b3456782a315aa030418180bf092e2b5c566825f01fe0ebc56842a388be2b4c56b8aa505460aaa080c0670202070a07fcacf15a60f1402480ff0ad1243656a80c1060602fc24b8ad701f2097c486846112422b3406080bf092e2b5c1d78ad092432b4c1e2892115aa030405f849715ae2a94566899b0ba201f44a681750556237c62c8ad0924303f440e8569112a03fa486c5d115aa030418180bf092e2b5c552898d1336097c490890d0555248655289451286237c49081030cfa2f62490ca8314e103fe61e808081fb03f407f881c921b2b342e88ad501820c0c05f849715ae263412f8929121a1a045418a70921b2a0c538867f02062b3c56984e505462c3202bc8c700ad23fe4cd8461083a27ba46ac99b0d02108c4f448c999f206a2460c7f51157198c5c24863904630623ddc4bf12191b461df8ad686071eec56986d1159e28745688ad30aa20c0a3e9c14911822ebc4e147bb95a21d245528ad50f760f8c4ca85d10fa6210429f82ef15062e623e9cad10fa62a942e88942908b26543fd820115e6052453b48178b362eb23e9c95b15991eee2e882ff154a250c4ad8acc8da31b4456843b795ae12fc1db474997e22b5a368c2610da217445528add1286256c56646d195ae129424846cf95ae074c5a583b6836f2a342618564829f053c0db81b28b3f2a0c3e282c313e1115e4ca8f170c621d220d8c8c91675055e0ab81b0858727dc16141b1836205dc2cf431d9886188c16442c393f22d02144c99505110a8e22b8461150629c433e8995170a0b0c552871905de0a8c42287bb0da2250a151caa505de237c46e88450d9e250c08389510639055656a82a308be055457e478f8a8e3122374c7a515a2256c34d866b0a720be454488bb0afa1f4c3fd88b48b2320440958ae703fd0c764b2879a836b01040dd81b480eb01d403b818c85931e94633413d827a15aa104cacd0f0a037c4c78ad0825b2f6c56740f981f2098446a82c9041204b456942c995ae12fc1db420998de098446a8c4b041203e42e88acd15aa11541f18a7f15a231b425f83b6846b0bb4126420981f2098446a899515ae12fc1db40f981f2098446a8995076e2b5c5a586f08227118422f89e7159e204435b878e820719fc4908c4481f32b3407c826111aa312c12f8c6f04121b744bc811313de206456987c5159e174455f810308be2b52089cacf11561a042e8846118d6040c11a40f98412098446a8c4b18de0b242e889f701f227dc104826111aa312c63782c904be174412c80c1159a29fc568895b15aa1ba45668ad112b627dc57587c3063a19fc5698591189a05b429a88630b2e0c7440b8901139a23fc35b85c50cda044a431ca71113e0bfc5d484630f0e037a374cacf15ba2ea43c68787153a2a8c374846f0d0216a46298b288dd32a945a486e881f3))) (q (ReplayFast.packedGroup 6 0x47c569802d075e2b4208fcacd123e2e440168acf15aa117c08f880101360f8400480f904c2097c2e88259043201ec0ab894d009230f20abcad5154a055c567845f16c1055e10c8d591a1a08b46a98d650f16002c2f7871903ee3b1c63987d702ae2b3c19f87c5154a2a0c4ca81f708fe0884531888f1102048446f8bc70842208c56889f70c9e20b2110c47b154a2b3c1108631067e1f143fa8aa515aa117c4ca8a3515a2256c4a182ff0876314453a84ce844314fc568415796da095c14087c510ba3224567863107a639645528e8915aa117c7768719150626542368e691e2e29141518c370ac2279c46f8b6102ae268c5688e0b18b2154c33e8ed50ea213fc20f859b13ad08665528acf02ae2b5210ac343067e14a208fcad5023e05d4567800903ee097c10c8ad308be085405f80ff15f908560168aa5005a026c38c811f0cfa2a0c3e287590ba22b343fa83e1159e08645698ad104be117c5b0899504c20964318853f12b60d0c4a182ff0876283410a8a63044108565668c2d010a020c37c85f7085608545234221984a1b6210ccacd005a0ebc56841b98d2e0eb208fcacd005a2b3c00485d10432047c0168acd075e2b4208fcad3023a2a9438c8a83132a0c2c2538a35067e24fc4a2811f0c8a0d94329808303720882185c56111be3164568422186ee05a210cc5d1159a00b45528a830e32265452b88df18b22b420dcc16f05fe2b5424b86de8137026c0168acd075e2b42096c497069d026e568809b005a2b4c2e8825f132a0024552853f024204b456641558d2e0d6c0d9804b0d020f2c409412d954a14fc46f8697159e1ea45768c59068a197c1f3880d1511026e567800903ee098412f809b017e04b40aa802d154a2b342e8872315a105562f680ff02a904b601685d1159a2a94569872315a1026e0168acf001207dc07c825f04322b4c0a7812d09862b5422f8be518360cfc16784d506160e341de804f011a05ac36f843b092e11ec224802906ae232c21481b90442026c174415b959e2b4c0a782cf0bda2d82096c02d154a03e418e8acd04be086456987e7001207dc5678ad3029e056c2338033025a012c26482cf15aa2b3c2e88157131a014c3e2831a863b097c567821915a6053c64481a307c200b44ca80f91cd22b545f283a5063a1c3c5318aa5131606dc16b86a11cb234341168acf0f3233e44398d15173a354c5cb8d4f0a2a382c7768862863b00b455280f9191200b41f0846d1cd234341168acf0f3233e44398d15173a354c0d18b971a9e145458882571c1625a4776800b0bde0a0476a8f171d8e1744744863109e624ac4f38c7286070c7456640f1817203c210cc02d159a0ebc568406395a2382c4b48928805b2b341bd8ad515ae00b406080bf092e1bc2016cd0d045a002c48f8b911aa617bc1818ed51e320f84236800901f239a476385d119120efc01680630236086440f83bb08fa018c3ff8ad088fb396440183d306e20d8c4ad8d59151a35942108b151d121e2c6a28b111c163bb41a3851904ae0f6c4b487a90aa61fc45e84063805a0efc569837b06060f8400480f91cd2098412f85d104b2018c4cd89d913b6074c232879f14ea0db2031ce891daa3c6456b846d1d8e2b44705895b1dda018c1ed85430996155448144218f8a1c043a7842086db06b4343402d959e2b541df8ad30012049c094802d133611f2016c2590ba2097c13083e101f22b5c56a837b077e00240938acf15a63bb4744880b08be0c0c76a8f1908da39a4763802d0aaa382c03183da805b27dc0028ad7159e270c579814916fe129c557820d04262464248848f06da1a04026806f151a1e7c24b802d02de307a23ec66d189a15aa22bc5870bf510863e287f502da309456843bf8606002413085d1173610844cd83be88430dec37843bf8f8a2d1c54681dc86f70cfc56b430384c22b5456b833f077d055e336865515a104060ab8ace81cf2b5c7638d4f0a2a0d1c22b860716a5002656681010ba20984181899b01ce2b5400483e90f921dec0eb866306f50eae54e856c86f7228c5468acd15a2256c0ee8a3b06c1075e56687c90ba21fd2004c5d1060604040738acd0f921dec4cd800911822b5c54180e7170600242e8830302022b343e4877b133627a43fa8662837b1eb454d886a801304040738ad7001217441818ad5159a06f4569899b01f2107420f84210cfe0eac4ef8a1515a22b5c55287c907be256c576853f134a0d144a188df057e0bfc5808a5914ba2ab43d08ae306f618642cd81d7116622dc23e43ab8606174408080e7159a1f243bd899b15061fd41d5447d873a169a1d5c66313e106f63e4877b133628740de83e90cfe167c56b41bd8aa211f43318a1d0cfe27aa073c10107c20c0c4cd80f91cd2098412f85d104b212e47448acd0756039c4ab81bd15aa0c0c25c8ad7159a039c4ab82590ba2097c13083e101f239a40808e8907560fa4567899b0f1a1e1c54e8aa30d1e29342708a8d07fe27bc46a8677142631ac3fb861d0c2a20143a28a691239138625c826103b906f64ce84e1033a2b3456b81dd0c561f1416140f181762cfa073c2590ba2097c13083e101f239a4181810109722b5456b8e8907562b341f48ed51dda11b44cd8ec715a2382c391895b10760f6c3ca8797169e0be429c8a0b1402039c07881bc957f2b343d2866b05f2) (q (ReplayFast.packedGroup 6 0x2352019ca83042a30b40198973183900ce07e867f11462794019816500061be429a89650106052c1df808480672b544fd866302fe16340378ad50876112422184c5185605ac019809514be10a401f823f0666010c15a848501ee030a037cc5302060314622402d80120e8c566895b08762b54552801905b201f40fb83e10022098412c825f0ba21fc418183b3088a01bc56a899b00ce0fd4032802c80df059c0b78029068a10a40378a8311aa198c0bf82f516020222037c09d03862c0446f832708921974262847300de2c6a0adc2131232056a0d0c03702b701d40b5411187be174407f86a513822b344ad852f150615944518781020322ec33140ff85de0e1a00bc3e10ffe271c37b80090ba22b3400b896f12fe259207ec1b302ee2aba062c04b0ff1030e25d82e8812b00a4511806502cd01be041875a805b2b341108a830aca30b452c8a5d14ee2abc6208ad88033006412c825f044200b423f8a8d1336004413080090ba22a9415f8c370ac211e452c8a5d11be23744b7897f159a01a404a8aa51602285457187a1159901a65b08c57059e01bc0348212812b19fc15f89ed047226b44d581ad09f1006612c825f044200b40048aa512fa00241d180f9051e2ba41c8859b09da098412c8a8d133611fc61b847900aa097c01580ff012a006406280c2805b004407c800904be00b44cd83a31506207407e8895038603fc340815a805b266c00483a301f2096412f85d1154a25f4080811104421f142288a830556291446f88dd07120e4c35b859b0059056e443888d13c904a61aa83530419044600483a312fa00ac24b8ad4805b056c0164101801204041d1897d0056125c56a410181f200241d1810107260e2402c897d00562a944cd81290222002449980f9074604041c4859b0efa1e1412f85d1010205d403382ef1526187c0d085e11599044601a82cf1506139c06180c518560442094c99b0555044600c809482032a944cd8343090e0aaa016c2f30d02315a00bcacd12c61ffc34787f1022205b2008c009074603e413082e3002e00b420e841f152a2a94008402d802e098455283b680232b5c00883f100ad005e00b845515a9005e016801707d62b5200bc02d002e005457e4011802e004456b83ef055100b607c82e300120e8c0948acf08ce11dc0948acf08ce03e417180090746098412c825f132a0abc23d82af04be04a4567846700120e8c130801315aa00b4080846488f700ac0b3804d009e2a540298a8d097e2c1c23c8427072230dc2ba8033059d11de56b84bf152a015c1f884a080af0e8c0b3897d005700ac02b42af92fa0022094c47708fa2b34157817502510abe23e8ad508f611dc07c8acd00120e8c130899505c612042ac8ad1009a2a5443d8783151a12fc583847905de30dc5e082ae82532b44094887a89731e443c2841715a1120622a83e288fb2b5422a847b05fe0f8a23dc0f905c600241d1841f152a11ec4be800888f700b456a447795ae11dc1f48ad488ef09841db446f806a05aa210c5f90bfa1364717441792b6170c5528445088226221f6c96f18610f9e024845f0ad10f2e569897d102a210c27243bf900215c21ddcad508be2bf21d6c27504f10e963d2858714e62a3a15dc2bb15a10e86568876109ba0e8215dc2bb07432d8c3ee438d8a82242a1bdc7fb13ee31a21bbcc5b0a390d9649c88a70a6a316a1aec46f18690d2668a8b9c863b02b405980b70e42105a18dc99b07d2228a185c9950eb90a8e5318995036d0a3e5468343090214a2122cacd09960e8211ec28f05322b820e9c99b132a074a11bc879183a26b42b5422183d21c64135420590b2342c28241d79aca35ea0e6c6730cc907265698e210a262e8a094c78305dd015e0148568805b2b4c1f6898d0ab200a4102400995aa00b402b8ad703920fd41f9894d03ae015c0048a8d06c50026004805706c5002602b8ad704be07241f4899b005a19fc1f983f5159a25342e887c90ef6198c1ff8ad313da118460d800904c209642618477096a1e7c568895b039a02b405b86a317961c5428085730ce23154215816d0bee09140938129006e288c242824b077a209a0e6c95b08b21e0c2af85c483931d2402bc0571599047e1cb81cd0391015e56a802d023e17443e4877b154a0024130825915a20ebc576895b0a7e2b4c4a1844511be0bbc17f83450d6e191c3e58a7d0aba19ec33881490432088412c826107c21744552805715a22bb429f82ef023e00b43e4895b088a0d1446f86b714fa191c2ae8219029219c448f850b0332002c3e58a171aa617bc0ba894305fe3bb41d78e2315a603e44d28e0b0ef60f4c72c8e89001207dc734847117ee055c01c83c3047a08dc242846508761f5c22a80e707e62b4c016800901f20f8412c84c3146a317c0eb8a7502da198c61c422190c21fd454185f702da198c5118037024e04a45108a750ae210a429e8043031d08660a489e3085500e6574839b059e288c17580990071055e1de839515d1047e5688157132a2a9438c80f9001207dc2e8811f15a60f140168895103a11e454187c304c20964576895b0a7e26941778943088a237c1c881750d46157427182ff072e25345e0842b06ba08a41a48861057e093411c84610069055e08f8ad3154a02fc060898d08aa2bf45e78ad102ea0bfc57685d2823f0ebc568402d959a) (ReplayFast.packedGroup 6 0x1bc1b88a7e80df351403740198c0e382c1e48969166e0062019c057002a2b3c3e4899b002200cc3ca879706e20d8c5468c048067015c00a8ad715aa0fcc1fa8c7304ea142c4a68c8910ba09546138983001225bc4bf8acf133600442e886bf013a005c568895b01021e942e8825904c20f84008899b00ae005456b8ad507e60fd44a68c89001225fc4b780f9159e31cc42e898304ea142c12a8c270d7e027400b80331a1608b40058d530bde353c28a8257050225f47118e891dda39a436d80c30f4a1b6c42e8c7313f227dc3318245184a037c2998e0d1c7233e44b486071c5e0262061cc6901861ae40938b848187019c67c869b110102066a2837106c63564546867f0a322ed44f685bb12ca1fc4475406780ce148c2dd403392ae00cc3d285d70b0e2a5c2928aaa8067255c56787c900661a6c373868d02e60dcc26b84a702921ad418b820c8067255c42e8c731a162b3c67c81a90cfe347c690808113da1bcc2938a7b187e2b8c0198866802f015c685822d0016005456b8ad507e60fd463982750a162534644885d04aa309c6a985ef1306353c28a85d104c203e41f080110d7e095c140800912fa388c4b7897f1d123bb478c899b08da3b547638e6904b2268c2108e2f1072183400c8ad112ae005c1d584a714e629a404484d7029208340418a53170e2e047058e14813b015c685822d0016005456b8ad507e60fd463982750a162534644885d04aa309c6a985ef1306353c28a85d104c203e41f08011159e1afc12b8281001225f4711896f12fe3a247768f19133611b476a8ec71cd209645688e0b1416256c503896919f21084717809d1c1625a47178cf915a231cc04c80890cfe27b454681dc813b3854279883917020d9c3068b65019e19041988d4510662dc459c8bc91ab2144204ccf191cb20f2400c8e431c6e38e4320833109062dc40d480670ef100667638018812b2b3c3e48cf90d5e1aec34d82ad0c0a0dfa040cacf0f9227e44fb8965048a1a3c331854501b9015e02b8ad080cf2b5c19f857b0d8a356202ccd4f15ae0cfc3628b1880af005456b8ad507e60fd456683e101f239a40088059129a2edc744800912fa019c6a28c7304ea285c5888cf910e606640058d530bde353c28a825705023bb4705896900de0eac7118e2f084225bc4bf885d19121e6478c899b08da3b5476383a304b217441e9833f06e20d8c6ac8a8d0a32020470a88391c5618340a282a1106638dc71c80cf0c6a120c3bb82d30a2234344528057009a013c48a8a2481132b3416989650fe102064f385bb0cfe14843bb83a7115901be2108f1908da3b547638e5907a60dc42a983c91ab2184428c893d0b762efc4ee886512ce28a45dd406780b2005456b8ad507e60fd44a6800912de25fc566895b1d12266c1f0801108da3b5476380f91cd209642e8870106ce20247768e0b07b60dc453f837b06c628145038a8d0e961402032c14f00a501661f08ad114162f2c00a8ad71336098412c80090ba22b3417c87a912b614e43e280830fe2239c45d86630c0a14c402c8701157d01661b88363094a2a34108820d0292270c10087f3099624b4366405788be0fcc1fa805680a7130c19f84d4803339641e98be0802b00445418aa504b2097c11080f9042a0054230899b00120e8c56a85ed168610bc567867f14e227b40fb88870032247c2858199001600541f08aa513362b442f68d0b1a2a309c6a985ef001211840088a83159e19fc53888871c4627b44fc81f70f863bb470580f9023a0f4c72c825904be08841d18e690ba202fc54a8065159a3a2423f8c530fae1b8c0734019803211fc24b839300b2009c014889b159a1f2c396809903110066567867f0f862a94110802d055626bc4d589ad11be24cc49288dd0e9a15bc35b80cd03b100564cd801107c200241d180f91cd2096412f85d1003202fc5668c731d12322442e8275154a25f42858e23033209540058c271aa617bc1108a830f8a04743eb8e5907a6005400180cf16c219fc01f8c530cc63bb44528a951c1611fc0734015803200441f0811d01f200241d18013002a01340278053154a096412f822100ce0e6c1e98acd0ba202fc3eb87c5150631cc13a850b0332002c42e8c8904aa309c6a985ef12fa388c0b8899b1cd20984167898f00de19fc01f8c53023a39645528e8915a2382c4ad84450dc63bb435b80e711022452037ca83154a2b34026899b074617440358071186e223c3d2847f124a2a541848ad115be1fc44e6406793360e3c1c8847f08f20fe41b483fb03da0b6410b403f801225fc4b78acd02e2004403281f7007e1e844b287ad11460e7c50a867f026101965668aa5009a05c400483a301f2098412c825f152a06dc1518479099a29dc608893311ba05241118ad50d6e2b442ae84fb05dd00fe55285d116020f7c56840338f421eb4571402d844230ba00ccad1154a006416c81f713360044130825904be00b45068a0b15aa10ec040830902ea019c03283f5038600dc08884a714c6056a016caa500320b640fb899b0022098412c825f005a0204184817500ce01940e18ad507ea10cc08884a714c629dc109891918020682016c99b005a298400b402d88762a9400c82d900fa07dc4cd801100120e8c130825904be1744566895b005a1df43c087a50f5a1e843d48033001225bc4bf89651506))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8215ccc3715ad0ad61648acc855f0cfc15c42ad94de1e9a142cac715ad065e142819685530a6c62342a5815a14c2151c4c310610a8646988e4851f1c7415e428192922b420adc8cf02b503f607e8acc84f3267c18e4267933219c212fc83d0a9d096641f88d11125093e41d884a813726546114033813600cc40d42378e1e1e9420b41a38346142a111c58112ae06744218b4e83af356429181d684432b5c4cd89208427126c1278212842f09dc186421586422b42108c95b0b862ea2006c0130019001e571874b000d01ce039816a84132b4c1838ae31426168206bcacf05aa19ec2d880d70f2503ce1f38ad281d303a4079875683db2b3c3e185b083b32b3437e8168838b298c4ca8c4302da2e544b041b7959a14e445d41b38e021f1434141a98f322b3a0d0c83b11ba0a920c4caa5169905fe33f8c2082e70fa424a41658d4629f20adc71f167505564b18938829f2b44505874082971fcc0b4414592fa0f5a09bca6117dd03fe1f480fe826701241ab413187ea2cca093c3230de9044656b82d71762264207fc1e701c503f640384ac81cf198434840e3867e1eea06ecacf0092232a066c447028e083404182b6813b11345074081813a33e404080690a1609d4639408190ba0a1c04e8cf90f5203340408c890d5634845ce81a30a160954639408195a6012414d83c513aa099c0f1894d01022b52067c2ef065d03360668ad707662b42066c09d19f21aac6908b9d0f52217463982750a1609545898c88818b198c343862a818721043c1406f8f9a01ba04ec7b504ea31ca04cc343072e2ba2038cad305ba01c204ac3b1169d02261c8842d0b362a343a8408185ba117c038c2fb0ad101be2a8897d0c4101a65678d0b0a760d2202cc7b30f5235146c18b1d173d015e225845315c1013e4ad84408073237c2bc4015828201d41094011809e04745668ad112b600542328a75009e2a9400889950066096412f85d1007219fc54182210f86314c02b804f002200e4541825904be08841f08995154a0024566803315a21f0c02c8aa50f4a223c499841680b330b400a846514ea174433f8c530a02256c2228261126612e420b87ad0f42016446f8ad112b614d429584630e9a038c5018bc080b304343318165142a00fc52c896f15c5015e44b851b0dbe227c18a88fd16fa26b4104403f826e043c63889c6807300541a78011002a2b34019804f15aa119453a8ad112b61744552844500b203e41e98e59123e142c0cc800b07c2015c2f78e0b1dda26547448009074639a4130825904be2a0c110896b005a00e45418ad112b620ec11b8251081617040b4867d07fa26b4324887710fa279201cc215185a33e450b8e231856019c52d8039009e00cc12c825f04422b544ca8015007d00e6685827900d2347c0e58177007101a620d80e680cf006c011805a807f1b7c099803f0ab100e616c803880b32b44552899504c200241b58019131603fc499878280af142c0cc8d531aa2285c6138d450f521a6c29c86bd1a2a1c3c3cd86c71a15013e00a874880670024019897d1c4500ce12f825904c203e40198acf15aa117c02b80150dbe0bfc5668ad10e922a9443d834300120e8c02c830907222c9c02786810d2a21d202ccacf15aa117c12f805916c2096413080f90066015c48f8b97002a1b7c17f8acd15a21d24552887b068617444708e5907a6382c74484651dda3434116800b1722354c2f7801100120e8c73483e100d6232c1ab868102ee2c9c16c830102d638dc48c84a501cd016600a8749159e1b7c17f8acd15a22a944ad84410ba21114232825f02fa055202bcb61059e01a4582807080670054019801507c22b345688c4d159e2b744ad85d10dfe2732019cad7067e1bc200cc4a714c6124200bc9830a31005656680571a1608b4005801515ae2b541f983f5129a31cc644827510ba142c12a8983184e353c6a985150bde1afc12b8e0b050225a4210801515ae2b541f983f50032255c02b8acf0066285463982750a162534644885d04aa309c004898312de25fc4cd83e104b2174456883ab0112005c3ff889900de150a00bc367162217441f08011002a2b5c56a83f307ea006456883ab129a255c004897f12de02243ff897d1c4625a47178057159e00cc5c18a1508c221747448c8918e63bb46858f1913360e8c07c8e6904c209641e98081019e005c06381810ed6016445e8053107233e41b38d59028a35143df8852802f190471c801515ae2b541f983f500320eac4ab8057159e00cc50a8c73129a322442e8983001225bc4bf85d10dc6132c4ff806710be005a040cad10756255c4bf896f01121ffc4be8e2312d238bc639885d13063bb478c846d1daa3b1c721860d054238ac70a805900ce189c40284cb187e27d45798667029229d456f81dd030e0bfc54681c50a3901be3138c3e80cf155c6a283710eee3564587405998e6342c567876b00b2025403381a880b331a429b88c88033015c685822d0016005456b8ad507e60fd463982750a162534644885d04aa309c6a985ef1306353c28a800912fa388c7448eed1e32004407c8e6907c2396402c8257050200641f080f91cd2004400a8eed15ae2b541f983f51d1200244a6897d00ae342c1168c7304ea142c644885d04aa309c6a989831a9e145402c8257001617bc1408e371c7219042418e0b12d2) (q (ReplayFast.packedGroup 6 0x258c5b3834d03661f143808ad501a6161c3d283dd01a2111c632868b054e032c32c8bcd0e7d036633180d8820f1c040058111012a06cc568800b12c6034c56987c50e020ba41d2866301b2161c3d281b1075611641b68a0507da251c60140eb833a106a04ac095001615241b840d99332039a068c2e90dea266c16b409595a2002c4b185570b7e2b4c56a845f01a6161c3d2868f0c0a17fc31885d515ae0ba43ff8a730cc61a1c62880e718062442005c00b15ae2a9454182b88017170c0054063968a0dec53a86d480771c043b1892f0569002e56880d11076256c04a87010f8a2b542a68b670a8e002c4cd86870b2619bc26e8233101e120421f8a0d06a9002e0688ad10e021f143d2803b01d602546ac852301a21544686800b0be22b4441d895b169e1c042a6838d1cd2151c0d986631dda03643e287a500763c6474483d31cb22a341ff8b6f166a1a041bd889118d6282c67c81c70f3221cc18e81d71c160d1c0318c131ac20a6c3568b8c81d7079c0ee40d98f8a02543808ad50f4a2b44068803b067e0f741ec8447151a31942328bf280770ebc445883b12b62a9402784450076041c3cd409595a2034441d895b067e025436240d59326049a068c7010b8603444cd8995067e1bc2068cad315aa11f406887c515a2117c4ad80eb01aa28145ca8a07189a2b7c1fa82ff0ab2036474483ed07fa250c008817108da06cc19f8ed503f21e5c23b895f000a190422686d30a962be445540d588fa2b4c56a87c515a206cc07580d515a23092226c1f91e3235642918cf910e60c5c2f88ad31c161e647638eed1c460cfc72c8d0d038e0c740eb83470c0e0f2422684fd00e511366448bd5171a358423c8ac917a611342c58e2b1c2a09045b4407380d601ca1f6c97f07d911de0b68b6f08ee258206ac33f03ce126a068c7c515a2117c4ad833f036603ac3d2804b141603443358bcb1512035436481bf18860d5c12e849b13361bc224dc6d906f6120e38d83d081d70f7437a40d181a214e45058bcb0d4e03545c7848306f603aa06ac0d501b222bc2be845881d708cc0b6866f0b0603ac45744838cd61e944cd868707c615f417f86e5025e26a439f447d95a6004434f40d988fa2e5406c43b181060ec21f6c60b07d9108606484208903118422f85a081b303644c0436d92b611f40b687fb06da0dea23ec0d916c511ee1778a63112d11e62918c1288ef2a341e8424f8b862a9412744278ffe26fa212cbeb06a505be70a816e8387109421381c282df0c8c0b7444d9cb218ba105cad507ba1f7a069c0d501a6113201dcaa5041611dc43f803a88ef2a944a18941110a00ea15ccad7132a0ae2239c0bb018e032c0e2424f91a6093a0d1c1a308ad119e4638a5688af342c5678c89159a31cc42e828b046d114e1f48b7886a720dc1a94127882a2aca009cd450795003e009800f024d0e1e5698455070d11460eb8d45163911363d284568897250410582ff081a2b4a1c5c38b16960e42219c5b711e110864a88acc849f256c127441d950605fa1a0c341156110164bc85cf0f8a287a1f8c2ff12850cc6233806a84df0c544954237991217641f841f59cd22d7a0f9c6e315a107c652d892683db303409f833080d309d40348cf881270b8c26483c50125078611d8c328347342c0d1416f97a60d4c09fc4d91c55048e13b86d68043008409181f103e607d456b8aa50ca205bc09f87c915a207841778165159907863e485cf154a2b340b28698827f048c0f981f10ab22b3c22f83e4824700840f08011154a1a7c0918acd159e1f3c56880a502ca116411b402180422b32091c27704dd00862e181e1154a076c00882cb0122008417f82fd0ab22b4409f817512b611140278acf018605a2010c1e1132a107409181e1084207b40108ad083db0fe40f08aa50555008646e88df0d6e076c25885c3154a256c061834505de1f2c580867b17fa0a1c0f680cd0042188c202442188be0f9220ecacf08be0f92048c09106821ff220dc4590fa205a21fec5b712b62a421fdc95b14650fe60fa847487e32e34412830c87df231c1a186d083c32b5c0f0828487cf0c141edc53d15a109d613a8b9d163e28f41d643d7971209021e8c4a714c6123a1e5c993156608b41bbc41506ed01ae5678049053601aa1dfcc8910ba0a2a1d8cbb915990e863cc8b88873f243c43840dd959e0a6c06e439388b208421c7c78d0f2a1d421c3c2e3078a0dfe569855909a2059a1bbcd5917110dce6b08c128347068c68a8b1f00d233e45ea41a9861a2e3467c853b0351044e22a811280cb01945674367932a243211cc0b70471031605980c4805b00b456b43558ec60e8212ac1a304a90d4e7228b208667391459843319c8a1832197ce4316610c8e4d18e30864325a421042579af2095a116cd7916d5002e116800a833306646a8431d8332354a18bc1990015073e0e78516862b073c28c430d839e353a13ac2750a190c2e13a850a86131ba4566408995d202220b2c70b02c9049e0938ad4823f02dc1e540a7814e047a052c5c70e19028605080a4860302b431942fb87a21fba179caa512d9088624b822080df16dc037409d813a2b52099c133159d0266469809882ab055456842e9980e2b5216ac72715a90866330821880cf0ddc56840218042019a01cc5c900710b4e1858ad6859313bc56b42bd91a6) (ReplayFast.packedGroup 6 0xa36146842083f731cc0fd40179c2a005a1dfcacd0b7a15fa00bce231c56005a0fdcd450bc6008c00d8b3903f50d4e5e983530046006c59c8ab286ef31cc1bb8acc849f185c437893d049d005e6a28c730502005c49541fb925607ea091cc73077e2b3208bccf91ab2045c0914477906a07b21ebcd450046006c00e8b3916e20f5a226ced508ed0dde644885d002d05fe609837704ad048e091817e849f3b24226420f8476083a0bfcd0b09b22b3a0b2cacf0cfe28743e18ad7091e2a345368815125a04344cd8490814f093c0538acf159a2b5c0f384a515a62b4412f833f0de2123c27a899b151a28741b8895b10761f0c33f817f02ca2054496810c89b731cc137432992fa20ec194441d9826219426d4345932a0aaa144cb950495093e5668ad307662b420d0cad104be06841a28995143a093c4ad883b02ca2a942e187c3083a0a2433f8a8303ee30a444a88fd021a207417a81db105208a435b82191459138650682a489b7304c12b87730dde2e2226ccc0b17f21772266cd451a162b3c1208bf905f5048e3b985dc80af121402b843e818b09dc2588447002a048a053cad509b22b4c5678acd099a287405384d916262b5a053c551014e25f42db8551143a2b5c33f806f0f9a1dec3a4836314da03144cd8a8d101e2cf426d44dd95a625f42db8a1d15ae079c252833f0de2123c4cd8a8d0f9a2d1a266c4d901fe2b5a091c277028e048c48c82cc889b0f84093c28308990356266812701aa20940e744d995a22b4c1d98acc87cf3b241f0846d07560f9a267c5f5099d134612f888284cb09dc1324127824e1332267c2f502d113366ac8d6115662fec1e54069861601a2262c96705260a0c5d983e786623b9c1f3826c897f2b5c46e85da88cf2654233403d83760a6c01e44539cd20f4c229446794ce1c1c54184668977385409f832f0869114e30884528813198c0734401881210040c344b98792245c0b781c6896f25f42db8b4083fb17240fe43a995ee3b9c27b861710de24f476482831dae0ea2250c979143d0ace4bc88bf0565126e302881289031274247447795ee11b423b445b97d6385409f8e2b127a162c31b832f08b511de31b847688a724f4229444d866211321a4c799069111f63a383c912ce185c57b85eb075611da23dc799044511e63088bd3127a1d1c31b89670bd1071e3088747127a071a23bc2c11dce11dc136441b8c76106a22dc2c112ce116c136447789ee0aea22dc9130575114e3a3863712ce0cc457b844d84a63b9c1f34435927a259c210c63715ee106e1988ee704da0f9e27b830c85070a0c31c43e185063b6a1d5c8d70c710e9646b8eda86e739c43164317862e17c21b2c3170bdd0cc678b8508861b3c5c2f342c19e32142215dcf190bcd09a6041826883932a1c0e44073817e01ca11cc0b304710ae64cd8452818b02b4062416586ca2b4208fc45b098902d61988ace81531f240b240a7816a047a051c0a9014d028605180a083bf0bf4018409183be0242152c85115a9073e12a81ce826307ac09840398e2600e2147c0b3051d095613a830c816f02dc0568318844709545ce41b395a2382c152414b9c7202e4427884d083503664ad82ba812b2b4c4ba883b0fc900ce6ac852306e500260048ad500660fa456b899b14c6308a031c8e307d900ce04a8033154a0ae2019cacd0f4a02545528a630b9e1c3c44b88df11ba2c0403180330d3d018e2e780950e1e1f143ec81b3159a1e940048ad507ba298c552899b15a2018c612895b1886198c56f85cb0cc211ec597852f0e5e03f4337860107e1025656b80d9012a2f2c0a540d995ae2b441118095159a0e941d58a6b0582002456a8ad707ba0eac2e78ad1184a0cfc3e2870107ea266c22f801115ae0dc439b81e70cde03642cd8adf001a1562160cad312fa286441d82c10f7a0c1a1d5c00915aa2b5c1ee8ad10d26173c6128663159a256c3d2899b0b962f8c0a48acd0e760f9c5ba43a580122b541f983f517ad018e568895b07ba266c22f843515a6018c41d836502d90c0e53a843e80131d241d2830315a625f4004869e86072b442e783e1189a309418143a595a21c3c56a866d07c206cc54183a5087e0eac56883e10b9e06cc6268c4318490eae53a8ad30756310a20dc66318d10f8620d83e10d3d106e20d8ad115aa10842238c650e022a0c5f944218836298c4ca82e91845106e57f8ad48513170c4be8288882f2a944a0844111ba1ada203c7c3082d0fb640788a103fd0f1e1198468875725f43c743a588c2117c5f942a59c2a0722111ca9d044506fe0df8b8e812b0254566414b959a170c56882f912b60a942be814b11690db64b7894f12850d5656685b5018e1082197ce69065d0d362c587aa86672a34462432f8c86032c738413f9cd20f4c30840cb865e04fc199403d807a101a064c08d073622ca012cd6f0ee235b2011c025004607c205cc0b9017607ca00ec0c9019607ca00dc01b003a07c215ccad715060ae216bc3e315be0f944cd837a854f382c5e2850f066507d60fa83c68447256415641f9867e0b3c45941c792ce3c643924111875a2e32083c4b7092903660d987010f8a126a069c5cf06dd03465068bde812b002c07f8ad48017170c0058107012a152456b4095812a06cc083854d15a2002c4b180d3044603645688107107602542a6800b0446))) (q (ReplayFast.packedGroup 6 0x156c0fb836908dd000e042848708fe2b545898ad1159a0ecc5698ac11d8e382c6c18c73061635140cc805919f209d458e8b9f1c462b244ad8e8901fe11b476a84ef03aa0c8442e8c89039e2ae42dc83250f9e3bb413b8077029205045fb8c0d017a39a41e98611127a18dc07784a5000618940fc859b00aa186c2ad816a81df05dc5ca81790ee62acc70a8e2b0b160cbc4b38af71dce0a7c07a8ec90f5607d44ff88c714c216142f1885715e21774423810501de2e9c5218a3914bd05e65688acd07662b4c4ca895b0cc6172c5178a351456146c56f845f144219fc56741779d8e26542368ed51c162b4410082f702da39643b9835315661d1c70a89671c562bdc2c58ee70f5604a614f8ec901e902f64ca8433029e28bc2e584a10cc501de1fa848708fe2b341d98ad312b612942dc89fd041a24640418079002a1be42ac849714ea10bc0148027031e01dc05e89950866053c517816d0cc60f3a05ec429008605ac0fc80050ab63182042cad515a22b341d98ad3158226544ad84a5157216e419287cf04ee313404280bb018e27e433b833f069e12545468a2103fe0f8c0a4885b145e28d428d408595aa2c4c5688acd07662b4c2328c4d15823b1c7058d8318e60c2c6a2819900b233e413a8b1d173e388c56480ff132a3a242368ed509de0754190885d1912073c12a8adb157216e419287cf1dda09dc103814902ee05044cb8d1f17ee39641e58c0d06a63854715858b0252396472e8acd12b63a2425280030df2020c0428979017a0ff43368ace810b39a419783d3067e0214736896710020ea45178abc825304a40a78178840f2b344ad84a513fa083404186f902520d3c2c687750eb6138c33741ff894a27f410680830eb6138c366414f92f2163a094c3b315a62b54626899512b6198c0b687fb15e628bc51a8a2b1282146c33683e3159e19fc510405980b203fe07f8ad480b33a245668ab9064a1f3c13b8c73061635140cc84a5029e020435486b30d5601646a6812918e60c2c6a284ef1c16360c0ea8acd03322b54589814f0102016419086ab1a4235343d886b30d521ee4568895b141614e442e8ab90b720c943e78c8904ee0ecc4ca8ad315820bdc72c83c903fe34346858b4d023507fe14583cb03fe02ec063820710b628bc51a8a37128a146c32b843b0a3e060c2088a7683ff2b4456683b31c46382c70a8e2b132a282c10082f71d8e2b2456984a51d12256c2368ed51dda132c49a80830aea08345fb81830b1611942438179132a256c21988d312f228bc54f83fb144e271442684d913e60e7a094c12913f219dc2ce877103fe2b54103821c83ff2b4c19f848d091e266c1114129959a2b444ad8a0b0a720c943e78b13069631cc1858d4509de382c6c181d5064212945668ad112b611b476a8a0b157216e419287cf16263bb456081ff15a2282c566853904ee23a43ff82ff144e23d425684cb0402266c3788439030604a20ffce590e92266c10084b71c462b247638d83079207fc73483cd07a635640e38d6106a50d2e569834b0ff612da122cad1159a23a4420895b0a7227fc3ff8a0b0fe20efc33188b50d0e197c26b4223951a0ffa10ecad500a227f409d8183158907fe4bc858f094205b4100899b0e9105e6734813f065e1eac49e8967050607fa0a7c4a51d122b34568895b141614e4589885d157216e419287cf191231cc1858d4509de382c6c181d504ee06643f885ad036e198c0418b09163615d4106814902f2060c68f8223163a2e7c190814f159a14e44ad85ad010606dc3f888e7108a216c1228a2f146a28ac51b89450a361b34302843b10b211843f0414f843a198c568833f1076053c246848f13362a3433b83fe843b2b4c232899b09ae39641e48e591d8e12945668ad112b611b476a8a0b0a723bb47058ad31c461194564899b0402270c1228801043a39a41e98369038e07c45e9421d8ee211944cd87cf15aa113c21d82fd09262a3410e85990cee1d4a227c46108be19d21b3ce6907a6071a19bce5d05f33bb456a86170bbe259c149844d050a3b1a0ffcaf71d923b9c14f80f59daa11b43e040e5959a2b444ad8aa51412282c29c85c3089e1ea447382f915aa0bcc38c8acf08be1fc431486270f8a06e40b888df009e03941b7836115ba25fc24b836705e2011c12280f5104e22c40ff411b8bea2b442e682ef12b60c9c45a816902360cda23ec16f08f912c619c845a8563048c1d04247929a0e0a115c01b048e0ce210fc21f045627f20aacacd15a2258c0aa88f30df103a607482b088f3003c23c424f884a093a24dc5b709e623c2182ce6907a6071a15bc3db0add0a3e56685390b6e256c22284b116120334041875b060a1aa4359828f0936316201bcd450b1620cc00d8b770a21005648c8acd002a00dc5ad82b683f732247118c0b03f50a06711822d0f3a0a02279cad508be0f945d582ff07f511e656a845f09c902b67118ac9045a11dc70a80ad09750da619f807f07360da21c2ce5907a611e20bfcd45132605fa1becad508be0f741f142d9870a0df4247409985b20262277c19906c9139e49180c305dd063614387a903191046041841104d10f5e21283d717a5093e70a87471c56259c2c58b93049d02b67158280815702b405585c10a3d13962ac83e489c71c745248a430a3d1366400808311e60da2210c08f0ca1) (q (ReplayFast.packedGroup 6 0xfe7058ac9159a2174763846d1daa170c7448c7300b230343d489e708b50096028802703ba2a3456a874907ea266c19f84a51ab20a147638e691dda11b476a8e890006382c5688c73061635142778199159e01a405387c30cfe353458e80111ac20d1c01f80251c1631cc1858d4509de06640348b1d068e35646a68d61014e0044567867f0f86342c1e982851d8e11b476a8acd0b862b444ad8e890e2a1c5c3c8878108ba316402183a300c60774546874913362b340478559130e011418f87e90201018e1bb812301860c3c56582571c4639641908ac907920f5c0e3402598a61d643a880630232166c01286cd021e28841ff800d18262c6c7118559064201fc5648adf16e6303426b838480c72b440018ad5004e014401f80a7002221b47058c7306163514277819900d22c741a38d591a9a3584567867f0f86342c0ee8a8d0e920fd419f84a5050a3b1c7348eed08da3b5456685c312b63a2462986cb0ea207cc67c859b075a003420e8559130e0c8442e830f1c462b24606845b070a018c566895b0c1e0424301899d0fd223b4256406399120ddc2664061959a188c0744059959a21747638e6908da3b547058c73159230340e3845b17a6279c1228e5880a70ef4242403f814e0044567867f0f860774546874907ea266c19f84a5050a2b342e1895b153a2a8c3c387970f2a0e3c0218c0518a61d642cd866308c228540068559130e2b7c0ef803f0bee058c1d88b1a80a32b540018ad100a2009c1b8405181f221b43e78acd0b861294028829b080a053c4bc86630552014c54586d30b2e19fc0618be880a701642e1829b12f20aa402585990f9e053c4988405151609dc3ca838f02162844340816d000a204402981af08c223fc22f866d0d150166108876515da11741c64053837619342fb807f00c20154057405184b22b3456785970d6e01440298a8b159a256c3c387950d9a099c58d88db0ebd014e108839308ba099a028cacf04b2165c35b867f014e2a2c56685c312b60144108839308ba26642b98c530b222f040b680830a6a03842564051959e09642cb86b70cfe2a2c56685c312b61e1c3ca8c530086198c0b681130ff616444e989070d0d010e566853501c216a2013c00315aa2b445668027008606045528905067e130c1d98ad300221a7c0488acf025a09e406181df05de034c26a4043959a2b44001802713f2031c05d8995150619dc47c89e907fe118456982e90cee2a0c38c818115aa256c13b801110da1f3c17886cd0eb2166c4fe810f001a04ec2e58afd092e28d423f81df06c224040fc402780062b545668ad1004e24141a783f307ea130c2e182771856140c1d98ad300221a7c0488acf025a077c0298bc903f20e8c0028816804f000c02183d31cd2047472c8d59132a2b44566895b154a170c2228eed15aa11b476a8e891c1631cc1858d4509de066413b80510f32016413b8aa5159a170c01340599d8e21741d98ad31c4603940088cf910da09d414d8291053a353458e8c8915b60d1c0bf8321079201645418719154a2b542e1850103360694276867f01860c9c098859b0e9a2c040068149031a0eec10984430892121423f83bd1741016668689e71c2a05bc715874712ce0ea473680371cb9014613b800315061c64252899515a22b344ad8aa50b86111456a8acf014e1f0c28084ed0cfe00442cd80ed001a030c19384e70d6e1d340ba842b01ae15641248c5d08fe125c0ef81f8806f162c05c8036808724145684029959a21746448c731a9a11ec0d14027894a2b344ad81470946111c14780830029000e07f846d1daa1294639830b1a8a13bc7058d8303aa066402c8cf904ea2c745cf832115aa2c4c6448acd10ba2b6c0218e15064607b455c85b9064a1f3c7768e890006018c0018e8901fe11b476a8c73061635142778e0b1b0607540cc805919f209d458e8b9f06422c4c6448acd10ba2b6c0218e15064607b4776827715823b1c013802500a217741538367004e2b5407f867713f2000c19287cf15721d244cd844f0051018e56980a709ba06cc19f897d0f323434065848d091e0ed4078850713362a3476382c3042a0ffc1828e5f0cee10dc17c4051974e09bc3b582051ab100a64cd84a503ba0f3416c8a8d07020ffc0158599092e1d4c3b88050804f2b047638003159a2b444ad8e8901fe11b476a84a518e60c2c6a284ef1c16360c0ea819900b233e413a8b1d173e0c845898c8910ba2b6c0218e15064607b40e78ab90b720c943e78eed00c6009c4cd80031d1203fc2528d8300b22c4c5668ab90b720c943e7814f094210dc0b68663102225e4639830b1a8a13bc70581d5033233e413a8b1d173e0c84566885d1912073c56881dd079a2a346ac859113de0acc3f1831513ce39644488281079200a2031ce69079a0f4c0e38d5902de032c18a8e59050205144be80631681010e67c82551a8a03544f3402982de0cda013c74900072b34568895b01fe129402c8ad5157216e419287cf162609dc1d9899515a62b04042847f090e000c05d80c7030227e433b802712b625e412c843311a602f452181490cb6083452a80830b29009e03b818107ea11fc56984a50f9e052408789fd041a01e42ac84970052009c0c3818f085e10a402181f90b36086c18940778b9605e45178a3514c228ac4e1851b06de25144f48a211002) (ReplayFast.packedGroup 6 0x3f4330885710aa269a040c45f10b22b7c14386db012d01de33f87cd078d01ce261833f052e233413189d5018202fc08f8395073226145ff406392b6111453188d301561c443e34043959a009c2db870f159a1e944ad8445014a2c02013cacd159e009c2dc85c30fa9009e5678acd12b6009c0048ace804f21641438063067e11d426180c9184a1b6c0e280050c9a10c200cc371000f000c013870700322b445318ac1000e21044ca8a8314ae24ec17786610b9627dc6128072800f2b3400380430b72085a021c027132a2b345688003000e0064560870712b6250c3e6804306da25fc5f3886080e71f345b7406d95a20214566406394c6234c48488b90156191a013cad1159a256c2db830f1c4600643e68003184a3564639830b0a460c5c70580071b06075456a8e891cb2009c763806305fe210441f840d1dda2d7476a86dd0d0611b4734833f00da210441f8b5d0d060bfc22f8add15be0b5c4cd84830db101b6034831d08a22e7c1908ac907920e1471c801d03e6052c427884d04661f6456b83f70cee1d6454684df13960f6433489bc80c72b345688ad5000e000c00c80271d8e256c2db830f1c46309442e8d5918e60c2c29183171c16360c0ea8e891cb20cfc4a18ba91cd20f4c3688ed508da3bb40368d5918e60c2c29183171b060754566828701021ecc4ea831d08a233e456d8237173e018a036c6db0cc601cc3688ed507a61f346ac830b0a460c5c6c181d51cb201b43a1860f018202fc15189c880db322423d831d08a22e7c1908ac907920e140e381f302de0734036891680e7342c034831d08a22e7c1908ac907920e140e38023003a07cc0b78b71039a245c67c811080db33e412a4027867e0ed200cc0190006298c3838ad5159e117c5688acd0b6e30944ca8a8314ae237c560802705fe116456f867d105e310a013cad100062b540038acf00321c1c0368a8315823b1c4ca8acd0b6e23c41e98e69076621747768e591ab231cc1858523062e382c6c181d51a1a0d2418e8451173e0c841e48e8907fa010c02c8a0b191233e412a8799122e302c0b788330e8e39744b38e6d004d01b6566895b07d203441578add1236010a02cc0dd0c1e184c39840438e0e2b344ad85b7184a054451d8c4306f62dbc52886da8033000c56a800700323bb417e82ff1cb23564639830b0a460c5c7058d8303aa2b3c6868349063a11445cf83210792117c5668ad112b63a2442e85b7061e0cfc5d48e23076a39a45648ec707a61b4476a846d038e0e140b780230036245c252898700e6322409181a880332b34568800315aa001c567840d08be0b5c2db8c25046600647348e0b1b0631cc1858d0d06920c742288b9f12b60c3c7118ac91d123b541be8ec708da3bb472c8d590a460c5c0ea832107920e1419a833f07c6266c21d8adf164a0274224805919f21ecc0db8589012100662db895b12122ea454585990e061162003cacd15a2256c00187a50b861c04003844500122b3c44e84070d6e2b042be806105ea036c42b8c42800f000c56685c315a2256c56a80b9067e01dc17f82fd0a362b342e187a5113a19fc4ad8ac1055a1a943e18c2506aa010c036836d0cc6006411081710d6e1fcc0908c6905720c6c50286c314f62014003407781722b540018acd0b861e9444e867f0e021a943e18ad1184a0d54331833f00da01dc54683628173000c5678008815f24f472e844d00a6259a053c499020d025e566895b09862024048c3d10db1021629a86ff01be168a00cc48b003231345468aa70db101de5b78a2105ad01b64cd868709162a343cf4063864212e2030cacd0afa025a02cc3d31cb2382c639830b159e34341a4831d06ca07543cc83ad171a14545cf8321079218442368ad11ab2245c70a816f1c561d1c4b382930c6e0b0412982bb09ee3b9c5d987ab0a5a162c6058049053601ac16281bf17ed01562f28c1680a70f4c2ef405187a6185a021ca1b0ac500fe12087730999009e2368ed515ee3b9c30b886f127a0a0c094400380062b541f480e2804b19fc5688acd143a20ec0aa806f11f100461e280b916e6198c045839b114a0e42001c02706e2000a006c1c717a62b247118a1d10d1000e56a802700a20a1476382771dda2b3400185c315a2256c7058c73061635142778199094a1d240ee833f07a6266c1fa83f3151a12f425a80250f322ef464480290a2a0d1c01f8d591a8a00a46b08c730616066428a87c5159a21746448ad50e920fd44cd85c315a2256c70584dd0cfe030c008845f0f3e21b414881a70086004433f87c515aa2b342e1895b0f0e1e541c787f118a6166c0868663001a287445285590876014c2b44043861e010c38a8781125a248c3f8812502421b4c4f487f90cc5010e711867f18e60c2c6a284ef068e35647768ad508da3b5456685c31d121b2c3a88cf90b3609fc18a800d083a15641908ac9013a10ec2148449065a0ce41208c0d08b500fe686812302fe0c8401f87c519122b342e18e8915a22a7455187870f2a010c5688acd12b61fc403086631912015433b875907fe1da43b78e23170e016202acad1159a256c3f88c890cc605b40f987fb00b2388c278883b12fa2cd444883ed1426092c30c814902c22012021cad31c42144c02c403f861e2b4c711801108be21b4148803f066a121421d855900f201b42ba805503e1)))) (q (q (ReplayFast.packedGroup 6 0xe456a83f908e500e656a802507f200940038ad5003228e451f8a4100062b44566804f0b6e00e4566895b0b6e293c569885908be0a1c0304039959e2b344ad8a4f15a60fec61282ff007205b4206859080c32b344ad837507f6309436d82ff08b205b456f87fb162d013e5668ad1003201cc5668ad5000e00942db8019153e2a645688003067e09cc51c8a3f148228bc612804f00c601843d78065159a1ebc568896f074e1ce42e5406587fa00e404b81c50cc6281409581910e56172a030c00315a23094566895b00320cfc0128007147228fc5208a2f0db6025c0e28663172a2b9c2e588a315861984405816903b2018442b840a809f2b342db895b067e2b3c5f282950102019417f804e80e70ecc5694063867e130c1f4817300e60b8c232849d02ae110c242823d0141013e1d18946804b000c00c80630049010e45d86ff02d900960018007003229045668b03147228fc5218a2f15a2010c01282ff0416256c2db84591012198433185ca804b2b340018007003228bc5218a39008629045818a3f15a20ecc1fe895b15322a7c2db8ad312de2024560816d004a1fec502874b0fd6198c2e5866102d214bc56180fd0272189c0ca40438e121f3c3bf402595a21a240b687fb027900665898ad5050a0dc400c8ad1159a000c56a8085067e3b1c2db8c2510ba32244ad8d831c1631cc1858d591646148c2cc8a8b062e2b3c68681d508f60c7402b8091173e245c1908e15064607b40128bc5009e382c0018d8315a22b54566895b191216dc612808500320cfc639885d16462b3c23d8091122e38546ac8599151634340128bc50a460c2c18b81d5063a015c5cf8321064607b4763845f1d123bb402189090b6e256c45f8afb0ffe29cc5ab82ff11ee266462840439cb205bc021404f854e08540288e5f00a609ec776844d1d12259a021c051015d00963cc8acd10ba32246c18c73181233e43f687350e522844192401986e20f4c19f8acd15a2000c56a808508da3b547768e891cd23b1c2db8c2510ba32246c18e0b18e60c2c6ac8523062e07540128d831c16000c2918c730616356418b81d507a60cfc5668ad115aa02142368ed51dda3a247348ec70b6e309442e8c8912b611ec18e8057173e0c8404889171c2a0c8c0f681c7019606cc0018d8315aa3a245668ad1010a0f4c3cc8c8918e6217423d830b063a0cfc02b8b9f0086117c2db8c251c1605bc72c87ff14e6006450689d306c60c9413b8a8d03362a9c331882c8087382c2918c730616356418b81d5064211b476a8eed1cd23b1c5688d0d0086048c67c8b8d0b56245c03b4025959e342c0348457063a015c48b8b9f1c2a0c8419181ed038e05bc06582a71cb206cc263801919f23134604899b06c62fb43b58a8d17ee00940274091959a2174639825519f21bc43d98a0b0fda06dc4cd873d0db102161f483b680ef396423e4073893212cc0b940638e0e2a0c0cf87d880af1b140eb40278da20f340b24007800e2b4c5688acd12b620ec188401d9cd20f4c3d1400795822b440038003004e007456685bf0b0e258c3d285c301b60b9c3ff8a7300122b3c1b5833f11b206740e98857126e1b62013c057004e2b342198ad080af001c013801d00062b4456088c7159a1a744b18587067e25dc1ce8995098622cc2cd88fb01562fd42db83df03fa109c0b4897f12de281c29280e6804f001c01386091599009e00e86cf15aa2b440018007003a2b040398acd12c616dc0138e891b0631cc18586e119f209d418e82731d8e3bb44cd83f507e62bbc6448adb046e309418785810f9a14547118b9f00ae342c03b833f0986123c6c18e0b18e60c2c56880030dc233e413a831d06ca07541908ac9159a21742368ed509020d7c24c80c90ab622cc0e5822f1576047c031407798b21fd42044073959e0a543bf406388ee12c202bc2950efd0076001801d08ce001a00ec007159a18245688007000600743708cf91d122b545668963004e010c02b85bf06d623640ce864b08b1015e5668003000e2b5400e8ad10dc23a2467c8963004e010c5608ed51dda360c5898e0b1ab231cc1858523062e2b443708cf904ea0c742288347173e0c847638acd08da3a243ff8a7312c62b6c11b8c25061e245c00c8e231c2a313456481ed1336116c4b08c0e809f388c22d40439dda382c6ac8c730616148c18b8275063a11441a38ad1159e34343cc8009075a2e346c182e90066245c76383211c2a0c8c0f6813f127a11344b3832f0a5a2c4c605402787de112a00ec5b7159900662c08ad10ffe29cc0d68687084e1b6463480b113a22a9a003cad50032001c5668ad112b6000c53185b7088a11d44ca8c25003a210438880391886198c50288570b9603f433082ef14ae281c209401d80322b445668ad5000e000c01380430b6e018c4ad844500e60ecc7118c2510ba3224776801d08ea265419f8acd04e616dc4ad845507d213041718303014e12740ab80970db60a1c135829900ad007676a846d08ea3b1c261833f01920f4c7348d831d1239647058c730616013c4a18941149228ec170855b19f2072c13a8255063a14541b28347173e0c841e4801d132a2b4453188590c9a0a1c36d81c51886198c3fd8ae7141a172c28e818a803b342c55d8e1502de38ac3a38967075239b472e858b003a01dc5b94039959a256c01c862308b2) (q (ReplayFast.packedGroup 6 0x2b3c2278a810b2205b2009cad1001a000c56b88d3159a007c13b800f13aa0fec41f86b10b720c943e7814f094225e44ad8a65153e2a6454285990fc60c644b8861b132a198c2b38a59155a281400b8189043e2b3c0a487d3142a080442680130dd5005e2cc8a8511a61d44172867d09961d7c134884480271b040c9400f959a000c56b800d08662b42006c27713aa360c639830b003e35140cc801300d22c745cf8c89159a21746a68acf1a16048c06a8e0b00062b5c56883b31c462b2427781d5064238540f6813f1c5616dc7448ad512b609dc0278bab15322a7c35883251dda11b44ca8a830cfe003413b8acd0dea003c201894b019a0134311820314421392006cec7002e31cc1858d45033201a458e8b9f19122b3442e8d4d159e342c09180d51c162b5c56883b31c462b2427781d5064238540f6813f1d123b1c49e8eed1c5639a413b82e307a6006c171845518e60c2c6a2819900d22c745cf8c89159a21746a68acf1a16048c06a8e0b15ae2b441d98e23159213bc0ea83211c2a07b409f8e891d8e24f44ca8e2b0b6e256c3ff815b0fb604dc38e8c15116a0e8c4b78cf900561ddc0e4832f12ce0f9c0fa80331ab205641a0800c8037396402b816f082a1324117821f0e8e20744b383a307ce0ff43d582ff0392060c15240179daa005c25d82730532162c011801b08e200f4257805a806735141bb85dd0065013e6c18c730616007c6a28199002601a458e8b9f19122b3442e8d4d159e342c09180d51c16000c56b8ad10766388c56484ef03aa0c8470a81ed027e38ac2db8e691d122b544ad8277088a013c72c83d302de1d1c2368995150613a47768061008711b47348e8904ee2b5c0a38447008629e414789fd1daa017403a84c503e20d32030cec708a6015c1278ed5099211c415e81f0802709dc4ea8d831c1631cc185801f1a8a13bc0ea8199005214545cf832100062b5c5688acd07662174644806108da3b5477687991d1209dc13288591ab2358400982770dea018c23c40139d8e004c0568d0d062a046c67c4063809a252a030c27713aa000c56b801f132a11b46c18e0b18e60c2c6a284ef03aa06640148515173e0c845688acd0766388c56485b710ba32241718eed15aa117c3cc8e691d1209dc192827110b21a1414e8d591d8e35840098d0d02360c9c67c827f062a03541408e1508ee04fc197893d12ce0eac198826d061a13dc77383a51d921eac0fa88c70f6e1ffc3ed813715322a7c05b8c1512de1ddc2ee85e3007a065c224835106b210fc20f882080af39a41e98e0b18e60c2c27781d5033214545cf83211cb20f24308893d1c462b24566885d15ae356408d8d6119f20d4c18a87470502259c3d583e6802735842368e0b18e60c2c6a284ef03aa066428a8b9f0642388c5648acd1cd22b444ad8ad702460ac400982811c2a11dc09f832f127a259c1d5833104da0c3427b8ee7074a3b243d581f5118e1ffc0ad87db03f602dc45a8cf8809f16dc56b88c71092056c13e404384ee0a3c06240179c1638545678e6908da32246a28ad7159a356408d8377002e33e408b832f006609ec14640339a162b3c7058ad11c4600ca01dc9670f5600ea01ec02300360ce411584ab13fa2c6c0a089e080770a4c01ccbb3083500ce0fd85e317da1dac5fb402788da1312012c0cf15ad007e001800680332b3c024829b078a02d401e81c30ecd003611782310711002e568895b08c615ac1ed852f10020bbc16f817502ce1564595400795ae298c04d4003800e00640018aa515aa0f744e740038006002c3348019000e2b440048acf154a27e400685cb13361294248400d867e129c4d083cd151a1c043e186fa80170064003800b15aa2a94142400b8006001c00c800d003e002c552837080172a8c54e8acd15a2256c3808a8b1212002c1b58501004e11643af81150085002e5458ad1159a256c5bd8aa3153a0094567800b009e2b4456687a515aa2b3c4848b7b12b600cc4cd86870cda3134297803a80672b441aa8033159e2b34568890900162a2c56a816d0ff600e44ae881105fe19f42d7879715c9013e5698095107625d440c82b501f61d8c31f863d0be60822021cb950a5e118a01dc12f008500ce56689090e022b444ad8b7b15462a7401287a500da036c22c866112be19f42e587890e66127a013c9090e022b441b5875f0a020454561401f800e00645528ad507d20eda006c019000e2b545bd8aa5159a2b444ad80030f4a0024567833f001a2b4c41d825f00da1294013400d8032001c5528371000600640038aa515aa02145bd8eed15462a74006899b094a1242006cad100122b3c3e1803b03e619fc7058c73061601a418e8365067e015c1a383d31a160dac1848cf9075a2b344ad802508da3b547348ec71d121e94006804f078a00cc5c6801f17da1bbc1b182cf01162a34030404f80c60c8472c83c9038e2f4c5648e23107628740368868801b2b4456787c3007607cc33f87011c1631cc1858069063a0d941a3836b08da2b3476a8ec712b61e9422b804f0fe2030c0198321001a06c4075400d9cb20f24006406380122b3c3e1803b159a256c012836b0f4a161c2df8a730ffe1d542ab819d01b62fbc4e3885708d62bc40b68153073a04ac1998c3080c322941c5404f86aa16ca01cc45f05ad00961ae8acc8033000c5688019004a) (ReplayFast.packedGroup 6 0x7a40058e2310ba32240028277001a2b3c001800908be078c0f288750ab20fac21d8acf04c209743b68047146200ba006ced508da2654541800f057e237c0dc89e71dda10942298ec705aa1bd44dc8401136a0bfc15b40098016388c00283d31cb2382c639830b1a8a13bc0cc8acf1a1a0d2458e83471a9a39a40018d8303ce076c0f181e5173e35642ac83211592358400483c906a60a0430887471cba00741498e890f563bb416a8ec707cd002e56883b31599002668682b1159d001600181e712aa000c0f481db0dba000c0f38acd0016000c0f481e703b62b3c56b8ad503ca078c566855908be001400680dd053604cc0358875048e10ec004814d010e01ec03e815d094e298407981c102be0f0402f82d1013e0ee2006ce0b1b0631cc1858d4503322b3c6868349163a2e7c566800303d2079c0ed81e503c62b5c54288d3000a388c5648eed09de07541908d591a9a3584568812309360e847638875045a0a044cd8e1508ee032c2b38a611cb2014472e8053001a31cc1858d4509de382c6c181d503322b3c6868349163a2e7c1908acd000607a40f381db03ca078c56b8a8511a62b542ac80051c462b246ac8d4d1ac2048c1d0822d08ee385414080cb15a221d44cd856714c2014424d8ec71cb23974029827b08be10ec776898d008e3a244b383e700aa1e640fd8cf9030a05f4017825b06b5003676a846d1d1210d2005cad115a60ecc56b400995aa21d41f58246800b2b441d98ad680072b545668ad1000600344ad8ad7154a170c01180090e32004c0018ad7001a2a9456685c315a21c6400487c304ee25544ad8445000a0f144ca8a830cfe0aac52282bf11be023c35b800b034200540ba8b590472156410c89af08c222944158089006a08a41cb8af4802b2b34006800315a2002456b8995154a0aac46f84e680272b4c41d897b04be13442038441082e191c5ac87a1035629644db89b3060e1692005cad112b62a942e1844511be1adc04788950cfe26541e287190f8609dc179809309d62ad40098861072e002c0ba8b590602156411a821880170d0c1718ad112b611640b48ab70096134c1758559026a04ec19d824b172a002a009c343154a1c6413b8ad112b620ec1d784d110f219e400583010511003e1a28ad68003000400983de800b2b34568800315ae003400485c3154a256c7058c730616322442e80c30f921c644aa82f31cd233e413a8adb04aa0c7428a8365068e005c72c83d30036351413b81cf1d1211141d98ad31c46003c27386470d6e05d413c867916b20c0410c800500062b5c0068aa5159a170c00487c90e322b44061801b04ee31cc1798cf9061609d418e8c8910ba095428a8e0b06ca0d1c6a281cf001e139c00b895b088a1adc3238b59043219e418083b315a609e47118e8912aa0f4c72c8e69082a11c4010821f044e08a4112823b047e304c5fb8ec716aa2b24606846d150606ac2348eed049e29144d786ef1166288417d82cf036a342a002cd59083a136c1908ac907920f5c776846d150606ac4308c2d18a629dc4dd89af0066020c03c8ec71442093c37c80150ab2114c01f824102da17dc2248ed5000a0bb402083c303a210a2007cad715a2256c55285c3088a030c059800f15ad006e56b87190b862a943d284bf01522c04177857d0e090066568883b065201bc13c80d909c2068200bcad7118e06c413e400f932a13e2004cacf18e60c2c6868349001a2b440018acd12b6170c0048d451a9a006c6ac8d61001e2b5c4ca8a830e322a9422282ab11be1e641d981b915a633e41e283ad1712005c120829b00b20fc4432840e802f382c0018acd15a2256c56b800d154a170c744846d132a00f472c8017159e002438c8a83148a111415588df001e0ecc7768d0d18e606e467c83ad003e0064569401f9daa39a41e9830b06920c741b28d45163a0d1c6a6879902fe0c841e486111c4638540b78e2b0e8e114c0218ec68037003c5678acd001a000c56b899515061c645688aa5055600246168acf076609dc569845f078a00aa007cacf159a00340018ad7132a2b444ad8aa50b86111415588df0f32382c639830b1a1a0d2418e8365002e00246a28b1d068e353401e83d31cd239642368e891912048c42e83b3037205fc7118cf913ce0c845648e1508ee04fc0b78e2b0e8e259c149801b15a2000c0068acd12b6170c00b8e6915ae265401e83d31cb2382c639830b159e34341a4831d0012351458e8d4d15061c6455284450556237c3cc812302fe322442e81b913ce05bc3a383b31c4638547158365068e0c845648477027e33e45d3899304ee30b42368e8903c211c400781f11daa162c776803a8037356477680370f56007c1e9874712ce0a4c3d5801b018a3b1a00bcad711a6230c169400f959a000c56b800d154a2b442198e6912b6170c4ca803d1c162b3c0048e8907662b4c5f2846d05c6005c0078ec71dda00e201ecad7118e230c164403987a610541208e231cb2093c61581f080672dcc0f9807f0d9a2c6a015c09909520f52011ca5d140e06f200fced50071006e76483e108da049a00bc1470286083c166401383ee0dfa007c4c9011a0e6c5548b0b13490036566800d15a62b4400183b315ad003656a827700062b5c5688acd001a234c00786b1064a27542dc87cf0942053c1fd82ff0026126c1bc83e5132a))) (q (ReplayFast.packedGroup 5 0x3564627855905e633e413a8d4d163a35841a3800f15aa156422a838707d60f8a007ced508da2654444802d02062a0c776834311ba237c0098c531d8e004430383c91d12114c5e98ac9083a030c1d6874d1a1626bc45280f2801b0004566800915aa002c0018ad110760f1456a895b04c2078c59681e50ab20684171845507c600344c64001800a002456a800b18e60c2c6a284ef0332000c0f48e0b159a360c0f381db03c607940ea8d590ab23a240078e23002a003c7118e8915a2002456a800303c607942ac81db1ab231cc1858d4509de382c6c181d503ce001400583c507a639647348199159a0b8c22a8a4b070e000401a8d0b00d20cf416583eb1a9a2c7455a82df1d8e0b1c6b08b9f0396200459c8ab3064238540b783c91c560dcc3a3893d12ce3bb421e83e714ea1eac0d682810b162e245b983ad099e33e200aced508da2654541867f057e3bb40098ec7002a09d408d8cf8802b0f4c72c8e691a9a2c746b08b9f06422b241e483530c221d1c21a4013878a10844d88045063d003e56883b31599003602288ef0fd20cac454806680172b3442e8c8900120014639830b1a8a13bc0cc800303d2382c0058aa50f9633e40148adb039e14541a38aa51dda16dc0f4827715a2030c72c895b1a8a382c0f381db04c2078c0f2825d1ab2156420e80190642388c1e48ac907ae3a24222800d0ab202743e48aa505c611541528afd08922634018832709da003c211867f10c2107c20c80250d6e166c1a182a10486208c16d8301059e03dc12680a30aed003676a846d132a0c9c33f81ab08a61bb43a6400b800a0f4c72c80091cd231cc1858d450332000c7058ad1159a360c0ed8d591dda3a241d98e23005214546b08b9f15920d4c3a3800b08aa00146c18ad1159a0ecc00181db1a8a00240f381e303ca15647768e89005232245508ec700ad002e00283d31cd23964639830b1a8a13bc70581d5033200a428a8b9f06420f24308800303b635646b081e719122b3476a811b004e33e43d584db0501002656a8003159e117c004800b118e07a43ed400b83d607bc2448afc80132b54001800b04ba07940f18261159e002402483c515a22b3422f80dd0ab20d5c3408afd087605ec017876d131a01c41d7888d110e2f72005cad5000a2b3c0018009053607940f18049159a03742ac83570d02193c22f8049078a2b444ad8383048e2b7c2dc833d05ba01c42168953107609445468801111a221c16f8a7080132b545678003001207ac0f78489077500265688acd12b6002455285b7088a3a2472c8e0b18e60c2c6a284ef03322b3c6868349163a0d1c6a681230f3205fc19083c90006) (q (ReplayFast.packedGroup 1 0xc0f481e70fb500060068e2300022a940028ad100122b5400583c51cb231cc1858d4509de066400181e91c162b340f381db04c2078c59681e504ba) (ReplayFast.packedGroup 0 0xc0f3800700022b5c0f38002800300045698ad107662b32000c001118e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000800000800000000400000004a010000820240010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000800000800000000400000004a010000820240010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000800000800000000400000004a010000820240010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 42, 45, 53, 59, 76, 85, 87, 90, 122, 159, 183, 219, 229, 231, 234] 0x4a00800000000800000800000000400000004a010000820240010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
