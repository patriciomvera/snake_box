import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14c69128a)) (leaf 0x1622b45282d)) (.fork (leaf 0x1a61cc2a853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18ff1862e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee19c31827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1181df)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x165ec4586)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x159eac556)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635469893)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15269d28e)) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14f86e)) (leaf 0x1ea2d452895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a859)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba296)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea15429815) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e879) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x63e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1696cb29a)) (leaf 0x1722d452895)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x15deb4294)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x153876)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda1a432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(finish h)⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1566a5290)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1726dd2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa25449815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c868)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be3646b897)) (.fork (leaf 0x19e27c4780f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x15687c)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 55 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d69328a)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba15429845) (leaf 0x85))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1686c929a)) (leaf 0x17a2d459835)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14a8e4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1111e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1546a128e)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234466891)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x161ebc296)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x184f022aa)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x15069928c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7506a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1422744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16b6cf29c)) (leaf 0x1722d44a835)) (.fork (leaf 0xc217c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23646a899)) (.fork (leaf 0x12e25449883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1121a1) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb6294)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e6f52a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e85d)) (.fork (leaf 0x110197) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(filled h 52 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x149862)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x151872)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2582)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021f43d83d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14ce9228a)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0x116201))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b5)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d8ea)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15aeae292)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xee15c29817) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(bitC h 63 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15369f28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234466891)) (.fork (leaf 0x112a23) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c63867)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16eed629e)) (leaf 0x1ea2d452835)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1616bb296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15587a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 54 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea1642a815) (leaf 0x6704e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043c861) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14e86c)) (leaf 0x1722d452835)) (.fork (leaf 0xc217c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1121ed)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17d6f32a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1576a7290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1646c1580)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4b857)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1887092ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1a433827) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x110a1f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14685c)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xaa14c22815) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bd)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x168eca29a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15d6b3294)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1488e0)) (leaf 0x1de2bc5582f)) (.fork (leaf 0xbe1642b853) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf61b435863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x150870)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da334658c5)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd296)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x109147) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14785e)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104131) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744d81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16c6d129c)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14b866)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x15e2444788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xea1b434865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1596ab292)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635469853)) (.fork (leaf 0x19623c45883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d81f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1766e55c8)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac32863) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3584)) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x11218f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1141df)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43685d) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 56 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14c691520)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615c29843) (leaf 0x4004047f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3d877) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b3)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14d86a)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15a6ad292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d432835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(low h 128 [127, 126, 124, 120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152e9e28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14f8ee)) (leaf 0x16a2944a835)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x160eba572)) (leaf 0x1e22c456831)) (.fork (leaf 0xc21642b855) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x1111b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 50 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f69728c)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c66851)) (.fork (leaf 0x2022043c871) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1696cb594)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10815d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15deb4566)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae15c23817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e636c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1538f6)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x156ea6290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb215c23817) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x172ede2a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a452825) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c8e8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14d693524)) (leaf 0x1da2f45682d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1686c9590)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15ceb2294)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e635c698c3)) (.fork (leaf 0x13a2344580d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x179eec2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 57 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148860)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234466851)) (.fork (leaf 0x15224444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1706d929e)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x161ebc576)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10e1c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x184f02602)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6785f)) (.fork (leaf 0x1722844c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 60 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150e9a28c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xea1742a815) (leaf 0x79072))) (.fork (.fork (leaf 0x102131) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e89b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x16bed029c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23646a859)) (.fork (leaf 0x13625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1151a1) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15eeb656a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235462895)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x117197) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469893)) (.fork (leaf 0x15623c45883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1171bf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1656c3298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10d18f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10116f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1101df)) (.fork (leaf 0x1762744d893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021f43a85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45582d) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ce92522)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023846f8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x167ec829a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d232463889)) (.fork (leaf 0x1021c428831) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15b6af292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c29817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2844f88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 52 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c234466851)) (.fork (leaf 0x116a2b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16f6d729e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842e859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1111d9)) (.fork (leaf 0x13a2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1616bb574)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1558fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 10 (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14fe9828c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xba15422815) (leaf 0x6a054))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c32829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc217c2b81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b235c4c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1111d3)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17def42a6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd219431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x10d197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x157ea8290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x164ec2298)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c698c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f89d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x188f0a2ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45582d) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1468dc)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f879) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x168eca592)) (leaf 0x17a2e45a835)) (.fork (leaf 0xfa1742681d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15d6b3564)) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17aeee2a4)) (leaf 0x1722dc54839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x155ea4290)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee17c2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1508f0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1626bd578)) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e27c4780f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x185703604)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1478de)) (leaf 0x17e2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x107131) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21c434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x16ced229c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1606b9296)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x180efa2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xda1a432825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e434839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x159eac292)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431843) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10f195) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3446688d)) (.fork (leaf 0xea1942a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x165ec4298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x11318f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x116a2b)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f42e83d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x304a1e7cbe117662d345fc43cd80122f9c5ae8bbf17fd0f2e60d8baf17760f1a1e4ca0119ca28121e3cc1b174e33d45d143c3961e2c4414943c19422282c14c43bf896216921ddc38b051d0ee609f8141052d0ede2028403051d0ed61ff83fd051d0ece1eb83dd052d0ec68809110864b0c9479143a5864a3c821d1c3251e3d0e861928f1c85970b2c71b439f859638d21cec2cb1c650e061658e3086ff0b2c71742df85be38a21bec2df1c4d0dee16f8e2486f30b7c711437785be3882174c2e91c110dd61748e0686e70ba4702437185d2380a1b7c2e91c010dae0058df886d30c8c6d14363864636821aec3231b3d0d5e1918d9c869f0c1c6be431b863635b21a4c31b1ad50c7618e8d5e864f0c746ae42fb9a9e0c9c17d8d40868f0c9c69e434598121af21a0cc0d0cf10cf6605836a831b302c0c640c19816030219dcab519da2ae219ccbb50d7222a219bcbc312fa2ca219acc0f017a0cce24e8130866329145708ab2865f04d4607432b9e763cf44bf43259e2e000478c431f83c6304a18bcc0b0f920632184cc0f0262013409b42ff9aea35dc055c6bb0156305a174cdfd054e37fa16fce1d0f92387a166ce0b18ce3832165ce2b057238b2092cde91bce317c6de411b9ba2046c6e9400b8016378c6e88dd3032a002c19083231bc604946c98da31b6a002c19183071bc604946f28dc91b9636f46d88da10656363a0cacda718ba36a2092cdd31ba236146288d8680170cbc09283231b4a0c846cb831f1b060c6c6b98195059a0b7c17482ff0596002c887910d1a05002e0058d1085970b2c68f42ff861234a2174c2ff1a6d0b7e1748d46859b0b346ab4195862e3592092c32306420c1c18d831d1b7236ec6d38da91b46364c6ca8d851b0e35fc6b68d5f024a0bec16f8d3f1a8234ec69781951a5904966a78d491a960494192432f86460c841838dcd1b9e36f41948db51b463654195cd7d1aea31246bb43299b7a369c62c8da8864f0c9c695829b1a590c9e16f8d2e864b1d3c60743239b320abc6cd4321860e0c7c6c0430786420c8c18382fb05be35446a98d4b1a7e350469d8d2f031e34b2191c31d1ac10c8618d8d6e863f0c7c18e83171ac50c7e18d8d70863b35640018d5a8637359c1508d68862f0b341838d54859b0ba41668d4485d30bfc1748d3485ff0c2417f8d2686130c2418b910d2216340218bc00b1a1d0c261658d1c860f0b3417d8d42859b0ba41668d3285d30bfc1748d2485ff0bfc183910b221233fa183c00b1a190bfe1658d1a85f70b3416f8d30859b0ba41668d2285d30ba417d9109220e33f217dc00b1a150ba61658d1885bf0b3469082df05d244148818cf885d3002c68342df85963452166c2cd05be441c8828cfa85bf002c68442cd9a2e0b2e6058d128017301c6824009801232ac00542c3801232a400542c18012329c00542bf8012329400542bd8012326c0054007801232040054005800a30dc00342b9800a30d400342af800a30cc0034003800a30c40034001800230bc00142a7800230b400142a1800230ac001429b800230a40014299981a302461142979816301c61042939812303460f428f980e302c60e428997ee002a143cbdb00150a165ec800a85072de4005427f96ea002a13ecb09001509a64c9800684bf263c003425b931a001a12cc98b000d095e4c48006849f2604003424792ae000a10fc953000508764a680028437252c00142199286002a10bc93f001508563ee800684271f6c00342118fb2001a107c7d7000d08363ea800684171f4c00342098fa2001a103c7cf000d08063e6800683c31f2c00341dd8f4e000a0edc7a50005075e3d1800283a31bb400341cf8dd6001a0dec6e9000d06ee3728006836f1b7c00341a78d3e000a0d2c69d0005068e34c800283431a4c003419f8d22001a0cec68f000d066e344800683331a1400341978c76000a0cac6370005063e31a80028313001c31880048303001c316800482ff001c314800482fb000c311800082d7000c310800082cf000c30f800082c7000c30e800082c3000c30d800082bf000c30c800082bb002430a800a82b30024308800a82af0024307800a825f181c00441298c060022091c5ff001104862fe8008823f17ec004411d8bf2002208bc5f70011044e2ef8008822312ac004410b87020012084c37f0009040e1bc800481ff0ddc00240fb86ea0012078c36f0009035e19d800081ab0cdc00040d386620002068c32f0001033e1958008819b0ca400440cb864e0022064c3210011031e0d38004818b069400240b583460012058c1a1000902a60cf800481370674002409383360012048c1990009023e0cb8004811b0654002408b82c20002044c15f0001021e0ae8000810b035c002408181aa001203fc0d3000901f6067800480f7033400240798196001203bc0c9000901d6063800480e70314002407181220002037c08f000101b6044800080d701f4002405580f60012029c0790009014603b8004809f01cc002404d80e20012018c06f000900be0188000805b00b4000402b80560002014c0290001009e0028027000d00960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x126c0d3812b08e6127c4ef847f0256304448086d31836304c14582950522079c2b3844509b2133c225447f916222e41fb85d110fa11fc26c41a7982607ac1e88c6d0ae6087414981a715750a36146843b092604ac1878ae909561dcc37b876a89572b2c608843315d211cc26a84ab03c230442198acb0956083c1058c110866126c37b89990e62073c45c81a503b60a4c10e8567098614da262cc0f061604d2255c3c113322722249c02b025911fe26185988897325c2d04411896e166a0e7c9c91416073c208421d92f2087459743f19822240424d83f112c61ad4356844a888f304422984470616303a222c20f03c22cba218c44500560064014805108622ba2225c29305321f9c105428d98260c0c0f5828d05b11116015802900a200642188acb087b1bdc4cc8abb19ea110a218cc13181e0c2c09a442b8e062fb44cc8ab68837124c87143178926438212cc4ab182d006626980191832123a0c8cbbf1776309a097c5ad0b4504b616e8c7505b1030e48086f50e6100662698aef00323062060cbc50f7e2ca200cc43d089604bc60d80190986166463b85a28033000c01c842b086210f40978c1b007600a40168c1300562b2c01b8c110866126c20d82590896111414c84d3025a1b4c029801f003a003c00684c509b210ec181830f03c2083c06084730186127c00c8191062e079c2b9847f165d13160018039085610c421e812f183600ec014802d00562b2c01b8c110866126c20d82590896111414c84d3025a1b4c029801f003a003c00681eb07a6131426344d99822240449481e1041e11cc24f847f165e13564f689df1391131e22484c6898b1f243698c111202083c23f8b2f093e247c239447f9836133c2cc8c770b45111660d86b5182e16cc25b85a2883725944b18c170b5a108a097c02d182600dc269812d04b21b4c608812f08fe2d3c20d85390a7612f42b78573098a0c0c1878bc50f7e111410a8b30898b000c18784c503761bdc3b544c587820a644b98999140d11fe097802d182600e421e8acb08620964269812d0da610ac01d801d001a0c0c18780c108e6030c24f8019032211fc2b3825e88ff304c01c8053007600a400f829b001e0c5c5e281e70ae611fc3df8445042a2caa23fc49b000611fc35686a7182e0a644b284d488ff2f141e18b290f8a1364149425f895e14da097c029005a304c0298037006a00ac01d84d3025a09643698039003e007414d800f001a07ac1e8812f0ace157c2b984f10f922b2c608800312021bd439881bb0eee1de426f825f16962d345a78539097a11fa12fcc1112021f2456580030936097c14c820f042225e410587e70526069c26244f185b20a34263c4c7018111fe278847f0531137e5f48bbf124e2ffa23fc4df184e11fc59f8b3089bf08445948b3f09bd13c64b9821116522cf426fcbbf184d082e60888110416203a107c20f1821097e4b9825b04232cac67b8b2e837b06f412f420d84220834406425f84be0a620f0c1e11821137637986a484b3096460c42878b5a1672107c213041e203212cc4d3091e134c09686d3006e304401a803b0056104c5658259122210ec16d82dd0516306c01b8035005600ec608803915960964209891105b608bc60982dd061e10ec12c890f120e0a6c00686f7081e1cd43bc828689b3126c1f88961182e13562df842288a72b2c229843b04b1134e6278c0e89a316cc113859e84bf106412f89c4899316cc2cf44c7862e030c2be8190898b1c0c5f68ab8896712a460c44ab884a321c2134419837a1062254cc130ade0f42253d0710a3241ca252d0c70b82432224fc9d513ca272224dc9c719d2271224cca95184d124e86d82c121b911f64ce8a4f12b62562143cc0f13322ba423b828688e711cc60741e183c20804406442b8856303c23e848f183112465658442891f17c4565848d9332110a242c3c3173d11fe5dd8b1b085a309c5a5885b16f511f62158c0f0da600d40558037182200e401d802b0536003457b8acb0826266437b82590e6a241c488890f08761de416d82dd183608841178933081e11dc143cc1b178a0f341e188b5184e0a1c1e34477941e2d2c4e444738eca33143b3446f9782309a236c88110fe0a4a229c9010dea1cba215c42b1831114637e872e885710ac028802b0052313c22885ed18360cbc565899917de110a228c30b1825113e4cc840c885700d405580371822014401d802900562b2c627842b0616304a224c23905b1111e565842b885624041f741eb83d6304a222c8b919ba22c2221c6f7087f2ba455b443b922210d611682da88672d3c25b8538839f073c1068298885b28345078c2688570b74197891104b31cbc662872c83a307441e0829904b2271220ec4e9190e13aa20dcb4f07da328429c441984b20a6220ac9ff19d227f2209c90107dd0fb65a783ec8823304440689c904220f02207ca5111021bf4352440d948a2b8455e440b90f62f144574409949e0a4a202c87b1835100e16085e287fb0c2c1714337896e12f419b8c1a87e7167460d43f1932e257c4e343ef95961c0c39743ed895e14f21c2c389070a0a3a1f5c4e509da02c428a829687d3304c0c58567063d0eee1c683ba87cb2f1c45743e3854e21cc3d787aa87c32ed45d043dd8f8a0a4a1edc22105c50f661718c7d05b90f5e2348465052d0f4e5b183d183ca)) (q (ReplayFast.packedGroup 6 0xc7a2c0cab319d62ae22bfcc0f062a0184098457d89760a3a2bdc0090bd6183209bc137181d15062a08d4c86bb0d746ed4037806e433a2bcc037219915de1ae8ddc85ff0bfc6bc44cf899e362213cc27518d209e22b9c175018e09da1efcf8f07be3e422b8cec1118a3b0a2b5cfe315163f922b4cacb00522ad44cf82928acb269455a455d800a0a5a2adcefd06263bea2aacecf1d8231fc76145519f1e284c7c8454f9536309a034c0690ce2303a2a3c56707c910561e08415053107a60f48c128a6f2ecc5d78c2687cb14fc647853686d70d4c2df84e486c70d4c2d684e4869f0bac17043298da20f92189c3131266303a191c2f105b50c86120823f051d0c1e368876485d30a6c32142df8f7e22fc45942cd947628dc149413b981e0cbc627813a8597119c2318c2482372adc6778ab280170b342a382cb05be0c6c70d82e906c60d3c005830706420c8c6fc8de71bf6369c194811b1b5237a438c8d76823735f46ca811b1b52369c6f48de71b0a361c08c873b181d046e6d18d8f1b4236dc6e4811b1bbd0d3e1a78db106d604946e2436386d604941b18dc91bc2002c6fd45479c72390a166ce591cae151c72282cd1c8d151e18d8e1706fa0e7c1bace391c810c6e1ba854706ba378418d83631b95151e6fb835d1bb637446e98df51bd231846f3435d8636371c6e28329063b0bec6d6431b85f60d3c6d942fb86ba151c2a7831b063a150417d454f85fe35ea2a3c4cf1b1515062a08c0f1a9219c46a545419a9201a46a5452f9e12001c785452d9e9200147a5451f9eae26947ac45098a12303c80f84a32039142680e8af7203d13d684a81dd212d00de01b90c90b62431a01bc037183513ce87882c321e50da687c800921f50d8e1a78db706d2133c1908d92869f0d8c27982ff069d13ce2678d8e89df12bc1f544d9982607cc02d83d0899f361405f8d868993379c6f4878d0f0e0a62255c09f01291296323872e83cb267c5658649138d078e60981e3011e07921d5cc17075a0eac2144453855e0a5a222c4b9069613ba21dc36107220cfa20ac963139d102646088bf0781101e50d8c26880327f45038663078a0a6450b8c26878b28541e243f18d6622a21e9d0710a3e41ca1e2ca1905310e567f18fe508622a8460b436d98362e7c6788ba6867b167c60d430f902230420dbcc0f0ed206dc152c775053108961118225051d01a60348c128523153425c84e4850f145428b82968487038c072828e843f1334265828e836f303c3b481b70ec908765338c16843716b425b85a4841f0a9414b420d953e2a8c14c41e19576332c55e41dd8a9e30620edc3950a79074660c853f192214e2075cc0f017203ac09b41a587ee0a1a0d1cadd15ce309a0c9c4bd0a7106365f68a510e2a2aca095c78f0f22309a00cca510811004600c8c1b002217b460c40c3933a0a4a014ca4f005100ee0e88029933a2ad200ccc19003200442474019803201440158029027204aa01cc6fd14a22ad201bd0c7219212945db8c16806b1594284401980322bdc21e401b8b7e108200cc02b0052014400c84c51825004601684f51836304c10f8c13005600b401a803b007200dc608802900a204ac26c813909ea306c148828d1596014c0018021003e0a6c008800f15d2086c0f0820f01862d8c1e98ce503ce124c60c8c6b031a133c0c98b2d080e006c5e78bcd06da115c4cc833d13c22722061cc1118360a34148845304360784565849b041e0874105820d15d2304c0d18c1118360a342298acb15d20fc40618c17198a100422585cf0875068e26484f3080e1bdc39881a3061e32fc3a283d104862f3c22b83c512fe10520d1c20d03c2068c10581db03ba12ac2228bcf12fe115a0d1c293034a068c45c4407880e1bdc219421b9596086a28ec3c11391146e73a8e8a85533b041548ec28187030c181812c8a332ba455f450986ce0f521f8c3f1060604b227ac02b00521364028812b02722ba427a45078d8a22d227cc7c509a513de65a876e89eb00ac01480510256136421e81398272303a26cc4d9183630642d7822d096e168464c859a825f12c4097421f843e306210ec21d16c6127a279c6d1179a090a264cc1118360a3424d891f0fce0fc460b84c90d960a4c10e8b63093d132660d83f7117222c443e85d10991090e45888b3061e090c16c421f8986159c249421b93321bdc4e487310ee60f020e8c21b043e271a0dec1bd03a21cb2237cbbd08dd10ae565842a89e3149461244d980a200ac014812b1826131457b843c89ab304c0f58c6d07a1134e5e283c3098f2cb46728b30841b083460844c5981e0c2c09d44ab9822078410688b6893f306429b8c9f0a75097e60c856504bd124e29b8c1888ff42b415f90ae887b2b2c21e447398f20b6a225c3030891111e25b85a288770fc460b84d118351006200843393322aea218cfe308d63f9218bd07120e62d0c5a28298852b04ec6074291920210ea146c433183102fe05f86d3181d0a2e7da8fca839f40ac15e902c834f435c18b412b8256306209acc0f061604d2095c431183617b4014802d0032304c2188c1b006e304401c803500a2014c01d802b00060a6c22384c50da60a346088c1b08662b2c48080c3037626644e481cf0782082c09588eb088504ae6088c1b0866240410587e703c2083c4cc89c915d20fc460b86f50da6) (q (ReplayFast.packedGroup 6 0x23f434dc68b11f11a665b1853a8d2f067c2ec46958f7e22da349cc110bbe31940e34691982e0d4423284288d1f1924174468d86060b92345c7e90fce0a4a326c64d05d11a2614c83c112e6281a343c6c5118207fe45c8cd1116907e60fc81ff07ad1a1660881f3008e07022bec4b90af91a0e60b86770cea028c12c412f825e306a340c173038913462688c1a8cff306c2d782310b2519e61a5833e8cef07bc0f983d6830b06142f9467583de07cc14b4673814e1082338c4c10cdf16b42d2466d86060bc4172466b9fe23fcc2188fd71f723f0a333c2b704dd0f3e56482c312160f3a332c54b070e14f2330d04d20c10e7681f9013073919767f48ffc8cb33efc7e9464f9f2a3eaa325cf691efd0de67b48f8486930d241bc46459d8e3b6a321cec71dc119061f68eb08c7f3a74758463d9d3a3ada1c2c3851d150dbe1b78e668a83392c733452f86de3982296ce4b1cc1147e27a85411d9113d61f6852f1d650fb61f6852d1d3d0fb61c2851f1d190e161bf84f51ced0dfe1b7837f1cc50dbe1bb836f1c9900ce007800d0536018c1c2803285430fb460c40958542038c04e82370129137652686ab054221d436684dc89f3059c0b084f88c232f4c52b44f397ea1e5a267cbf50db111fe5f98b5285f70bec308432785f6375c19384f31bdd0dde17d8377099e376201bc47f006d183623f860c8a131424306463ba0de420231cd06d210118de837907e8c6b41b483f4633a08e416a318d04720b118be80483a28c5b3f7c7fb462b9fc23fd2314cfdf1fe9189e7da8fcc8c4b3e2c7d046239f1a3e82310cf8d1f45187e1958f74864b3b9c192461d9dd20c9230dcebf1da5186675e8ed28c2f3afc76a46159d2a3aa2005c00b1d05184e0058e808c23375c1bb42fb8c220bec6d746119b56370a1b4d0e706d10e7e872836886fb439c8764375a1ca43b2070c0e11cd50d1e0708e68801703840058e6c86370d1c72740e18c220dd41cf837d01c20c6c70c4611868e3952307c3471ca10da687483688837436420d4037a18a00da306d0c3006d15e686085788ab742fc2bc447fa12611fa284d09108fd128e84684a2874b42241d243a3a0360e8a1d0d0190741073e80b81cf0a1240920e7c1cf20650cae79b832a87033ccc1c0437b9e5e0dea1bccf2b06f10c9677c832486e33bdc1b843579dea0d5a1a4cef106911506757852f9d3614b6744851f9ce613d672f837f86de39221bbcded064d0dbe27984f506fe0ddc7078deb06dd13d671c8e3a89e73754267cdab1b7d0bfe69d82fe876334e417f436987620da427990f686d30da487f43b18762133c27990f4899f0da487e447f88fe42ac27a909e88ff11fc85b44a3894642a427a909c894711fc85a43a5874a429c27a909a874b11fc85943a38746142481443a3839e40da1d0c3a10a12409a1d0c1cf20690e761ce850920450e760e7903086570e741d0832b1e8d0e862968f54873b147c7b1438187020e741958f44873b14b47a943818a3e3d821bdc37b07020cac7a143818a5a3d421bdc51f1ebd0de61bc837b06563d021bdc52d1e9d0de628f8f5c864b0c941bc855b1e0d0de62978f1486e30e941b8855b1e090dc62978f1286af0e8c1ab855b1e050d5e2978f1086930e841a4855b1e010d262978f0e868f0d1c1ce80e11c260dea1a3ce391c7d0c9e193838106f20dc470843279c7238f217fc357099e0bfc1a48327068e1502203d0a116c6428a200caf70946303a1e2c8bd1182230c45f840112e60a643318a01078a101a127c3c1053227341278a0282cb0a9c0c281648c170bac0bb82768a9f3f8c7f283950a9d182600089a112f2256221dc0010875168e15384b502da059205bc2a101b602dc04a4447983616b422341a598360fdc2d681a518fa168a303c2a10176025226fc2a7030e059223ec00108f90cde2578336881f0a8420740098012137a1c7c38f0661181617683da87cb0f9460c460388ba323422f44ab81d20a8405c83f9045612aa300c461189e116a0e1cab519922af20e0cc110382318c0e140d9855e03622d0c5a1183517fe2d18c1a8bfb205c60844218842305a2fdc00112b10afe15f8b7a8bf30b045ef45f7858618021e6cae707990cfe000833e8beb02fc60686d48be70a9c0b2441f883e305a211c423182d10962128c16885310a460b44ad857a12b2213c427182d179615c87de8bc70a8404a45e1853600ca0f3c1e718250e0e002838283530ae40d441c7838e30422efc1c11821020e00180828bbb070c60841c5838a304229fc53f183114e629c8c188a7b14f460c453b8a7630622edc2a70f550cb6003832c8bb3203460845d1902a30422e0c80f182116e65d18c1a8b632e9c60d459f80122ffa2cecb9f1835166e5d48c1a8b332e9460d45979742306a099c133181d04c60988c0e8b27166c60d45918ed6303a2c7c2a10d4915de3b78c0e86e71db4607435d8ed2303a18ec0090c19012e0258659182103861b980e11be204946f38de91be61dec6078dd31bae370418e8da701de36a20cacda70e2636a2070c57706ba374c6e8819506ba37442bb80e1063a370c6d58357099e0bfc1a483270a820d1c69c8c3b1a7506566de8dc1032a0c72070cda701c236a22c4c221060a0b920dfc1bf1821161e5638703067516161c88393051d0db660d8bc510f60db22c1cc13030a) (ReplayFast.packedGroup 6 0x71241dc0ef0eb120e63828da9024a374c6e887c301be36f41bb458f8dfa1aac434858e84ef09c403e8276906f3ab42b88eb51d951ef660886550f7920d64598cbf116d20ce5748c0e8fdb1c143f648318662331c206482f808607cc0e4482d957a331c5594767976a1d9a107c2a3041d20ae2d985a49053290c52382928b1f291c367858e89df16fc1a884ee8e8f15243a345559da215547568eb4904f0fdc2e7821a904b0b8462b82d890472914572858086c30d841fa86789043242440e47a981da1782323ca390f510ba632382e8861310045748308903f1cac3798298903b2b2c32a8730903728e440ccac71569205e074881489e341c483983d309e1177e60882f10bbd205605c85e281b7036c06e828e8fe7149c14b8b430fe5204e5668ab890231f6c82a480f86ce1802406c56f063d20266418424900f15bc33248058e2e1c541494803982e0d441f348018262315409947ff959a2b0c212445b88ba322422d43e7982e10a4623842281ff03fc1f382968ffb0d4414b47f9923e22ba3fbc87b178a2eaa3fac00308ea0a5a3f9c00305311fc660981e7187e07a23f7c7030fdb2b2c55a47eb82de1392018c03102751f9618988b688271954209447d92da11f23f1c32f00ea04c23f0c71700311f2e2a88f988ee72f142ce4373817a115a152c77305490d76607835d197e0dca13ac99915962ada054c271015209d23cec143028a3092208cc1b0b5a10423b4c54b06d501fe03f807b04dd1c2e6088177008206fa242cc1b178a1212372c70b0fd219a4326441f982e1b9420f473d982e029c3e585bf0dcb325421040cd95d21c3c55940c9819a03241e846c385720a62317cc17176a1da2203c4070e79183e20386c28a3f1e74317439d8dca1e741ce43a5880e0e920e7c79d039d0ec61d8860e86931b8c1a4437b8dc60dea17fc3b105fe147c77043818dc60e0230fc6e30c3d0d1e1d8834686370ec418d436f85fe0ec41b740e187620382320c3b105fe190227ac3b105fe13d2297c2ff076214ba3efc2ff0762147c76d438587620bfc1c2437f87620bfc1bf437787620bfc1bb412587620bfc09243ed87620bfc1f68eb68c2b002c30a4509880e142201bc407006d1836203860c8947101c25146338dca18ca318c6e50c610e863ce83a087471e7480583a28fbb1b9482147db8dca411237dc6fb0dfe0a4a1aac96706aa305a302c3050c091c263848a5115651f6614b828706a2139a029c1bf00a607123e9cc1705261f4c4af821c8faf304417881be8fab25e42fd47d3947e290414947d18ace061c18f47cf983215bc2494767958e1d9a3e6cec1056e3b0a3e5cc17014e16fc20f47c785da0b6a3e1cde90ef6379a193cc171f7610c419347c186060b823dec9090b811eee17f83b1070a39723dacac70e022ad23d9c2f105c51eb65708abe8f57267c3d4cac315691e9e60983030f4b062c0f447a386060b8a1efc3df1f063d947b6479b8836156c0d3879a8f4322c466b88ae8f33265c4cd82928d8b2304309c6c51165002e1d886130f42396c3cf879900151e861a3800a8f3f1c8472246e5983240e425e903a8763382c0bc8e0c85ff0bfc32b83b08dc71b8c3728c168f3b403c56c900c8f3743bc1b4479986360382365c7090d96163a3cbc0df06161b9a3cacc11007a15340bb81be8f232e6c5c78b2880b3016400885e0825f306c2e6812e8f1f120c2458c248d0307bc34047818e461a4414b477f86be1194300470d80c2303c574410d981e1c243868292820b043408284208efb018c3b84779978e2f442ff4771807a17823b7cacd15751aa63ba86510d521db665c87308ed71ddc3bc8c268ed3305c4b387678d7208723b2c0ab0d7209620dbcc0f0532198c0db4591981e1dcc36285908ec3159c2a14759861604b212bc9c904ae271a3abc6570bc102be02085e0812f02bc04b47558b8a169c2d2475398321d462a685388e9f0c2c607474d818a0a5a36fc3c10dbd1d265e286948dbb1b744e746e994221ba23a3c54518491cfe18182d88e7b41ac31d86c30e7741ec83e84a720ba4192102ce6f040a39c2395cec1119e3b0a394c1d30d25100e36085b50805141e2dd85f6864f3f0c7eb8fec85f70f042048506824b0bec09283268e4f3db47c147259cde21747384723982e028c23482588e4339bc0fb8e7088f73f8c23d8fe48e3f304414b867500861a4a38ed05120c91c6e60780bd02611c661ba839e8e0f3a6475046f586160b72379cec111a63b0a106cfe3041a3f92378c17709d5081e45a8207115d17ee4af85fa8ddf08d411b828e8ddb08a4115828e8dd7198c50046e98ca62d3c35b46e785e20b7210ac207042a0842372cf2506aa3c9a371cf2512ce3c9a360c5130d811b863d685da8db322f436c46df853210544b186dd9962273234ac8bf0d291b6e607830b02611b664618c268daf3f6c7f84097812e178a36ac30b05b1112618284488da70f0414c8971140d1b363e488ae8d8f41a483d46c38a12128c20d855b06ea069c1cf46c18a22309235ec8c105311aee1868c248d6f272467089ca8d6b30642b384928d63230436488b4834319444e4819d034232e439a46af8aee33041ae46a98ca21dd439a46a7983215340e846a5983608b42d985928d471a7c60c46a195a6195435c89090e5d1a7e2b78492833b06840ce87308d3b)))) (q (q (ReplayFast.packedGroup 6 0x189a145c8c905150dbe077836e8c8303bc4ab864089eb03bc4ab84f48a5f03bc29747df81de255c3ef438581de255c1c2437f81de0dfa092c0ef0249146e4ab851a87db255c07783ec8c2b255c30a400b92ae002c74a8eaa8837155420d41a78aaa069a4c3c8c91f5d26164ab8e909307255c747498191923ec24b9c9730d1232d4501497b8f8a2ca22ffcaf10cd227f22d3cc1b0b4e17142ff497792fa2cca02bc0570bc125d660d85ff18f6164a35ec8bf0d7925c63818ab492df05b42f9479b82ee16bc27244ad8aaa18343cd405580aa0144256496d85523ab2003c007184925ae7668e990c7d25a61fb88d28b8f171c2e988ae84bf30642c2825e8c87190c1ab496795d207824b2c68b0c9925860b788e8809b013403584d49107306c51c888292bb05dc474465d9ef219722aad0d1179e434a0fdcebb0aa907e60fc81fb05951cde3998caf0e6d0ade15b82b3052d256e116861a92b305b40c249579d0a08bc74344e989da31a4274495582a21e4a4a9c151026525460358296929f2044834494d9342268c149494b87ae108a4a4c9071039011624480448c8b19141a4409581760fe404a43af860a216c16c4045808a0eba4a3c9731405251622f8c5308c124ce244893286ef077429d412781da15f208cc0ef024e04646e98de706fd05960b78164832b0ddc077cda71b5206540778c0e91c73a8c75a88e292871c4c7c349418b5a12dc2088c7b0bfd1bc62a686f089a3173c1fb85b307e6328c268493f896e186a139c17504e50dde1bb81250f86374a49ec649133e2b2c4e6493b983212dc2f686a6927316fc2a6817711e615f427549378da22a1249ac2eb045a0b6a499cc1706a61cf223acc11007a06fa1acc475153e0d62024c04b00922732207c0bf081d0fae14b835107d50dce2eb837287071ff41eb8383052d24c623480b30c050e0e143838288af02f422b492f86ae3b2c76f492d8e222b3419d492b87ea0a3a494c0b5052d232e1fb8766907b1f241084459839e414222bc457192a11621edc2eb07b51dfe19381ce8ecf0f5c3bf845d01660a5a361c767182d18760b684e4843b305c35c821c86af232c1ab434991960d221b8c8cb06e116ae465861c864b232c192421d982e2ed410e44278dee20f21a6cc17052e0f5c1a6842686b31b0c14b433f87ea0d6419f44078702101c82490508b5316a42d588ae8e7f17b439f492587f628f460b4923983212bc48ec54d0a79143e0c5850e8d1b0bac346491983ba153412b89158caa3042488c019054e0d82486cab7121733d455d443d95d210f2482cad30caa1cba481cc1b176a28cc2dc48fb8ade127a47bc3fb06750f8660d8a3907c123ce0bb82eb0dda027c13848f198362fb4522859c8fcb05d428b84ea8e0f3b3c2aa85710e0d11ce607806702750b7616e84730fc910561e084150ca61ada474c5bf04e1239e0ee84e5097b12f460c48e59832154c29c473f8f82315c39f48619cde218473848e385523b2a0f0cac313320782330d07920921982463d07120e62d1446345d18bfa32c42e848e19586236a46fc0050531237605884ec8fef2fb43fb48db95c210ca46cc87310ea0a4a46bc7c50bb5234e60d82030b3923462e185ad0b612336609830307d11e263c18789062d232e77682f71dd503860708e5d1cc923267d38fa507f628f460b48c7a0e21fcc83946ff8dfe1a3a461c19f0531032e13880cb04e522f61a884e291770f5c22f48b98626247c09648af83ea07c461244bf864212fc2f9447388e60b7240cc2cd103122b65e5859e91571c4400c8ab28d1b088434648a986260c0c45a456b9fda3fbc2b58fcf0cb11266547849884070fec51c8c1683f707ec10183d6914b29145728ab29143305c2138c4b0851227e16d8c5b05c1186e60d85af0b41185e30d86171d823b0c75c8c7f1d5922763f682d8912b0fec2c047db958628e455f46e38e6206ec397463385da18c611682e489bf05bc26f43a3874618ca1bdc3a30c610d5e1ab837a868f0d1c73e40e181c239fa319c7db0c650e063ed905686570e04371832b1eed224e1c08f728e270e047b846f981de1be4607471181de1c4c60742f785ee2444608410d81de1c4460740e7900a039c16e830b0219223e60d822f0ee50d862c2828f0afa0d82403c807183119ce60b85bf0ce51a063408c108efb03743be47d5932e1f52332c6651831215603088548fe714a43f9443b89720fd41a5843a90db21b43d787e70bb50d1605583448a830ec42a046cf8d5a1b3c207488d8b32222e2f88c1891132f0c2cd4139981e04e462d8132910f2fb43f74883976a166243ec651139921e64d28ac315751c1655d81e10e0a0b7243bcc19077621be2a58538874340141d0486980ca178242fc2ef05ce309225fc4bf09820a3a338c66f0ce212fc14744c5981e0184262485b81d203b41474859981e04dc61f81388a3f147c31848578902309242ac0dd0ee1214e5638ab8852b303c09b8c4105291f767f681cf8fba40040e7485195861592427c14b0ef6303a426cc0f00ce04d2425c733195a1cd2424c91f11f1211e6f48de702961f0c607419b83360a6232ecf8f19263e421cec65d0739210e51e8842908b046c421c3f7182d21063f780c3933e030a41fc0671825168660d859319321682406c80d182520f65748ac7157d071e60881c7187a) (q (ReplayFast.packedGroup 6 0x172c612408382b6020a3dcc23104661612183c91f060d148e60781e30a4518ce2f680df0c651b863dc86e08fab28848384633861618ca2cccb0f0fa9165e2cc8cf70b2d230676583708a4337a46f381510a410fc646083f08a43211c2908a1891c72ccc6688b2e83a7074c60c47f9979a1fe243cc71313051f0e0a882968dcf1b4445a41d3945a074a2cdc99910ca289a0e9cc19183628e46088c1b03a615345f68a348aab1944398452b98362fb444141d383a628b460c434f803e0074010871e84933e7431341d398362f146088a391832074c29585310be215542cd888d161e2c44440846d129a1ed20e9cc1b1472306460882eb182605dc2a68a4b037e074c1a7812d049208ac114825500560a4414744079b7a303c6e889a70f860d26322857106910cae1a486410ae21912124cc19145a42e4608854d18261c84723831b1cba39944f78ead01c23a9c75c87070016185c76b84f7065615bc7bc90851d320bac52581771ff2074c0df86e7069e04b44f3822b04521c4401588e30c7e0a3c2be89ab05221d4c43b88930b7e092443c85511eca3e1c7dc8ec115c218947b68f9d051619147e78f65080e0de4479862c949730442a68478880f3d941bc8a3b12d615ac7ed866b080d11e660882eb08f1291e2f68a391835290e25b86a6948303a416c4a3b9ef21544325447982ee0712003cfe508f2001a3ebcc110a9a05dc3eb4a37983621ac4814a35983621ec5e2836d0b3212f42aa483381be20ca518c81f00060ada1bec0b90c050876569821c86d30df41b443b78b9e0edc2d2451997da1462516cc11096e15343cd4a2b958e25da50cca191bd128a62b88642944f2ba448f8687144914663878518944b0f0434486630791282e1fb86a48e571cac264423d91263e1a05bc23d016d22b65f58aed115904ae6f4812b1bcd264605f845e90671c444194935926a316c30749778dee264241cc71110b620ce4198aba873f2f0c4bb437586ea0e7a373c19510721b9c6de49ff90b6282a41bc83713552616092852c93073e1c4c0cf9d128123ce4b58fda8d5b1ab442041e195c2078240cce991d4218f44ff45ab9fba3fc225fc0bd10b10de61bc89ed0aa1069e83b81a686933a6427a864512da0d2200ac017002612fa006c015001a23ca26fc15f103112d625a822909bd0cae2d5832a864b0c94195461f8b56187a20dc3250c3d0df620d837c86eb106c1ba46279302189a4b5c9811f9125064c08fc6868f0d1c4c240e181c226121b8cee506e1246673d8982836f06dc607405799b2015a277c9990fd91126388844889a3250460d434389a2306a11dc54b12310096012802109dd0376260823a80670374019433f86860cfa372c99b0dc91f463e88c128ad715ac19348e391c625aa511c043028207cc02d80828ff31f143fc498b931641ca3fcc6d10ff11f7e2d785928a470ee419743498fbe0d22290c5230a420a5a4e1c9c320e1288659d907286af3b2c32142ff85fe0d5a433c7c510ce22ca50fc197052516862d685a08c1f0bac11682e08b3f18d4307454f8a3618f2203c3a1080d11c625183a50b3d001e23880070a9d17760e28c390bb9287617b8692943715c476545799bd205446f341a7806e0e9420d857906fa069c1b4481982ce2062505c30b05c90aee01e82ba92c7258c50589cc9433379c4cfc153133d285e343869505311ca665f82de85770aec39449eb93d6303a40ac09d1029114e8389073062e14a4293845287b320941ec80e50641285629384ec94130e04834434180d20d021aec66306b91dae59c876a8fe72d143f949e79c8e30446098e5d0e42279a4c3c24306451f2e4c387ca940b3e0c4f64a018dda0b922dec1770aae16f427249ff92d60aa4765479d8f3a303a4facc1b0962256e4ad8c1a89ef3b8c1b841b7836e0a9427b49ef9cf2260a4f6cf99130d27ae18a8334932f303c38f83b9132d27a656188050675279e296851a93c708c4119828e88b701dc042845a93bf2b0c0e148198dfa20624e2cfc31fad181606f86049387232483945e5917e17924e0c51b1d45101e1d181cf080d11ee28d863e86b33f8c7f2847b06b11efe3df8b45098d26f62bc81a686b32a8c1ac49bb9f32261c7e141c798220bac0e349af856e001440f496b9d4625aa385cc1105d61c2a4d6c0050991010602081be92d73ab441b8eb512d526ae76f83569353146c7518eb4934f36f46078dd10f8619024d1cc1b11b20f824cfc15518491b1e05e857e8c1f1b1c30748c98a4e14a414b456b9f8a3f5c2b588c91fd9265e0598858847708ec4ac4033807e00ca3f5c0df05da1622327c5af0fd5192e325864e90032004607488f845a223a4cac16f0be5264e17e82e705c11e763ce813a88931c0c37b8449181d26465748aba8feb2b1c397471984421f022cfc0370af21c622c8caf30b3d06de2c881b6841b3f8c7f2847b0fea08324c7c7c903d50ade76082b71d8525ce15782988aab05dc2aa487390961cd432b81be8fa725cc14c405790e621d43e940118022015a4c6c16d0fad11c67f184711fc9262e59d8b41184d262638086490e5d255e5018cb5140d23262188fb88e33106c0d387188cc3417483286608ab7156c0d347bb8dee2b9455d45558b861392203c555080d03be4ab80ef0f75183e2aa860e8c9f232432742ff81de255c17f46279192) (ReplayFast.packedGroup 6 0x2a3a2efc2970cea010c2ef4ad592620a5a52dcc170b860d4c20f48fb870e23ea4e7d0690c6e296a28dcacd0a35010660885530afa05dc02049239826018449149339266305a024cc110092273c0ee81be877f17341df49358bda24d2057c38d015d288635089090d7233145104ad18b8616fc2d78c171472165a53ac15f018629d24a8cc190b0a1a8a2f2c7b10bc9031606289508fa71a1c34a82fb0fa5166e2cd891f0d2900fe072803f10d125ce392897302f5212643d8848959f0c842d24ac5948a2222179c2f30bed24a64948183052d2afe0ee8b630a7d25be11f896e92970d4428a84e88d631ac41e046d38152252a2f1cc1b06421042056c6b10da5026604c80ad0bc52af602d813a956312842bd47618aa60eec3b04a0185d62802557c54d14992ab62af856d1849284650883c88f330a3c2be896e85230d2c148458d8b8616342d846eb94221baa2fdc7990bf52aae281831e91132f0c4448cd90b392a9e5228aa695531f2440644998d9212645424aa795961c0446d4aa5897a1a9a53ac7e90c9906361e18999031903ce07980f9084129561dd8a889497306c25b85ed12b528fe3c4898a9453304434585c08c630bac31847cf98320e4c3e7479b9832159c261853e82170d543cd41038206042c271400996ba2bd400447a59826159c3d249cb9396273a4cdc0191835056e2e2815a8bbb30440b981ef0bb91f7e3ef8c1a8d1f266c347497188522b344b849e79306292c271421b8bda086a1a3c3471cde038418d8e471c8a31bc73843fb982e0fec52a43ed83ba2d4217fca2905fd0e161c283ec8d5b05843564885870a29d21f0c3e11835176e44285da9247279c609491d923a3062283c567124500560078014860f0c1c607421d843a305a1ffc553183102de1ff80b681b3028c06c42f985f2141a365ca510d95286e50d8c108eb70c4c3ad4165897605922ccca3f0b311df61c9877c9547029438348899112306a00ec021003a05ea550c027004605ea439c73305ee21ca363c6c7181d12fe25f8c0e8e9b13ac3a681c4953f10b40d183c8953b05dc2ac836a88db306c2368484925307a454889288b2f165c60d401b982e0d4c00d4a9b897221da50fc355093526fe2df834b1011075e0eb8a1e937326fc1e089b90dc522f646488bd052d1d36029874c8ce7305c1a9867280bf017c1e844d998260c2c26c4a9998221ebc3de4a9787820d5436e49cb995e272a54ac34b09cd2a4e32a890f0e612a460f4804f063d046e574811a951f11a42124a8b8642216c36a4a899832152c25b8538816f027405b4a87897a0f92532cbed14c922b648f8b5d11592a0e607849d026507fe36c886503fd2a060ee8538830b08840b7818494ff100455b488194da09bc05a809103d51cae195872b0c891b2e44086ca94fb2b2c3544a79983621ac5e283c694ef305c24385bb06a610a22edc7e70bb529d61f689aa94e71004570845c94e302ac053841294df1d1c29e4a6d811a026c0f5490b9472305c1a8890a94d3303c06d8a6894d7284c4e44a69851e018409d4a678e062b2c19d429f83160c5414f460987860a4c00c860894cb28e42c348558db217e2361cc1714721b0a30ec54d0c39205606d8855102a0a3a48ec56f1239298e49083cc94bf247c3d0498d8f9222ca404c17705211f6e4cc87da8b07304c2b780670b05141e2458506810330442a6898c80eb020403a845c8e0f305c404842282733a8475d870680f301e409c808100f6108a03cc07300f2108a042c6b9158e1cca03ec08500fa108a1fac3f506ca180206cc469016604fc06c4a1b8a9a1a022dbc5ed111905a62db816887db06541d88e6513de3a8c1f68a1b05fd296e83d84ad894612b2003c0071fc521f6508887c945313d4514498b931641c22eec5dd1821296625e84b70b71295e25782870de1294e2b382a083fb15f40fe4a4d983212bc2b3853e94773d9451d44ad8c1a12b42ad8bf106e9081604f85e282f739bc7388c13040a05ea3adc0bf0eb604c23b9cc1b10f61dca525c08d01361fc251ac925038525b660d8bc311e1242e101846507cd1e561eb83e68aaf08ac3e342f598220bd43ca45078aae141a428c54d183120661318251113d17e629b85f88f73242c13a46c1981e0a1c360805b060205341974643983617b4352451b86762af44d0880485ff06541d88e6513de14b428d88191d3213d417f896d0c851c5638a89a50f721c0c3238c1b096e1c541c883930f72269438186471836214451e85ed07c1288656986550e591c565108c1b0f721c54323899891af05d428b84e68e2b1c5c38a8a21183628e43dc887b0909199e0ba88d709c50b363f487e7059a199a516c20b0531289e0b7828e944312dc51048dd91ba13920f0ca2f03c1235e062809303d91ab61e188d6856705d4159826e8bb72c442ed46678d5a104a15ac313056902860508666944317b435149e3851618a22c8cbc90b211ee65f68c1b096e1ee235dc2fd0d751ee65f68c1b17e2186c3dc87ce8b070c542c148c384ae230a1f0c9e30fbd089660d887117da0f82111cbb50b2d0596111816483fb0a3c112816482f707f414b40b1816209ba0b4c2b104dd00560b4817b0029279e18a83e88bf317e461349a78d72104a4c1c093018a1fc215ac7c9063d0ac615a82b1052d23ce84284a2916322c466d88b282b7))) (q (ReplayFast.packedGroup 6 0xe3400845078a0e306225fc275080212fa3d6c9990f59229630b88a4864b13dc19248a5914a0c923f3c12507611ab67568571107d168e43281670fce1ebc35644f585ee1b8a03acc0f016601d4099443585d610d20c3c1870b45139e60c875509cd0d2627a834894532b2c38182568ba31744608439f895e0cdc104839e93072d5c59d839e922b10b46138b57140d040e1a881030845200e260864e8abb211c2bc855d0991145e28b8c168e8f17741dc45a583ba153448a849a8a2f119440144e7955a1d1c29f44a1982226fc17a828e88c7018418f40498dba0122013cc13182e0fdc01383e708ce118c28b85a50112022c27284e70a921284023831986020c643a344a192f2128228bc42f0b9610dc42c814307721d1c46e44a1930614a428b8b6311c50c762b684a1063928462b6831c94171c9443086de93d7303c03389ea8d4b10b40d18a06876b306c1da86a4940b269455d430f861e05e40ee84e48f2b305c1fb8794939f3f3c19349af81be1d624d3c6550dc52676432891f0d0d23a63908c12904f17b441348af814e23a2028cc13115e1fc2018c0510061210e42189738406306a4b2c7110e060b624a9c5ed09861692339cc17091219ca34fc69f183124de5e6893688672ba421945f9898617b42fc49278d66104a492c067095114ae2be86a6844b306c1128cf70a5524162e185ad14f21db61e18c1a8bf308b42fc47358eda1cd247ac3750be20da22fcc3f70bf1203660980671019042e2a6810a8b232d744938beb0b21236e40889ce80bb050402e813c9197090c01ec28f0b0a00f443448c380321212373cbc70dcd22ae2a68192914b04e427b4587948e161a451c5ef157116261758588821712dc085470995d21c2244ccacb007122261eb8aa3052d188e4f989f91651188631086230cba3e1a437c5cd119514b60ca852c90db043c09d485d8e062b8413a413f827e02cc09e48298ff220a2013c02700421e5460b44c79052105a144ce6513dd0a1660b82cb07cd09f6144827d050a309a109c2390f8108061008213098d214e21e8dd28a33266428c41a59836173425881a4907f3ae4767482b8af226ba404cf790aa22812097cc1b07ee04ba3ebc711145e2382280cbed103513f627e8501063d1b4e43089728d5f2f3c34a44ff89fe2aaa326ca3910a517f625e8b6309fe2cca2fcc5cd105517065058c1a8b43198c508457597da2292235ca2f08d6305a2acc8891835150e47f886e88d7291452486a4882f2b2c46d439b907e2aa2103c91f0da2081a169cc1300ce304c0c38575063d0b16570842a84f7160c42d41c783ee21746084171804e008c60881710cea071a12bcab719e62ad20ddc4bd12d905b63578c0e80a705dc0294043982215640218c10821b305c1eb8706805f00bc60c84b7097212ec42d8c0f183610f2023cc1307ae2a4402d856d03f207aa021c6810cee0f5c0238692805f095c4d285a10fda0b4c16b85c1182e150c43d82d305ae170460b8543149e294449285a104ae0434162802f159605b2017c5bf005e0e6c13a843d15ba010c0bb895d0c1609dc538847900a602d414b8691082e1392021cc0f182e16fc169810d058a30442098901103a1a2c32a8a7103760d1447c88e912c21afc10b817910b613cc2fe80d3033e2554369402f8b42043406f8c0f15d210fc56680df181e038c16982d70b82305c2a185a104ae00bc4d282c5014e16fc39e834b051e0a9c4ca816f115609ec60c86e5012230443eb80430f0105b616982d70b82305c2a18a4f14a224942d08257134a043455b843f15ce2b7460780df11fe0e6c2df88090c92262439880ab11462264235810d0b4210fc60780df1012095c4d282d305ae170460b8543183216fc1cd8ab7149e29440bb8a9d09ca26fc29f835502da230c36e446b982228a4345869d079e19345a5821713b611bc0d1846b0732006a235c9cd06aa13a42118b4108d617e2404c5c1182e16fc16b810d05a6095c2d08543087e303c528801907863064153885b01a61f1443688091821230e4ed896490df1acc39b461b96c614fa1cdc8510735173e607805b12a517062d08257134a0b5c169810d0c8e186a2d0c2d705a62fb430d45438b42306a1cdcacb1822240432a86e3134a0e6c0ee89c90782186c1058bed0fce1fa400c87ee838b211c39289ad02f505b6608854d01d203b416982c510b61e640b681c5039a304a158c5ad07ee0ac2246c54b0ade150a158c5cf0b490a3660887e7153109c61e1888884af09c416b87df0ea62a0460c828d182e0b4c0868acb0076037c607848d17da306c1fb841080772b2c608865511fa207420986e30d560ac44ce803b04ae068447a8a2c85632b2c608865511fa28a434587b10f5e0c3c06188c284e30b5c3a98c1115020a3460b82d3021a0b142df8a71056209c221fc999087d0ac60bc87531822240432a8acb056217043f387e90032186a158c75302f2170447a833a851b0b5c169810d058a0ac44378a810ea6304448089a7120a195405585af04e205e414688f50b810b360f78692851b304448082cd051a19542e0496784ee1d32437cc1b14c91f7e4378c1885630b5c16980df181e259c51e8a390fbd0aae1588adb05620aac5564adb955a0ab414b41738b5a232450a841d02e60a5a50ac35114292b5e60b8a8f8b5a1e02051cc170146) (q (ReplayFast.packedGroup 6 0x24e60c80930caa195c2a681c080e7305c2348073084901ee539827480e702ac1898069014601cc03d87370e8a04cc1ffc99914fd0fbe60780b30292125c0994343982e0d4c2d68428842b14cc1dd806d0821024e47f83ef01ee2b2c1a18491182e051c3598897012619dc12c40938b2e3064189806907a22d8c26a8c1b0abe15b44cc8215139a27241aa81dd0126107a10ac3c113aa08521f7c8ff01ee305c1f7867704b10fbe60c834318360c4c03483d107fe24fc2cb856d0abe024c60b83530841024e60d8a5100d207ac60b8259005e16ec1658a79097a0f0c3348c0f027605341eb8a6d012610721a1cc17068616cc29b414795961c0c189806907de1ce43a28c0f028e037c09d453791fe03dc565870308420d544cc89cd13b609d21a1c8ff01ee13d2083c227068503de5658703062601a405583ef0e7203dc08387450275146647f802f0eca096409d81070e5d124660c849118362b2c60b870300d200bc4cc85188923124460c8ca30a3b0c4c01786308923124460c44f5982e0d4c2d68420892301a42488c170c8626643818069159613d2248cc1b13322b2c60b8703005e14744cc84908a3316fc3488519091e22e228ec51908ca0d4445045198626303c53f86db0eb61f8c05e867503d62f144c644f5982e0c4c37d802f0b5a1a4448f8bc5181e29fc3ad87e3116619d44c7448d982619dc26a41038206305a199cacb00321462013ca45004d0bd617a828e82c705840b1833288fb28e45d544738f120c5c3c5898a87bf26041ef894088973f6c3158ff10a3e0e8446d43eb897a25b21c2c7e507d5004e21483e7084602ac56c88ff0e5d003e009800f0a550cbe608854d0bb9086e423817a837b1ab474c813882ff12dc246417d981e0c2c239417387ee086a0b5cc11182e15342ee8a8e820b1e1c359872c818b07745264079934e1472013cacb0f5900062f68c1300f200040be816300322684013844b02ca2b2c41c40c18df6305a03cc16b02fa2fb40b180191081009e37a816302d605f400c8b0f12f20e1460987f1178a3ab40b1816b02fa18241aa89a100322c3c4bc85ed0002305c2d7880d08fa10f40138c13087a203425b85ed02c605ac0be86091342006430d8abf0a9a304403c89d911d101e62f684b70c3615346088abf181e23a42f689b115761c443ac402791c6030459487c907ee10c403c8c1707ee303c18584b70002009a03cc079136a26cc1e08bc50bda05fc5658c0f06163fe40628ae10d921c140de8a84818b0abc40f8c0f061636f426480c500c20c8444f896509e903168248fbb0aa23de47b28ed71ba61f9c31e8e5d1cca14dc5218617083618941458fcf0c52147c41f84f7128626047ed8ff10742204482e90690c76303c1858c1703d6233472285411d6a24bc7b68f8313da273c0e7905120ca1cec84284a3006e0dd44de83a520ee1984229839d003a243203cca070802303c18584b7182e280c03481eb00f20314607830b0aa6037c082832e818b05cc56584010caa23a423b81dd169a13b450a8b410fe603140d181350f06241c388881c82e705cc60841bd85ee06f2486c659065628ea466c4b702e715340f98172804f154c06f8825020a009c1208a68901b12dc2f6816302d605f430489a112f2152c30d880d136e255a406cc1302fa058c0b5860906aa303c00085ed0a96203425b85ed048208fc43b480d8daa200c42d47f18b3217e460b46f582fa05ac0b1801917da2102342c5ad159d189e1fc892a8bab2b3455d40c7934a2ada058c0c70161154e06f86f486231754188450f8ace143a22bcc110aa61a121b3c2490cba189a151c3670bae127422b4273854609ca38ac9811282197632e8f828aeb1c3c2ba405398220bac02940bb817600bc4f58c128177123c05d4335981e018c19a40bb8176305c6098714840b0bac17240bb844200bc21d80bb040a0e4c0fe8c12840b304c2b7849e817702ec1fc82048f771bdc565890c8f4f2b2c3dd46fb8472209a13dc27b13d5013e3d3804f119915de45a82b5116105066078141157906ae25784e882db15dc0b68990821319d40d583510212138a300c4bd1239153e4e1814909e106560ca89191cba14b2154c54f125e0d1c1548a488b63304c033830b03c514de4f7879f0249064629b81910b61143623d879f0c7d060e1fb85cd0ace0c2c188823f0482060a252cc1303f21fc2231cc1306162032061c0c314510cce37d8901094907a603383328307118c0fc81e907a2060c02d83d688c7304c1fa8601051e14342314a499d5a11ea474c65515962722092c125123239744c248a58a8227044748e448c2b185445243258c7a290c30b86ad06490dbe3f3836e92833e7c4a0496b9f3e25aa313cf9f0c4d224e7ce896a8c43224c31049ab91263e22389c7130c410dc67668370868f3b344d5400b868e002a070c0e11d49290e0708ea68c7b038400540ef81de18f231fc0ef0c7d15060778ea2832b06542a043b1832a0ec2092c1250a8122264448c16925324a4609439f897a0e7a138c271183514ae2958c18891b0e1c24645fb94aa306228dcbf10a350e160be85fa85ff0e1417f45a58a9616922c3cbf10b0d24964928c1292df290c60c493f976a296a47dc8fb18310c461888ab0898313044b74389927e306a01fc389007d28f60b08a74945b2b1460d401181da) (ReplayFast.packedGroup 6 0x1d7c3dd402d819e021c4218c19019e306c5f68069062600e45658703181e29fc0168c1101e2305c017871b0b46244c0438019148a1d6c5e282df124204ec47f8655028e045c0268acb156e1acc1e7865508ee197c1d48add0532096c20c8854809b159c026831f03c6142c3b3408798362fb43f74039923e033c60d8bed0072210c3f7403980d20c4c0788c17019e306c60c80390bce17ac4768353005a304404384bd0a620f4415a81f907c604042e18a7882032fb44b88acb0e0e0f9c0808018810f03c460b80cf18362fb43818c19005e152c1a9802d1822021c2df8069062604ec6078c170e0623fc46e8acb0b4600640c7801308ca0f5c1dc81510e61021e5658ab48073033c60d8bed0072210c3f74039805e306401c84bd00d2303c0678c1b17da1c0c0168c110ee6168c00c829b0afa02e436d840104e900e60678c1b183203c460b8313005e152c52685bf1832152c30d80690276305c1a98c0f17da1c0c46e84e5159629fc01c8ab7156a04c44f880b9049a21dc0c78087002607ac03583d68243100441640cf923e23bc067411f841601e2038c1dd11d101b660c8c1707ee16b422384110bf601c403681110e0d0406055816281ef30642618546819f30642f680f1182e16b460c8c0f07ee00b46088703062623fc03480cf1596195453f80f70202033c60788ff005a304432a81470d661c0c5658a7f00d200bc3ad8c1901e2305c37d88ed079e248448984b714521fbc55b8b9b171e168c16f8019023e16b460c83f70f360efc2a48182823f047c2b781d10aee077444887bc823f27dc23b89f10cbe1a9408f88e28203111c2688bcf0202249c017875b02220b7c0098a9682030404400843704b1047e59e8298822f1aac20788010e5d033e0788c19096e0c4c03483e50fbe15b42af838d0716305c1a985ad07ee00bc56783210276171417280cf022229dc42b8428822310bc21b813081e31ae40168c1111fe19540a34075983212dc3a8402d983200b411285ed0a3900b660b802d07ee306c5f68703159623da016c999183223bc01640738f0e150a016c07315b21c0c1898069156e1d7c0168111005e04ea016c02d00d21c0c0398ad9156e100408b82570ebe23fc189810100ea0b0c090811f024603c4355872f0826195c0bb81be81e300b40f980690e0601cc56c8ab70802045c60d825703de1d7c47f83130202066460b8c0f10de1fbc0e48677063a0d5455b8257084227dc4f8893d13961b741a0867b0cfa11fc30883fb048e238c13f83ec80eb305c60d867703e207d40ad807508c219d407882110bd2328c2d483f304a6108a108cc1b142216a4116833c822f30640398ad9005a1c0c5f688ff00d20c4c55b875f0202066416b84010fde045c08883ef026619d405f80050d7a2f1416f88670532125c00c411780e62b643818bed11322adc16b82570fde072427e8069062601cc3af8c0f080200b460b811707c208441a88675005e1f8a108c073022e305c016867703e22b6410844fd80e62b6460b802d0cee1c0c5f6889900d20c4c55b875f05ae303c20082570fde07240f781f30a6e048408f8123063a0d541d485670ece13f429f453780e61d7c607840117da305c016867703e22b6438183e1084227dc4f88211049a0d5449e44978c921b8a1d4c42113ee27c449e824c863b108c00986570caa09ac0df42118ebe303c2008bed182e1c0c034842113ee27c412682110c920ad400985b515590b5e3818bed156e1d7c200831300d200bc38d41c9982e00b40398ad90e061204243831d00e6305c244848709020ea4016867703ea2b64381831317da22643f78257156e10043af8c0f07c230644f889f703920b5c126431d983207c40fa8c1b02b6125c5f88c1b182e07bc0f98313123e303c29b831d0b5114de08682530679125e0f881f51836056c60b81ef03e60c4c55b8401092e17a465185a9021a094c1f9449783e207d460d815b182e07bc0f98a110b520434129833c8923294412642d7981e305c38188ff00d2063c16b8731002617ac09d85b5133d0f860f781f30b8e1d9a0e4c07315b200e43818ab5156e305c2438c83090200b433b81f103de07cc4fb89f10392159c556824d031e16d400941c980d20ad43818ad9156e27c44fb891f181e29fc12b831307c22f3c24887d1095e07243014491950e2ca21f0c069056a1c0c56c8ab713e227dc48f8c0f14fe095c3b3845d017212441f2838d0af909365e28019078625ea0e4c0b90ec100b60168c1882030404436402d80e62b64189806903d60f4426a87c916c614dc01681c90e062fc413a89f1080210fc60784211332226424b8210839317b460d402d982e15342a98bed1836104425b8539137e05dc1f0824d005a07222a9cc170aa601a4189870304ea27c4200807315b210fc6078421133214dc1e88b6303d61f2426a8899042202f401781308aa7306c1168410833306642aa4211842201a45e28b290786197c49e825b005e1af43ad88b08a6f01a418983d10a6e14c454e8c168a6f01cc1cc8069062613541e88b6303d614dc5f68a89183514de3e4870304ea27c42488a891835125e607831300d202f416b8130892322ac5e28b28884327444ed8ab681272fb419d809313ca1e42049cbed156e2ad44f8879080e723bc03985bf182d01ce565870311fe01cc04986910ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x266447e8871159607ac087802d147900f624e8067027d004e0a58bc51832304401e854d10e2004c180853e80273064017814b18221534009899905e20cbc5f68703041a305c4388acb14fe265c1a88092807b30640098c1105e20d3c197814b17da1c0c1068c1710e204dc48f899d0e9207a460c8c110a9a052c4388bc5026e0c040ed891f0e920b541678013065e083460b82f1069e0f5c5f68703005e2b2c53387bb113228d420081c102da305c21d8c11012e1c8c01e8115010105b62ef800506b6242c1528a1702da24120f4c99915d21c2406e83c1112a1e041e48669120905b632d816c83830e6c3ae8a5e826f052c5f68c111832299c1018acb0026083460b82f1065e1c0c017899914fe265c2df8516812705dc56884e48027052c60c8c110a9a21c45e280930d4e14fc5b1859b181e0c2c0a5809318221a9c5318c190a9a14fc5b18aaf00da41748428e47063636f40ca8a430d5a3fe41068c171d5a21c48248e5d0a5a2a7460b84311f9e3eec2a88f790ae2391c18d863d0c323d9430f8625051618a428f8acb1b7a065447f8c1918221c0c2a6872113823ad4460831d1fb63fc41d08811002630440178630802742e42cf801303821e2409b41df89020d0a09bc6510e69048e05c81e88127052c608820d182e0b1c16780930a0e0cf421e40938296024c608820d153a305a049c43d1ba6303c036908520ba30641638a1b05aa0b3c723831b1b7a065452186ad11fe052c5f68ff91d5a15c431e861918221c0c1068c1708623eec438802f20923d945658a670c3e080c528832704ea2664200824d0786048c14d89890c920c545b1853301561acc39a88ed102e04dc3a48031049e0cfc3c6879903be024a091cdd3181e417460c82c7143617b485c82cf1c8e0c6c6de819514861ab460887030e4215c47568871005e3f3c1e18649062a397426c873511da14b409b8749138200c44e18eb5000a23042648122867b26946078c191436052c5f68c110e0615340178acb14ce29fc1018931129600c2126cc1708623f3c7dd8ead0ae2391c18d863d0c3236f40ca8a430d5a3d9430f8f790aa2189414586290a3e26645658c190bda42e45e28bed18221c0c2a6872110e216340018635095a41ec834881107423fc47ed831d11823ad44e089851cb9048e091824c864f052c5f68c111832299c607854d041a305c017856f073607a40ed891d017e02e41c9840b122223b418a420d8296266438185008297292c60c403b8a9607742a6803a8063304414b8675006104de60780b3029604da0e7c4af0bae0d7c28a850e81eb41747e7856b0cb2073c82890650e76128c01b8375137a0e9483b866120e241cc106839c81bb2b3421f40b79822303c06e80b701e90c767b28f790aa221e218ac06d0dfd0c065b1856f0b350be67b6880881fb01a41f440f5981e0c5460b83f7181e30442a6832f0b5a145c3a38a6906961e541a781f3028203f407a419d8da62212009c999159641cc3ea81c10026067458a8a028027266460d83cb14f22ecc54f400391fe41c483981c10a52000c328887d07ae004a0e0cc1108a60c5c0f986e30cae070216bc1e9181d0b0e05c845e828f1c944308146856b2b7c5608ab684ff3f3c335827f1fb50a1e7e7862d0c523f6c2188fb9007109fe449865d12d500c6018869284b737a43c68de6849b18840bd828b0895091e06c8286842b0f044a382988423073c83890731fda08365a285290419082e6f48de70af21e341ac420980b613520bdcf79047a05ea103ca0316662ca410489b883e3173c1eb41d78c8a06667b78f830f95065e60886830d25063e193845882ff3b0c4678ec081eb107c07980f50d2505ee2a88980828f237c0bd40ad840e02b2099c1470a7104462c8870f1052247c3688bcd0f5a166c5648ac116ae07fa087cbed00322ad2036cc1900da29945254093981e0c2c017813a80db1c0c0368c1b10e204cc47f842b15962fb44fb89f1067623e40cb849080e72f143e9406d8e0601b2009c355002501b603685ed183101b6099818f10ca306447f807313322b2c60b83f700da12dc2238663133a2f3c0bf8a170b3608ec30d4073885627dc049406d831e04cc4328c1913322b2c60b83f711fe12dc036854d0c36024c22385a7179e172c4b7853f0abe21940998695181e305c47f8069005e0c2c09d8111033201cc14c8689000a100436d87e3017e19d40e487a080db305c2d6818f0266219460c899907ee23fc0348c1103d601b42238bcf0d2a043a049c99915962fb444c80290126075c47c41eb95962fb444c80290d35044617c879c821f304432a8c0f13322b2c47f802f061604ec08885190026043c1aa803b137227320c7cc19182e089c413417f826605fc25b818f0e9207aa0f7cbcd0d2907ae3578446839301a43e481ea838b2d8c2b78a06833708e4017866c831f3064565856f03a21a9c24f81dd18222694474823b0335060e4388c1a82c7303c18a871a82b712dc3ef41478bfa14ea044c40115d21c6a036cc0f182e0fdc25b854b08222a242d383e506c6022410a806d09ea0c042408487155904ce432802c826327b44b541238c820d5a08bc23d07bd040639284c880733db401c40f1938207142a040cf8a0a142c18f4087981e0a1c0a786c0809b303c059884f026500e64d58714805b26640678c1b005a) (ReplayFast.packedGroup 6 0x24c00180b70b2201bc6088999183215344be8ae110ca247c3688bcd116a03f406688290bfe17b430d40fd97ca2fc430d83c4816f26640018ae1016e2fb452280fc816f01bc60b89991832306c05b8111000601bc6088c190a9a25f45708bf1133214fc0e2886511de0252088cc1b000601bc60c8c110a9a25f4570811100de303c60d8c1100062b845098a230e06095c4228acd02d5044650385ed0c3501be001806f148a2fb4570899901fb1c0c55940ad8296075a037cc1900de15bc60d84b7182e17b43e7849f07220fdc2f1406f80de306c60c84b7182e16b405683f7183617b44ba40ad9836305c2d683f7183617b400186d1123e21944cc86e515ca12dc3bc80ad0b4204444be88ad1052285c5ab8be5150a2a340ff406f9836305c1fb8c0f0616306460d85ed0006303c03780671832305c2238c0f093a1154400406f983201bc07e8c1680df306c60b83f7183630642f6806e81b71e7c144406f9836306460b8447000616b4037834b08720f9a037cc1b183212dc33f8c19183612dc0168003182e10442238c0f01b6083404e806f087211342e285cb04b221640a1878e841b303c06d8c1b1832305c223828f00c212dc4cc886500062b844be8c0f089a171422a880110b20c4c0a280950632186c5034099824a1e7c04c41eb8dae07aa01bc0370c7206d4253905c833741440cd41ef9ef2154431241eb8c6a0e840a5894f03af0da483d81d683d31b5c0efc51f074218d44a7814b20f60dd40ebc4a3026d075652e8a610db907261c0863683830e0483541b5902218da0cdc81120d506467ed862c831b3f6c7f9416d8c7a1862005c00b0c31055e31e8616829742e4284413fa172183209bd0b90ab5045e5f68c1a822b055c2014109836a0422087c563021d03c609280f0820f12dc1f5407b8bce01ea07ec107183503be1c98058817702ec07740fb8e2e28f206ac11702f502ee0ca8540815f075c7e140ad8dd602b204cc36f13dd025e7b282f8812b2f340f786b0812717b40cd40519822194c34b40438a9a15bc35381db17e228a2004ca3f0f0a11ca001c009183212bc0498003182e2ed400484bd14721fda001c0930006168c0048c19096e23f425e8bed0ee6294452780190fc21a2c14d88490afa12ac60740039822000c178809310e202541128bed1832002425e8a79178a170c4b484b90a2e00bc64f832f069e1c7c1eb83e709b611d42be86ed012d000e00180930879000e0048c0f183212e4608802f000600c4021830b1401000e021802f18221a3460c8c110e06002425e809514f2170c049887117da2f144b482251596327c4cc8003008641247dd90b90e42391c2188fcf00a2303c18580091832024c25e8bc5013210aa028c551063618f46de81951486185c7b286ad0c3e3de4312828b0c523ab42b8905d1ff2147c72e852d13823ad4460831d1fb63fc41d08811210a167a021cc0f1832002404a809317da12ec0178871178a12e425e896914f2170c1128c11058e014402180310e0e027c147405198320024842809501262fb41638a1b1ff214c42f385eb05aa303c1858dd3097600bc4388bc5097212f44b4904911fe0894608870320ba10ac20084d907ae026412684bf017a1b1c22e828f0b920a7430380510156055439b40998736188a04ac009096e3062049cc19001212dc60d4089813a0d3201dc099051d00c603080ae805b15142af853e80270b2c0ef40098e0600b40a58c19002602ec004899915d22fb418188710fb6305c37d8031079e1b940668709056a0634527803b003100c60098031005e1a346084031806200b40a58c19002602ec00485ed15d22fb41818871079e26642c086e5056a1c245278019078600ee34e87af0bb60f2c48b8915085a06446728b1d07922d2c15f8863039100c601880131832052c2f68871044a305c04a82d5182225642504031805a052c5f6899901aa305c0098c19017600b401d89990062024c57483c902961bec04440d59472109a044c00917da21c41e78821141a283c199877716220642018c031002600bc3468c1080770c0c60c80fd00d900c660c848f005b26640a58bed005a305c323814a805b00ec0168031002502062b6831080f715242dd848b05e500c63f58c0e805b052c5f6803100f6168c01640319832004c16a82c70076303c0a58bed005e3044197854d12b2299c10184bf00621d1c19f881480f72b2c19d403b829600ec5328c16807700ec03d814b17da03ec2d1802c80f730646088aaf00260c0c60882c7067a141a01dc0131832052c05d802f00da02245288a4f01aa1a2c01d8b63010100ee60c807b007614fa06acc0f00f63044009802f0b1102264cc814b17da1fba03dc14b00f602242d1802c8113052c5f68acb067501ee60c85e70bd60b1c009814b17da0c0c0178a1b022a157c06a8203181e02f425f8acb04ea022418481d507ae1a4c03d86570b92267c39a411585aa004c1638c19143600ec0a58bed005e14f408a8203006100b65288bed129a00b2040cbed10e212fc4cc80811042249c58886e10f1a085207dcacb067503565f68a66806326946088959181e02f41818acb04ea29fc18486c707ae251406a828f013200c41a880fb09d104565f68a66821f174c2bd40138296004c2d18080805b1c0c4388a51149e006434e802d01271fa417440818e06)) (q (ReplayFast.packedGroup 6 0x3540564259896a0c2c12c83b481972fb412640bb9d3239140ca8ea1182202ec1bf82b4814b12f48248c171f760a2c4c0803f20e241cc05285270a5208bc4698888814b305c1a989c3014a107c24080ca8577222c47d42958dee208c4458294856f0f5c1d542b5925e1f3474c82a9125e1bcc0a3429d8596084a14acc190ade127c67a89a50f4d086e60c856f0435076600489491315053e2d78185076d041e1d88e9901c204e441f81070131049674c8dd3024a3a847568eb51b7a0ec40708139181e23041b881d90c7d0536838907307a6270c292814d029d0a1674c8dd3024a3a8475a8c0f1b7a07144978347000a0adc2bc863e84b303b4096425785d60ff20e2c1251d4236f475a892f068e05fc0e2424f8bda1d620b5cc190ade12dc0b5424d983215bc3ac849f0722216a120cfd7034d02ce607807f01662a0a11fcc190bda25ba10fcc0f01da03a437c8acb18260bac0bb8c190a5615bc2a6857d0be20b4429e81db103616142b28c1712c224442df821f015613944c4835510160792091cc0f061603a409142398daa26643f6422581c2055a056cf6d0dae3e0c1d089ed138a02b210fcc110a9a00ac105415f82c2057c380856883ff303c182843b03fe0842105cc1105d605dc2df84e506a21d3410580a500fe0b2413780770529059e0b3887f0909086e2c2849e842b21fc5ce8b970ad1084e1aa80ab14c2108a108c4ab06c1075e38081d6841b0c3c2e840cba0e213c426b80ca841730440bb896683af1bf41e1418d9ba6303c7e7905d1f72305c8248dbd01aa08f40c8818d03ae077c1a4907120e6211c2bc88c8841312f4594414f829e30920ffc85b066902b631587dd0a3e02b20f5c4fb0a0613aa07fce991b7a14b423d80fe82a7054c2a740ada0a202b20ebcf6f1f061f2c7e181d683b3096c41541998742412431587dd06f600da0c6cdd3181e36f436b818d1fae3f0c0cc820b0691075e8248fcf04fe06447eb83a10a3e077c108803683a31be43268ced1035072e09680ed0afa07263b4816f10ed06062cc8ad30be217b4523833b0dfa1c0423640ff8e56060407f41c1895e16fc296852f1c8a211c2bc854d070902b60e081c901590716264863e837f3db48248fcf050e09fc2188fd70a3e0e843ee8036805716fc608854d02ee26fc175800d00a606fc015857d12721bb4272857304ee1ff201bd04920a2070439d84a3026e00dc47a419789560eea0c1c9c3007d041e2bc82b681ff3a64322882b069103ce7dd8c1703de03ca037c06f052d03e660d8bc7120503ce0bd80e3851600fa066c8530249028e1858208813b214c4c2403f9f9e10c401f409390a61f9a039c0731f85020e5da886b178a11f202acf791eca250c04b805480eb04dc47a4073906e025a037c35f070501567b6828704fe077a01fc62900dd005600a84b71831005600a85ed183100564cc8015008600fc608895b14722b0c419832318323044178821300ea153429f81d301a60f6415d8320802b266400a8043007e304460c85ed099613341168986802b00542f68c18802b00fc02a801501ca305c1fb8c1105e216b4342834b0105005601f804300e601542ca858b104a305c1fb8c1105e20d3c041834b048600542608ad7039603e43494083869e305c1fb8083182101ce2e08c1680ab010c02a803f18220bc408382da80ab00fc049807315d21c44051809300862ba42d0803f18220bc41098bcf013a16544358825062601543e940a3813a038c0728c1707ee304417885ad0a2e1a140cb834b01e502762e08c16810703cc166879480e7010c01f84351821015630d854d183100fe0218093183217b4066803f00e615bc02a8ac3096e127c3e781d113320e440ee8321104a0c4c041886b0e921a1c20a40839496306202ac043183217b411680550996133412182ed05b501560218c190bda08b44128073183217b40e882fd061a305c1fb802d0b5a01ec3aa81c503061e3c16580a3092a1384212809d12a200542f98ad701fe07640e580550105060e60b83f7183217b401685ad00f60a12039c999008630642f6822d104a0c4c01f8073019a024c0eb886b0e921a1c5748ac30305075e5258c188307168436f40738086306406685ed0126075c4cc8ae90b4208b44128313030621ac0f58072830730642f6822d030507ae5b1849e83af010c60c80cd0bda024c4d2822d104a0c4c0eb8bc510d61d2434382fb15d228941e48b570cd2010c60c85ed104a0c4c1e683cf019a21ac5e282fd061a305c1fb8093096e16b403d8755005a139c165878f050a0af412c83550db202ac45b86cb0f8a18220ebcc190bda08b40c141c5983212dc2734183838a132c26682430305071660b83f70c863062071c76f19ea037201fc043183217b40e2803f070e1a8c10f80e30aad071660c85ed1512010c60c81c5012617b411688250626033443586870e922ba44d28c8f096e186c51241c5949630620d3c94f20f6128c31587dd0a3e41440e49065034d060e02187c680bf07e402f83d682d717b4249411181be0ff206dc0db0329041e60c85ed047e09044a884cb119503f623d821b0a19033611c873e816f15444494093983218cc607404380060784021406f8a3e07aa021c0030086306408384b70305010e03780031822024c0218c188127000c4cc80b70aea01bc6088c191836) (q (ReplayFast.packedGroup 6 0x1d647fc86f901da00ac42d89991596195406289bf0f722724722840115c227740ca8fcf1ef204e431385f908620d9431284f706e60a2c18e8ead0c521b5c142851f0742025c3bf9085006d02ce60d84b104b102ae3ba835c80e3149c2908b43033a025a029cc110caa047a00ccc191596266400c8443087a306c2f785af12ee210c25b822d0b25006600c8a4b183100666078acb13323fe482e85511eca304c8248dbd07623a64112830b00e23de405982eb0032299451c8ed70836189407a822d044208a41158ead183242140c080990a9a04b438284f70df213bc3eb80ed10b62b74573894317c203447e7857d04923ee43a9802d0a7e0c74069856d0322074c2de865508ee076400381e880333eec2a880711ef23d946de83b11d320894609805304423ab404c861f0c4a0a2c5e28229045a08bc5658c0f061602cc60b80d1089e21444cc88990b7e0bac0bb8ff920ba306484282910dda216c14d80610786121409d8969003201fc27c80ab01c61c0c60b85bf00fe29c44808103103a22043e140f585d60c2c12b82e1111613ba055d0491dae04b427b85eb0bce0c740a6803e8133374c6078dbd07623a640708139107e041c04c817f1359014e0598c1710a23064175895d015616fc0bb82770c162b2c6078c1306160344006899900a605dc2df829101562b2c32a8a7104ae1be4076885b0e5e15f430e880b143d014e02984790d0200ac14b81f507fa08141a88703085617ac2f384e509c629fc439857d0226267c386813481a316fc175817711162fb4096889f183203b414886ec8167304c6078999183202cc53285991472063c2a880711ef23d946de83b11d3208940708e45032a04e430f86250166299476b84f7128609246098c11181e0c2c56589991ff24174824888b17c22f9c09690850df21f5c3dc8add03b20344116822102c60152068cbe117ce304c6088c19181e0c2c0598a65111604b437c899915961ee456e81d901d203b42be87d71f9e42142a880711ef23d946de83b11d3208940708e45032a04e430f86251dae13dc4a182490caa258c23b8dd31ff2417482482e105ee0bbc4d38a0b01ea304432a87f517c22f9c4cc8acb0f722b740ec8c131832222c01690850aa23de47b28dbd07623a6411280e11c8a065409c861f0c4a299476b84f71286092423b8dd3181e3fe482e904903aa29844ec89d313b6126c2d2853f0ada034402a8155017503d67dc831d0322147c31a812b11163de47b28dbd07623a640708e45032a04e427b89431ba6303c82e8c132092053c75681c51eda025c13f83a1129e03d451d80ff1cb904ae02a81df017604ac36b418f913213bc0af824f08d9058e756828482570e54095415594320b0409540d197262e2410340b3816608b41109085031d02ce8428c0f182e2b2c059844f095616fc6088c1900e2304c1858dd313323fe40689085159602cc2278fcf1332226460b85bf1f76304c6088c191c8a01c4607830b07ee12dc2f68173104e00043aa802d12ca172c75681250f72085418e8add02c600bc20989010d160b9440e89a711f20b9c177885f02aa0d1448982cb0d7e084c279887d0f25058e7fc84310dae0e846098c0f061625942a88f791eca36f41d88e99044a03840ca81390c3e189414585bf0caa2b2c4cc905d20923b5c44f828505ee0b9c1778097134e1cbc1658fc304263f5c43e816281a3063c05e81a71dae00bc3818a71085629fc47b8273061215fc1eb81fd084603444a241a7a09215447bc8f651b7a0ec474c822501c239140ca81390c3e18947dd828b1f9e305c21886290a3e417427b831d0dae00fc1d0907120e600dc5a28b430efe132405d8096831f41247fc855100e23de47b28dbd07623a6411280e11c8a065409c861f0c4a3eec1458acb0166113c7e78c17086218a428f8c111832374c82e8125063a1b5c01f83a120e241cc01b8527168a2d0c3bf86d30992025c17f8e5c82c70c5c0d340b38aa201c47bc8f651b7a0ec474c822501c239140ca81390c3e18947dd828b182e304c6088c19181e0c2c56589991ff24174824888b17da2f845f38cf5025a421476b86f909ee1ee420b831d15ba3f3c0c881d90862147c36b86350742077c4a7822d104e41ec7568471050a41dc04b818f20c901c66078999182601c41758163182601c44cc85bf001a032c44c8209045216fc17581771826303c033830b0166214460c821f0ade0e6c108829b01de134c45e81e2841301c4175895d18262144607830b1832087c1fe82e514e210ac1058bc5073627cc4fc820882c7305c5328a3902c6191c27781d7111e0ff20b1c88b001e0932071c0530d0222f2065c88b001e086a038cc13181e0c2c4cc8c11183215bc15a80e30616222c06582290ade2b2c4cc888b019633d44b284bb157614fc4ee807081c7226407186470b3228e4380846c81c7305c2df8c13181e0c2c6088c190ade0ad47228acb20ba3d94227849d024610ec15e9085182e304c7dd8dbd07623a6411280e1032a04e430f8c0f00ce0c2c7fc90490e221c0c41d884d02c61f8c76b85eb0bce05347568125050a038a15ecc1907362f1456589990f722ad44f989dd13f2124436e88e916520a6c1aa8a2711cd07fe0b281fe81c71c4c01c80e2856b2b2c4cc822d096e17b44b287b913ba23a40ee853e81ab1444289885e815b) (ReplayFast.packedGroup 6 0xc2c44e82031472254c2d98c1680a30c7404b8fc300a20e847e784310481021e4358bc50e521d22041ca4b183101be37c86f713d500b60168025047e3044350806f03ae020a037cc190bda0e22016cc171832209c60c80870bda2b2c60b8c130ade026425b85ad005a02646098c19133200944358acb03862e3c037402d981e019c36a889f047203b407482f70192210c33889110b962624016853f03ba152414e81e480df1bdc2b785ed159612dc0b5893b133214fc0638c11121201bc40e874105bd027e231875d0ec61b3204ccc131832021c2f68acb182e10444218999038608e46074087804a219460c8c130ade000c2c78a290186269415385ed0a761a7c1bb84cb051a1fe4607830b13fe06c4492406f92121aa411d89a70531016e355845080a7195448489a7020a1be40be4051886216aa018c2a5167e00c2012c02514963062027c85b0eb100c63b582a48057027c0864025887a001c0128a65182e303c6098c190062001c2a5802514ca305c1a985bf13322fb444c8acb0e0623dc014842b15ba303c6098c110caa240453884130d1620744d3801b08460d141cc83ad0d7e13cc0158c0f11ba08341eb8219033e2552015c4ab00a215f2012cc1900560094609804f000d014603087a8809f303c2b3854b095e28e44cc84b5061614fc29e888b03a217ac2f383bb072e206c090822b01d606ac171808702920352015cc17004a304c6078007096a3064257854b0ace065c29e40259826303c003804f005616646098c0f147230644cc8051210a304c6078c190032001c2a58ff91dae36f41d88e9901c239140ca813909ee185444582bb0eb23de40f780e901da00942be8fb907ca1f7c43b828b072e08a40c2864f132a3ab40e682851cba39bc0c6405189be1fb43da824f08d9013e60c8031182e28e407a822904560eec0c088e5024e1d62018c5bf153a00344df84bb0afa216c018402b800e304c607804f1832059460b801909560eec0ff80810442209c1a985bf0a9626647fc905d061636f4012805300561be43d180510a6215f400886c700c2048433387a904060ada028c2e7181e305c25580530bce42141a985bf0a963b5c1d88e9901c239140ca813909ee18546e990490ed213b429e82610abe107c29084810176016a015cc13181e001c60b8c19003212ac01280531dae36f41d88e9901c239140ca813909ee18546e980510176211c015809d1cb9016e27880f2809f305c6078c131832006425580070a963fe476b8dbd07623a640708e45032a04e427b86151d5a0a143108bc506a616fc82e830b0aa24214012804f00a617ac2f380510df2016c29a85310afa004403085e1014a199c1d3823d07ae3de41d5849d05ae11041ea405b981e305c25580530bce17ac84284311f9e152c7dd8ed707623a640708195027213dc30a862105160d4c2df905d1ba6412440384ed1ef203cc0bd907307a61b5c5a185270a420664518863f015e3f5a028cc1706a63064255804f0a962b2c4cc8ff90b7e0c2c3dc88f715ba2b9c02885350a6215f4008870d0f52199c15b4051a10a2b2c60b8c1120ba4124403876901e605e40ec8a93169a243c02889a7062d014e3ac80ed0afa0722027c54b0bda200c2fd40258616222c0e54019959626642278ae111161ee437c8758800f0064003802513ea123c60c4025887a001e60c8a4b004a001c5324025803212bc60b802518360fdc3214025982e00646098007181e013c2a680250b7e0b142158acb0e062fb420088f71262295c33a80a280573a646de8e45032a3a8460882a9005606240a3404f800e30444808655182e16fc00c8c130ace12bc60782c508562664565870317da104c538840115ba11dc0148731134e22641a288f712621a2c35f887b00a6133c47c81dd169a03142fa8217070a0b1c16a846f0346013c02d827911aa15da003c06f000e3062037ca4b183100ae74c8dbd1c8a06547508c110176040415440078056060400340218ace048c2c289dd05421ada003cc130032303c0158ad301323f3c51c89991ff212bc6de83b11d3208947b28ed708360c2c25a85510eb21be4074885b09de1ee48428aaf0d6a293412f802d06ca2f845f384011822391406980d703ba1524374823b0b4a3de41b9810f0caa11dc09288e9103e18944a18ead000e284c12482851eda025c05b827f01663b5c6078019182612d442d836506e63ab414285511b7a0ec474c82251eca106c31281251286092437c8ff9095e00ac569830b1ba616fc2fc893114c206fc46b884b1f8a01bc2e7864b0042046405640b39f723f0c7eb81990b5e08b42e68952815b03f43224099933210343eb888b0eb100ae60b8019034a30646078c170056222c4cc8831095617b48428099182600642b385bf181e0c2c25a81770a9a26fc0f5828f00c20c7a04ccc170862303c2558fcf18263fe47dd8dbd07623a641128f651dae106c6e98019094e154482480e11c8a02640ca8ead02720a8c2eb80bd0442073c27b8f79053e1c4c107828b0af202ec05640999b7a0ec474c82251eca3b5c20d8c13013213dc389828b181e2b2c4cc8ff90032159c25a84a70aa241246088e450caa0a140568f7900ce161424e82a114d600d2015cc17181e006460980b318323eec60b8dbd07623a641128f651dae106c00c8c13096a303c2a8904901c2)))) (q (q (ReplayFast.packedGroup 6 0x26012802d0012003c6098c1b148a105c5658c1b0df21b54445844e8053306c0af82708043306c14a8c12801f00b40048c1b181e1bdc5228416801300b460d8009210a30645f38be119ea222c010806f181e0c146e9800f133215447bc8fcf15963b5c7b28dbd0762304c72e87c101b63fe44b282f714861ee40ab8add0836189407a8c111c8a1a840ec852d182e3eec0788431051607ec31484f7063a1b5c014905d2092077a014cc110caa304c3d280c500f21ec40e385d88013003c7bc85511dae3d946de83b100e639140ca8a4302ae106c3128acb182200b460d8c19079e00840378c0f017a0c146e98999182639742968ff901e207ec27b89430492002400785511ef23b5c7b28dbd076201cc72281951486055c20d862500de374c6088e5d0a5a03c40fd84f7128609240168c1b183200846078c131ff2020456589090caa016c7e786f90e02075c0438035011e179c2188fbb0c520c7436b83a10746412402b8c13010202f41828c1b0bae062c435829f1246073c2b38bc515221294014892911a60fd4153803a80af41748428037007e1dfc838907307a601c2004ca7f00ae1a844108ab711ee3eec2e78ae7063a4214004809f182602f42eb829f039e159c4988928813f4174824803e80e73064010806f181e26640168c1300e6027c07480ed0afa25644df885a813f00840378c0f060a0f6a04cc0090e6a194404c408f983616644d14073983601cc0eb805680e7306c60b803514721ed2037c02d087a306a007c021001e01cc047806f1116027a037c02d0042003c039808f182601bc02b8c190876028a04fcc191826160c091821a811f02f424e8c110dee28844108c170ef6306421d83051826160c033885b027901ce0168c1b181e10f2007c09f183200b40108073001e023c02b843b014709ec609409f804201cc18286f907b500d601a8c1a81331cd432b831708a61acc0f98a1d0e65003e44586a7001e306425c83ae811f1bdc0108073060a00b4609808f00ae30642c1843b10b6095a047c88b1482032a039c02d1836303c21e40579596306c60b86b914722ed43d580570b2d00d660b86c312be268a014c8c31835008676b8f651d5a36f41d8857102da106c0168c1b10d63f3c6098e5d01b6290c35684f70e2600847bc8551128609240148c111c8a14b460c8bc5013e421460b8fbb08620c7436b8ff9087a06646e98fd701e201ca014c0210aa23b5c7b28ead1b7a0ec42b8816d0836304c72e80db14861ab427b87131ef2250c1248fcf005a306c3908c19209200a46078dd306163fe401a8c13005a00a46078c1b147203d201acc171f7610c418e86290dae147c1d09085006e1dfc04b8837138214bc06881c1108e15e482e81828053306c21e40219dae3d947568dbd076215c40b6841b1826397406d8a430d5a13dc389802d183621ac7e78acb00523044722852d009a30647fc80a318260c2c4928463011e15bc033849d0fa2043c01a8655005a306c51c8a210d42021c4458999004220b201acc170876216c1fe82d9023a017c041858514a6026401a40a3a0ba2f14824809f182e3eec218828b0c52147c84280a3005a306c21e40a39ba6014c07888371eda00e436b83a1006e253c3bf863906f2052c47a8137094641ec4638317108e2184195409f94722ed435085b7010d02664cc8a1311d1013660d8c0f087900a6609802d183621ac56580ab093a0c2c0338bc5015e305c0518e471212195425981ad036606e402d81f707fa227c37c80e901da222c41089a7005230642b7839b0afa0d840ed841d054e2adc149809f009a19d43f980050bca02644fd87fb0d1d028e0168c1b10d62f140578c1708623eec82480ab18261c8476b8f651d5a36f41d8857102da106c72e80db14861ab427b87131f9e14b44e088371eda26ac1b3828700721b5c1bd8c190ade02b426c905d1ff20e844a78639210a00dc0a5877f11ea0de409b80a309461be4074907b0196114c0528a7d1ba5029660b84311f9e1b5c1d090491d5a3b5c7b28dbd007e00dc22980a50efd02be60d8a39176a16e44468aa4815b304c033830b09aa061c24e843b091a216c04183fd0b0a0d840d787a8815700b460d8c0f087902961bc825b0655028e3908ed704ae101a043c6f70e9e2592041c3f906f901460558c0e805b01440168c1917da17bc1c44051810600b42f780251832014460884490d420302028cc19010600b40288b95004a1bec085821c8107009404188bf183200b40288b8917262e5c2f784b7010e10f449a8c0e810f304448486550f620ce460b85f904021efc04385d9181e077440c841c8107020c4cc40998dc6028a041cacb0132304460c8083182619540128909096e00b40288b950bde1b5418586f912ee2aec37187350e5e1a8403c84010782305c0ee86dd0b5a05cc1fb83550426237421b81f08147068414c4099810624d460c408380a2303c21e4051983200b42f78388805b00940418acb133210340168003182500b601680830146304460c84b720923de42a88ed71eca36f41d88e45032a290c0ab841b0c4a02642f68025079e41744cc8acb081a10f46e98c0f1ff2304c72e830b047202744b28a3901e209d44108c171f7607ec573908500120ac414584f7106e0142051c083087a303c49a8c188133020c60c8c130bda26642e6843d181e) (q (ReplayFast.packedGroup 6 0x306403d84630f923fe42b785b1093a037c185803d00ce21ac2188fcf133202740668a43037a13dc389805d0be217ac44180351f76278c28f80051ff241247e784311cba15c4756800b08361c4c60d8bc510d6220c7dd89e30a3e306423187c9093a1c2436288c7028e26a44978039005a0e84008905d05a6033c041880f06c2210c14d8484800b050416b817d0246148c4e180bf0286051400288b30d7a231443089a9125e00e401683a10022417416984ff019e16140298a6e80bb127460c8825093e022c1c983bd0b0a189c05c805d1175015e24e803d0f661df433b867501160d6c1b086270585014660c854d04a2095412586f1105e091a024c87504e100260018c0f15e21bdc028897d148a24dc36880071832152c5e1853902661a64004833704d206dc3e282991236253424c8283140d011e001806d060d01060018c1b178628dc2c783c2807f30640ad8006805712dc3ef401b897a14f2008c94f036a00fa007c4311f9e04c401683a1074626ec024400380ae306c60c800718262f14012854b000621ac00d830b00820d4c2df84ab00c600ac484805f083e121c5668011097a075c1b584e911ba003c00b817904c609440b7888b07fa0eec49688f710b614f45c187070cf22d8c1f88469008e25fc3f9883c8037015c60d843d181d0046609830b004a3064001805718362f1443580410956017c03185bf000e0d4c2a58a79114e005c44588d300361c1c298857d08d211944f38011052d006e60c800706a612ac00b85e70bd6009401589090b7e0c2c2a5836b11ba098c128816f04d609741fe83bb0036043438387110a7a1cdc240815108ce07e41968aac80bf094c02f40178616001c60c854b004a016c114801680c700945da8a3900c5010660c830b000e152c0128c1b182e1b0c5da8a3906aa0f1c2db819300b60e341c586ec8057305c2df80071832152c608845702e21c2c1758a9d097600ac0204017802e013a031c0071832152c2db8a5910320daa02fcc19000e099413582e3024e1da2015c6270055016e096881905c203a407682670afa1392024cfd70fba016c4458048807f00ec01f80748093282431c803700920da200bcc19000e005c54d405b941218e401b8375009304dc02490490e39015e60c85ed1826016c02b8c1918260e2402f80030049017e51c8ac7183212dc4cc80070a962a24515838d0716303c545816f004a200c3b4862e80af004c00180248027016c60b83f7183212dc33785cb0eaa001c2a585af00ae264c009853e80b7001c11982310bf5015e24382ef0bed004e60c855f000e004c55640559832000446c405382ba056408a404d983605840b34049a0fa23ca01fd07b027d00ee83d88f2806f42140a5403580be304a014c049000d00860dd838f0fbd003e60c85670a9612bc007853c803330642b384af07c9003e25a819680131a641cf8538800f002400382270032003c1628c1a80130064007800903c2305a004c019001e00245f8885c801300240128c13000e0064007822f179a0084036885d0e06266457084170792102404a88eb0d1e131c53d8866804304bc00c800f05890066012800f0006304a007c007045a306c007888b00322b2c22740199836003c00c81811831006660c80070442305c2188fcf1f7600242a88f791dae3d9401285711b7a0ec4756816d083618941458629001e123c6e98c0f1ff217ac2f3888b1826397406d8a43037a13dc18e86d707420e8c84280370efe025c41b801920920704297905d1bd2379c2bc8153007d006645289c11cde39c455081c70ab9003e0078c1b003228cc0128007045e03e447086cf0e020f0a00cc007044230646098025001e006460987212092306c5e280090aa23de476b8f651b7a0ec472e80db1486055c20d8625037a13dc4a18249004a003c5da8ad3000e08bc0108883210a2abc3508be717c2417472380990a5a270441b8ff900a900666088a210d42303c37c8758801f306c007843d181e0064609400f800e088460c8ff9004a412460b84311f9e3eec00485511ef23b5c7b285711b7a0ec4756816d0836189414586290a3e306c21e8dd3181e001c6098e5d01b6290c0de84f7063a00b41d09085006e1dfc04b88370452013c4df8c111c8a14b40784009801208b400340098012009460d8bb5001e304435080219836075c53c400f800e08b40048025000e08bc60d8bc5015d002660c8009045a001a004c0250012163c60d8a45001e222c014400f801200846098c0f000e118c04581230435002660b804d006a127421d8acb000e31e411a82370dde216c2c28009001d00d6026849d182e10ec2188fcf15963fe460d8fbb004a001c1178f651b7a0ec46098e5d0ade000c03380db1dae290c0de832508c60c2c27b87c9011612a4389885b051618a45e290490a3e00d460d8c17009a304c003846301162f1421d885b00ce0c2c254856f093a08bc01d8c1b087900ee09187e30b0a0d8406586750c021ea41ad88d102120f5201acc111c8a19542969085006a374c09186db109a1f8c02980f10b0a086c05f806b028e20dc44582df1eda00e44cc83c1014a23a4150905c806b1bdc39a87430e961e82004c6f7001100b67e784310dad003e19a83608013001c63c8335004a02f4031813d0eae1dec39a4007805a306c0048bed1826001c0018a4514cd) (ReplayFast.packedGroup 6 0xa3c2be8a948043006c001802d00661a2c0158c1700962664022804107ae0a5c3ff83e7055e0d5401086dd0e2e00c401a402180420cec0128c1a80630f0402386e0803700f40014019800600ac60b85bf0072012c00c8037181e01043818acb06160ffc00d8ad4805f26640284019808a00ec0208019009e00c40268805133200ba003c7030082001c0158ac30675001e60b80071831009e01389330005004601080108077008401d400d80420032026c0210099004e010801280a300844438c1a8073008401c404f804223c201bc021006d00d60108034809700844b940498042266a019c021006500c60108030808f00843b6402f804200ba00cc021003100b6010802c808b0084202402b804200aa021c0210b39010608b80218042306201fc22111161f02013cc190042009a01ecc0f0616006a007c07d04dd00360078c1a800f00340014005800e00060028000804f009c60d40118022306a01dcbc5183500860108a4a8073242c60d4037887a306a01ac7e1183500ce5278c1a80632c3c60d402f8662306a016ca51183500ae51c8c1a804f28e40108bed06da013458789e880433064010843d181d00964cc8ab70dba10844ec89d301f61242010cc130c66000a00dcc0f01be0502008ca39182e029c176800b115e001c115801b1472080c176800b182e029c2df826f115e08ac4858007002228e460b800b05da22bc11580a7000e30642b785850042127a008c07d002200940778c18804b0d8460c401b85a2086a008c2ed0016029c00385bf052e306400880090035008651c8c170b7e002c17688af06961bb403282c900420a6c1aa80a704de242c43480590ee2012c0b48c11040619cc4cc8c170b7e242c52282970f020ab422d8acd02521b744e3878f13c2275c2b082a10921008605382ed0016306400880090ade07b200dc56f06c201940f3400d814e001460882eb137e16fc003800d05e900665228c1a802f0bb40884015812202341374011811a002c04885bf04dd002e00280008013026c05a826e800f08a44b04003804a0006000800b182500060018001182e00240018001182e28bc5708007158e228c5028a888013306c5538040800300040058c128003000c000888b001200042f68c188013009c60d40018012304c00880091832304c00a800300320004553805505d6005c116860f126a1f041898c0f065213741ee401994963062008c01b05d61c640084017845a00240178205061600aa004c0090016304a009c1d71835002e38186f7181e1bf438086f9000630643ac824f1116306c5228270801300240018ae11832001c44585ed001628b460d84bd148a1da4409826d04d60d4c20f4009804230646098c111212000c570897d000e004c60d8bc3148a152c1a985bf00221c6418182210012098c0058ac7010a138c5f38be1140a016c0998c0f168600c2004c5bf000e0d4c60c854b0006004c60d8a450042304c00a8ae10e320c0c110826304ca1da402d84bd181e156426e8be717c200244d285d5083d00460038003003216fc1a98c190a96005460d8aa7148a2f0c570897d0b1e21ac1388011078e2f9c5f0889b005a3064003822b0452005c1dd8008805b00b4131876909c612ec25c8983009e303c00489370dce281448d827c805b227c1708c0f0da222a2009c0211832000c57084b708d6004c5638a05007d004e0098c12804330640018ae1000e008444585ed0b0e306c516886b148a12f458885970a361da42e1835304d6107a010c01b1832304c00a800315c225f400384b70a96266430d89fd01ee01b200dc0031832001c60d8bed10e2008200ac01b183217b40038387002900ae0018c0f15ca001c07b80468037306c0018a45182630642b78007070e000c15d854b0036156200ac02b183100160028c128017306c51c800b154e0122002c2ed002a306c4358005182e2ed40218a3915862f1453c888d161e2c444d780e7181e10ca00ec0df0e22046c6074011954e0f0a007ca3913bd001600a8005183610f46074005800a005460d8a45154e003c0218c1901be0c2c2f8812c801f163c138400580861814002400b983628e41114005802a306c60c8005178a21ac00585f1110624ca005c04301be0c2c0964005800a154400a904918362f147bc8e5d0ae23ab4005886b08623f3c06f830b1832010c76b8f650836189400782f10e421e5c3d9854d0be23fe4049888305123eec52181bd13c613dc28f831d005a0e840088c190086037c18587b305e212bc0284011a0ba00440bb824b105e03644e1400f800a15447bc8e5d0ae23ab400580431dae3d9420d8625002a412460d8bc510d610c47e78c191822391418d80330be23fe404e80cd1106290c0de8fbb09ee0c744f18943005a147c1d0801d20ba003c008872720e241cc4978b430a4e1b4c4d440338086037c185812c803b3fe48248fcf08623de472e85711d5a002c0218ed71eca106c31289e30a3e037c1858c19002a12bc25382ed036a0b8c01b88f5026e00ec0cd87dd1fae26ec393892f1352007455085bf0496094406c87d8800b010c60c830b01be118c49280570ade16c401e8015183621ac5e28005183215bc00a803309120e1c33282bb07660d4c2a584bd0afa220c0228969011100167b28e5d0ae23ab400580431dae106c722831b182200548248c1b178a))) (q (ReplayFast.packedGroup 4 0x1c44121834b01ba007439e40098012303c01b40098006001c004822f002e304a004c0090016222c01d80431596004c19d400b8006001c4d78c128013304c00180010056305c05382ed007616fc00582b9056605d40548011045e26640048069001e0a6c030870d0092303c1e487c50c260f02007c003000200ac0058175182e16fc17680a7015208ac0588c190dda15f454a400980060bb4000802b182e029c00581750b7e012c28b801f02d2005400480b1035202a460c807b001e000c0158c17000216fc17680a7001602a411781750096145c00f8169002a00241598c1900f6001c01d829b01ca01243e282dd116622dc2f582c9197e07b42af879c801f1bb41a584450e7a151424182ab0d7607b2005c003000e00ac60b85bf0096145c00580370006303c00d8017052e091406c400b800600ac60b85bf0096145c0058297006e006a005c003000200ac60b82ed115e08bc02586731332029c2df826f000a00ec1578723001e01fc0508077159a0d541a5802904861bb41e0829b098a01243db8834800f304c0018037000e009c60c802f0056305c05385bf00720084001802f001600ac60b85bf0072029c01b8c0f1832159c185801905da006c0118175125209ba010c021181e000c00581750b7e029c176830b000a12ac058888100c2) (q (ReplayFast.packedGroup 1 0xfc60940018012000c0038605181e000460b89990019000600180090002029c11082ed04f20a040048003000e0bb405380051332088430282e3181e) (ReplayFast.packedGroup 0 0x60024003800105da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900800a000008040002000000000000020048000000820040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900800a000008040002000000000000020048000000820040000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900800a000008040002000000000000020048000000820040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 53, 59, 87, 90, 101, 157, 174, 183, 205, 207, 219, 228, 231, 234] 0x4900800a000008040002000000000000020048000000820040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
