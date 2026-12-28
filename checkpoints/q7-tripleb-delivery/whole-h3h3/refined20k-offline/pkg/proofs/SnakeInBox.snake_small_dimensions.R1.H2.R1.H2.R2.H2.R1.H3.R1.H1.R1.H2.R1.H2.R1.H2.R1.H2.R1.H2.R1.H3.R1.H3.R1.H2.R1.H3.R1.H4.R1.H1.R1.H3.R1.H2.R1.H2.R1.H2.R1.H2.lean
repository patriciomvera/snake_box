import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb8569236)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec578ab)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc8589310)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5602c)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc157b2f4)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x122894)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1a233c668cb)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121812)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c658c7)) (.fork (leaf 0xde1ac3182b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c4e89b)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb4561234)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f879) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x123896)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235464859)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3a472865)) (.fork (leaf 0x115195) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xba56d236)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xca58d240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0xde1b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1161b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d432835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x72064)) (.fork (leaf 0x1622b45288d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c336)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109153) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd219431825) (leaf 0xce595242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ea3945a8a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x20220430841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4246)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ce19c31827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646a859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb956b236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba354668c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4d893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x120890)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x10f1b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x16625449883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x110197) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10315d) (leaf 0x11d80a)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6584f)) (.fork (leaf 0xd618c2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb5563234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043f841) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e22c456891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d459835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd2d9e33a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc05792f0)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43a839) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xcf597242)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b806)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda19426845)) (.fork (leaf 0x1622bc54831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd65a5348)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1f63cc5d8b3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba35462895)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120810)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x10d1b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5d03a)) (.fork (leaf 0x1da2f4568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11e80c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x131832))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd0d9a244)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346588d)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf1742d84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba36c668cb)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121892)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de344678cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f636c5d89b)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0x12a824))) (.fork (.fork (leaf 0x109147) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb4d62234)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043f861) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd45a1246)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d239462865)) (.fork (leaf 0x13e2644b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcad8e240)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d459895) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xf21d42a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x79072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd259d338)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x87)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee15c1b817)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xced96242)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758723e)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba15426845)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4346)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181fb)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb9d6c236)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc9d8c240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f636c6589b)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1141b3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6a054)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc2d7e23c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x13625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd1d9c244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x85)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1da394568a5)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1762744d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043c871) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56831) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd55a3246)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d459895) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1131a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11a804)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x123816)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc32855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x4f01e)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc0d7a2f2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x122814)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235462855)) (.fork (leaf 0xf21dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb7d68236)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c457891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x124818)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x265a13bc277154d0ab614181e083eb07d455142ab91620552099c1330cd62aa2154c3c103c10a9e1d9843c851b0a34144815285472aa41f783f300b6105c0ab4271852209c214fc16b0e2e197432b429b827206da14ccaa3040e07ea14bc36906ca055a132c68f04c90a1e42f8b4d10c50a165ad8a42850725f44bf8154850321bc434816084ff2a8c0b181f484fb0ed4249427b8be22a7213cc94912aa2ada13ac8ef04e909de09a88d104eb23cc0b042738bea2a72138c28f02a509be266808f035d099633b897f0cad09863758b3b0dc9097657b873a84b7277c4cc4259912222540aa425786260c440a94241836e2bbc0d9423f878225ec5544135954e233409a88d0847b0c3c186815284770b7c172815684733c7c79741bb837635f211bc1bb1af508d60dd8d78846706ec6bb4231837635d20c3c187193508be0c38c98844b061c64b421f830e325210ec1871925063e0c78c8c8437063c6454217831e322210ac18f190d084e0c78c8483330664638420f833231ba106c19918d9082e0cc8c6a840b066463441ff801631820fcc1c5181107ce0e28c0683e3071460241ef838a300a0f6c0c117cd06ae0d58bd683d706ac5ea41ad835a2f220e3c1ad178d065e5dc81c7032e2eaa0f4c1c7174d050e54c814283cb095c3e28aa883c7294c2c1873a83c329ac3ec89cc83bf02541cf80f083b70a2c22041d78dd62ca437441d58cea1ba20e9c6ef0cc61aea0e8c7bf13be1fd202ac05502a5073e6c78d910fb506ee6b880011ae5009e078802701ed00ae158802b057106a655086bb163e1ae20d3cbdf17c201fe2c2807f154d0666632816b18cd063e64086791905063664e8c9f03171a545504187991e05bc64840bb8b8202ec55140e198a2313c6118ae71849030e0708c3a8017002c6258c3b01c6002c0d281c51896030c5fc8c091836002c0e280c11896030c6268c311866308c6128c17180e073c5fb40e3981a2b9460740c398762fbc56c8bf08017074406181c5181606945fe81bb17da06ac5ee80e3031606340c78199030e002c7968f2b16d9002e0058b7a830f061c5c44199834e2e4a0c7c199174106360c78bb08317062c5e040e383522f3a061c1c5034a03040d581ad183e30846068c0f18122fe45fd8bef17d22f5c5e480e3032e06345d48bab174a2e640618b9681c72ee45d980e283a307140d280c1186a30dc6118c25039a306c6048bfb039f2f9c5ef8ad117c107366128c23181a2b8460741c7838e2e540b38b96838f06345cc41c597fe05b460041a5818206ec5f540c1838a071c0d28197031a2eec5de8bb517522eac5d28b9901822e5a0e3c1ad179507160d58bd8837706ec0d681a9179906ee0d58bda835b2f0c0018bc483572f440b48bd28353062c0d28bbe8317063c0c58bae831f06640c78b9e8333069c0cc8b90834f069c0d48f2b1e522daa0d4c00b16f1069e0c38b86834b062c0cb8bac8317063c0c58b9c831f06640c78b8e833306640d28f291e4e2da20d2c00b16ed06660c38b84832f062c0c68b9a8317063c0c58b8c831f063c0cb8f271e4a2d9a0cbc00b16e9063e0c38b82831b062c5c5818d031e3c8c7908b62831f002c5b8418d830e2dfa0c5c18b031a3c947918b64831b002c5b9418b9702061e54c8b7c80172a545b7400980122c74005418380122c6c005417d80122c64005417580122c5c005417180122c44005400780122be40054005800a2b1c003416f800a2b14003416d800a2b0c0034003800a2b04003400180022afc001416b80022af4001416980022aec001416780022ae4001416195362a5c559415795322a545584155952e2a6c5574153952a2a645564151951a002a0a7ca8b001505364b4800a82971fcc00341498fe2001a09bc7ed000d04d63f58006825b1f9c00341298fca001a093c7e3000d04963f0800682471e8c00141218f42000a08fc79d001504763cd800a82371a1c00341198d06001a08bc681000d045633e80068223194c001410d8ca2000a080c64d000503fe2d4800681fb169c00340ef8b46001a076c59f000d03ae2cd800681d3166400340e78ada000a072c569000503762b2800281b7156c00340d98ab2001a068c557000d033e2a98006819b154400340cb8a9a001a064c54b000d031e28e8002818b145c00140c38a2a000a060c513000502fe0038511000902d6003850f000902ae003850d000902a6003850b0009029600385090009028e00385070009028600185050001027e00185030001027600185010001026e00184ff0001026600184fb0001022e00484f50015021e00484f30015020e00484f10015020600484ef001501de273800880db11dc0044069875e0022033c3ad0011019613c800480c708fc00040618472002202fc237001101760aa800480b7054c002405982a2001202bc14d00090156094800080a7048c000405182420002027c0a50009012e0518004808f02840024045813e0012020c09b000900fe04c8004807b01a4000402f80be0012016c05d000900ae02d80048053015c002402780a60012012c0510009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1aa204c0010811100e55086f308050f960b383e4866705ac19944bb82d2024c035437f82d201aa1bbc13906fd0dce4ed89dd06ee0dca205c16905dd0aa61d982a883a7074c5504407880e102c0d741d1800a0742132c16b04c9104605b816901220c2420844b9953a17bc5968272853f25fc14f40a782da029a003c0070f3d12de35e8aa0864f0c9c55344b580021eb20bac175144912c64cc8aa8895f17b454e44ad8bd62a72255c5ef153912a60b685aa894f234c55344a3919e2a9a0a1c6790285090e0008242893b2344553449b8006157a0b8c17112d90fbe1f78aa8892f05ac0954325864a2a9a194c329154d0cae1958aa6865f0cbc55343b182e20ec224ac16f0d1912460b4806a81af035c54e448f82ce00c21f9c3f315510fb61f68aa887e30fc4554447b82ea11ea246c99d1551122e35c8aa089131acc550446b8d762a82106c6b5154107f64cf8aa883f707ec55141f183fa2a8a0d6c1690add002600484ec81c708340718c5918a2313c0f880e318b203846278c5118b618a461d8c3f185206b460680bb181d07c654e810681c711ac0f88c3b01c6122c2358489035a30ac60881ef0832069c0f581c7086207a45d18acb1749122e2358a9d184a30a424481ac81c7308c61480e30359122660680af181d120e111820086bb38d41ae8e36852b0a4c14a815288fb333c37b8cd085770aec5544479877e054a23bc00909d9075637781d488eb098408a86f302c111be481890b156d10c62188bb683e307c462142d985b23bda236c2d91de911ae0f88c44834f069c5f1441988322fca231c095045a06ba22dc19f15d6068a229c46d08b62ad2224cde305ce3792222ce3511ea38da219c00502ad0e066ab818f1aa90d9e6948d071a1d0d8e6f188711bc903564828ab681a72a7406a8add01a5089e1e581ff88c207ce21f8b03086d07b6554825309660fba0e6c8f111da2ada0e2caa904a6127c1f741a5812a066626b81ae831f1e341138aa2830f0e0447a8aa682672aa41dd844b07dd037e0b3851e818304cc55040bd86ce0d8c55a400b886611140c3818f035631fc0cc81f303da002c06081a5038a31846278c63181a073406f8c0f181a31446278bdf17c202f42eb8a9c81bf2f9c5fd81ff181a313c5f780de83ff30245fb8c07183a30c40618c4683db07b460b81ff01c230b20f9c1ff01c207cc6188c490016318a222c18d195110ce6558cba841f063465341ab841e10cc0f88c49035607cc619443398be07c46218c3b18ba31445748c4e83e306ac6178c2d039a06b60cb8c128357065c0f68c18832f07c42198445035606b42188196888b069c5f2443388322fd2218cbb30a922ed2216cd63000e3592215cd9d000a367a214cdab100a36b2211ce67074a3992210caa108422aa47638a0b1d911086763844d1d910b6616c8ef314a23bc216ccaa905b1107e78781831e2107e678b80091e3107ce0f68c1d03f210640d28bf883db07cc20f81a703d9107e20c8bf6834f2f7c0d38a9d00fa2f8220ec1bf033e01e403a8aa7126a2a72151caa907660a8a20ccbef012e2fc220bcc4f18a2190c31e8160882737746f88df31bc637946eb8b071b991046039806a881f0584206c16d02ad102613382930485100e29586bc87ef19d437343e790e60f9a1fac57d0e750fae4f889d687d33aac20f8eac87cf21e40b043e58b5e149428f43e38bfa09ea1f0caa913362d244ce43df91962a9a08ac6e1022a1b921eec30305f2055a1edc4d707ae0f661be808d02ad0f5e09d837e87ab38d471b8321121a2a9a0edc45f03b501961aa806506b50ed635b8aa0875f188c0b043ad888e113c55a43ab8be62a721d4c13f035d0e9e20b841902ad02ce05880b302a50e861e983d102a50e6e526838887232a9c4688b4911a50e3e11d82b2871323345534387893e0eec2494385932e2aa21bfc1bd03690df60d781b300ae0de60df815686ef18fc3208ab686e727844ee89db13be058431c863b156d0dc675589e31d590dbe484890f02c10db6599892886d310fc582843886cb133c249423f847e10e21b0c6450c8e2ada155c8b305550d7e77c84d91df50b56551876905a90b667788ef305b22954553434588be0d121aec90111fa058216acaa30d2216c43c482d486a712cc193434d93ca27ac55b434b99aa339a1a4cd1b038634721a3c6250c4e0bda1a2c26d05b90d0e1e3845f086d0d0646a8aa6857b1f6450a82bc867f16e44598928867b1f5c0aa433b83ee2a8a19cc42315690cde4e88b4d13a90cd634b83338cbe195a198c437162610ea196cedb02ea3b72186c93b06190c8e3fc8928864338d41b58e36863b3aac75689f113e6058218dc1610f7a235218ccb4314850c5e7038e1c862b39c40b88e7286033bf4180430d8b661fe45ad892882fb05f4783430182fa3c1217fc9dd13b62ada17dc5b30bdd0a7e3478677053d0bde5348a65156d0bd655086c10d9a1ada179caa10d6e046435a42f1939e2d844e942ef8b5a15ba176c66502c10bae388865685d31bc437a8ab685b73aac20d8eac85b33bc425a8ef285af2194594886282fb3c040be8f0285a722bc16942d596861d7a165c2cb15390b4e456815485a31b8459e86e2859717b459885ea859303f40b042c395421ad459e86b285831f4c42d42bf8296058215ec85d16a2216a15dc7c3149a)) (q (ReplayFast.packedGroup 6 0x16be50089ff02c116ae6288107189d04b609689d48b5318943138ab683cb2a9c0f285a78b060e222d2cb2d0681168e3ec89d88b432a8c0af822903e9167e5508a090cd20b0a226c44d155109a61348242871b0e344a28aa68b3b036c06884ac8b371bbc33a86e2825b04b44e6459992de290a2cbcaa10dde198c0e98b23096d15d655182210ae9165637781608b273a9428e856d038f3acc75a82db1d363a7a0cbce291c7903860cb80e1038d162e6e08dd683c71dd40f1437b9c6a0dec71b45899d1e3a7a2c3c20f03f11616250849286df38d41b78e3681df0d0407783888b03217c5a58860829f1f0c4d0411d823a053c55b457d9c5a39022bdcd7f04aa36022bac15f03e915ce22f84408adf088c0fa4187830e055a2b6c431084605f4279820f060207e22b5c68f0d2605522b4ccfb1a1d157e230855e8acf151415e45658aee06b218dcaa704ee09d42c0831a8ac72a744a185310ac32a742c18775095d157e0af84368abb057c23484368ab7135c0a084628ab32aa45508669141612322abca17087509560f28255154d1556497893d05fd154e3dd84c28aa306c457681b28817285c21d43e3953a15e41f1840a827306f409c852c8a9f2a741b9852f0a5612e22a6c7b30f8e12d2100c22104010ede1dc83b702a5152e1598afd056d151e0df808d0361150654e857f0c4209ea29dc48d026e0e1229bc97112e6055229ac7b7096914ce3da84c28a5325c4294452f93be27840b0407f80fe2a72296c1b515b606da294c7b90985149e21c8af3088111e61de84788a47091c121452184d6090a28fc24b04850f3e09e8496879b0f3c1e68152893f127c249437f812601bc1bf423f92de08fc2258aa889e325dc4bc815489df25dc3e984b489db24dc1c68aa689d7390472183211c52382c70a44e988960ecc0ed42339d02397411944e79c72392a272ce111c55138e7088e2489c337a46ff44df839e374a26ecdbd1ba510a66de8dd887030e0421444db9a4234d2216cd211a7506360c68d0a885733dc685442199ee3442038c07119cd107e66a8cec881f32c4663433599623302196c30309e238ea181c23109de389a118c23109da384a118c21509d6380210ac1eb085a37aa0f5c1cf085637520e7c1cf03d608541188d86839f073c6df41eb843a07ac2748d4c843b084c2738d368427084c2728d22842706342718d0c831b06342708cf8831b01c426e8ce880e300c410e8cd6806300c41098cc2806308140c68cb2801f003c006816700920a34018406b82d202c4038806a85f30c0c43b888105f2103a175c69b12e605ac33b866105d50bbe457857702d21c642c882ee843705ac4bc871b0669051e26d8146828b137c0a24197832e086a0e3c197187e071c2108c56840b065c102841f18810b6619682d889eb0cb427a4431886213d228ecea91d71146e7538eb88a333aa475b45179d4e3ada28ace871d31144e7438e968a23395411b450f9c62391a286ce331c89142e7188e448a13381c70f45079c12387a282cddf1be9140e6f08df48a0337846fb44ff844a37220ddcd41037513f66a181ba89f7345c69544f99a3234b2117ccf11a05002e0058ce0843730fc10241978436065c60a421b982230aa0fccf0903f1083e7848f0c81c7038c66541e981c63322005c0e3001633320d5c1e91969038e27c820f045e086c07181ab18f913e60f48cb889ef07a465b41f99e1607e20beceff02f90b6677782d889eb3bb416c446d9dd611b2279cee908d90cb6762832c88633b0c19644239d7e10c220ccebd083108de7318236846b398411a43159cbe0c542118e6a862b0c5473b44f19c4613be70784ed9bfa13ae6f3842d9ba210ae0e78dba844b3634112421f9b16087a10bcd89042d10a66c28214839f08c4214842b1b06073c6c9442b88563682214c4291b5d06ee6a981ba8417354410541ef9a9e07ba1c0cd4b03d508c62748231085a35241c08d58885b10b46b344e99a66139e68f84e59a12138e67a84e199ca1376669821d997e084e0c68cae840b31540e3418d8842063410e821318ee314c102418d831a3282210cc3d083f304461341a7974a069a11ccba3034d07e611c81f9083e3c520fcc1f91e3908e611c8421083e3c4a210c1f91e350cb61968ed908423b3a196c32d1dc510c62188ed708423b32218c32d1dc1106620c8ed508423b2a20cc32d1dbd08de11b84231cdd08de18a8e7a846b08d42118e6c846b0c5473c42338466108c7344233862a39d2112c2250466073c6cd4233885636a2112c4291b6d087e10f8225039e3662112c42b1b4d087e2148db4842f085c10f81cf1b2d087e2158da4842f10a46d94215842a085c0e78d94842f10ac6d14215885236c20ddc1bb042a0e046b04215885a35ba105c23704160e046af420b885a35b20f7c23503de0e046ae41ef885a35aa0f5c23303d60e046ad41eb885a35a20f4c1e9044a038c63d821683d3063465241c7838e087c10a820b18f1071e0c68ca2834f07bc20c81a703d6071c0f48430807314cc01c8a9c87830f044ba8aa889a73b4450b8ed28993396c72c84c91cb20e3472d44c9926e2a9a02aca7f154610ec220816500a9056e0b4808f00d504ae0b5815b027a04aa06ace351c6e0f5406a43eb8f9e0faa261c00110021f543d644c182d215d42b743f78dde0fda25fc16900de) (ReplayFast.packedGroup 6 0x3a6c1128ea309a6147474785111d160dc475946af954608840fa46ad96b624a2186c95906191aae54e89430a6212ba354ca531126290a353c469066119262228e20833712cc0cd453d8a7a1922268c4d1099a273a351c45108960f8234fcaa30b9e2b7c2ba469d9bc622046f2469b869234922edc691154117662ed85d90bc91a6617981a88d2f200c2a1885a8d2b27345ae89ce87f30fe474d46939d563ab44f986008d1b2814245468b92620c8a344c67705591a1e29e86f30dc9184e3098aa680af088c0d98057035d06860de81a080b7016c1f9468583160da208eca790239184e30982768ce72a9c47786728d073a6c2748e888c6f088c0d7421b8cf2086a2fdc0890c6d0c8e4a98322827706f409d85fa8c7f1c5c38c815487572a741d58b1f0a8118e631c863f063916ee6a382111a89038e2dd80e30d023312071c0e319b91a066678cd115ea32f2185cdfb1bf20c2c44f8aa68c033aac3008eac8cff2784553852f0afe09da2b9c0d902c1044650b843681cf039c0888154814f0f2c2f64047878e15ca022c579035900fe0ab837900f20114023803f014d19f666c847d154107de0fb8aa28adf15bc551467b9c7a38fc2228e2109c511ae55086ef0cca11aa339c7c10b250eae54e857f0c420eaa2e5caa9149a14bc2e886090cca172a28acd1b03b23472289caa306762b8c0f844f9942e0cc2255c4f91a0e344a076c4ab01da12ba264c4c90a2908de11b8514842f08dc28941ef83de085a0f4c1e919b916ee0718cde8a2b16ec28a42258b763a5210fc21f0af608946e5466f843e371a336c21f1b8908d672982348cd70c84553836f0e021bfc06a4211954208443be8a9c84d3005413445d18ba22aa22a9c9710aa51566225855889df22b42774533913214ca29fc28f079209aa1f2c53f07c9198643b83dd11021692300c4270c01092e1de830504961022294c8990a51103e27b840e8cb7088c0d946598cf2088c0db40f981f22b8c07946579552293429d446587920f2c0a9445788ae11943264599912629ac2cc465594d60a12329c2710ca3112c21c464f9ca208d2326c20904062ad2134c3cd04d1192e29880390561192637986e68bdf088c120419f87860f140a940bb816e02e40a940af815e02ec54e40fb8992144a07bcdb91b81010607b8acd01f500fe01f8041033d0c5671e804f8bde393418a4047808e013c0cf4045808a012c0cf463780420064111837c8b2b2a7413d8b1f07550bce379859482173144627810a85030bcc14042fd9bca0bf46f146359bc62c1c6f244e789ce08ca083c1070c7a2a72319c22301ed18c655085310efa0832317cd0f1a490ade54e8c25056d169e52985a68c5b169c5534379837a0de2315c4a5092518a6554866507090a8e45288a902a9094655484b304a20a8a1c3c307099e0e1a313c96f0a5e27520e0c2230382131404a81b28c4b150c30ec6930a4a037a30dca9d127614c4255461989da24ec15743e58d260f921d4c4d707510fa605b861886733aac75683e906710e3e225838e8c3302442484601884a055c4f886008c2f394475182350c2b16ec7494359812a0d62195cafb0655184e2bf81608c1f15e43dc815486b30d6c57f83588c0b1814554460d8fb609b4305c9d716762742304caa9149a25bc302407f8ece160c257407d80fa01fa302c4b1166e07f2301c00306ea055a1c7c28b071d180600181608bfb1f5c25a42bd92a60af22fdc1b515aa06c22fcc12f07dd17de3fe85348beb28540f045f3812a03ca2e6cdcd1bda37bc1b18db909b90ebe31083ae849b094c22582b0820b093415c41038206041455a426b860a09ac29145c394160a2c21d45ab9552112c0f642b7840a16aa157c2af16060ada193caa7064a2c2419345a582de05820f2caa714a607922c9caa70b4a128a2b6ca7f1545134e2b684d30b2515b655484d31d4a14742e6856c8a23134c2b644c989921442119c5c3099208ca20cc4d308310c56264831489ef08e427b43818af60e020e7c2390af6069c0e78dd8842f15ec10b42138472069c1098d3a843f15ec10f44ff8af613fa0f4c23903d106ae11c81aa81c708e40714231834e15ec11c82311c4907ae11c857b034e07aa26fc1a7047215ec26f418d8472069c0c64303834e15ec11c8302842b069c11c857b042a37fa10ec239034e08722f8c1a70472084c69a40718472069c03840318472069c01842058472069c10240e18472069c070422f801608ba218c4d308610b6626982d889eb134c27a442389a6108a28ac5c30a29144e2e18512846b132411a42378992395c11b45ef8b863a0a2ddc5c31d0916de2db85bb02a917b609f849682bb05640ae81528bd7058c0b281528bd30d2469345e39542100c29586f30bc5179e0b0852f0f9e274a07ac39f01ee03d4048804902a5166652685988bcb2a8425b85e3966e0ed217ccde305f237922d3c9350b4d17862a28a1510b5177e0c781b28bbb31443148c4e8baf14bc4b783368ba7025c26c81b28ba325bc297848c8b9f2a8c0af822103e117361b88eb28b971f040b045af9d5616bc75645c99546088c05681fa8b8b10e458a843a83470b841718ab480eb01d40df81a28b832aa452687b90709002e11c8cab0b82002a2e1ce7d078239fa11ccc73018231d20d3caa1034e00e411c45c18356038a2dac45f0885))) (q (q (ReplayFast.packedGroup 6 0x217212dc7d913ad00ee01d848e849b19d44f086b8842b0e3415841eb99c60c2c34d81eb09c2059c10a41e9949a01ec55341dd885a07ba0ecc2550649066e097819a80130e74004419d828214b20b3cdcd0c69052e68a8366825b09ec5908272824b07740ec815682272a9c4478935093903d66838d130bd102161e0868480eb0fcc57583f080d71854751405d9002200c0aa403780720ac201acaa913be07f2017c129024a28ec01786bf1542052412984b3089600d4060812f006e01744f883f3077a29fc5518223017607d420885ea80bb182c3e7404b9546088c05d81fa806f277c50489a0806b04940948a3b005e1afc5508149089612cc1298127025228543e783eb03a20fb2017c125005e0524550402f889636e4671802f19e608bc1a48a3b1bf6049c6f281291c6e049405a80a90d8a29fc51f8aa31d763b9401a802f024a04a451d8a7f154600dc0de804b054612cc0ce807300fa341c08940359b9a0adc34f8a150f9e130c1f58cbd025a182c683810d0a5e13ec0aa81bb02d2037427f83df0a0a094c25983ed07e604bc1de8aa1195609c401a847d03562a7461181e9198a059c02e8cef0cfa38341a5841f19fe0c5c67e81370856344c1b38d3f1a72136c10581ef070219b46e0842909ba104c6f684e11c0a380c70b8e190a1a39240a5404b8b260f7c54e807d040e116a01bca7f154600bc51d8129024a001402584b315d6164c1a08a9d09da081c03a8036809729fc551802f147604a4092800500d603d4025816901ba341c089404b851629fc5518005010a012c01f815700f209341c18a7f1546092c2628457066201540f3830909750936129828b05720b8417184d5098a1932042c28b000a012c01f8157049a01e450b84f9088205940f38479010a0c24248424d825a19e42a3406b8b260d0454e84ed040e01aa089cdb90d8a00bc1a48ce319e608bc27d81bb09fe0a2c51f8ee51d7629fc5518a3b1bf6049c6f281291c6e04941258055006a11a454e8c23197a081472484f701c63314677867d19fe33ac689847b1a4e34fc69c820b03de19b46e085030826381428381671c1a3864286814b1c2a380c6f684290702136c2158cab0225059e49a88d681eb28ec09284c2818b136c1c0406b883a00da025c253051600ac1c58a9d15422854312804a806f055c01b838e809704b40868154805f00bc31f8a3b024a130a01cc039154100d6225838b049a00d4035402f8e2a049c34f802f00960f940b38aa304960a2c225806a8097049439a825a805f049c34f81670e2a2a8c51d8129024a001454e84b10b7a0a2c025812502522a7438a84b10b7a059c551802f024a049c54e869f025212c4125873504b500be0178915018a2a742928aa0818b031403e873304b611e418483e8818b2a741d884ae805f28ec54e85bd076203140928127153a28ec38a8a7514f203d42ac869f05162a8c002893b12322a840a486b7005e0cda062c7370189012e55081490eea112c35b824b0d961104184804b142e04b401789211232031403e83e887cb04a4092873707bd052e0948e371df602d4054831d1d3638bc720864f046e145c2698511009e3acc71e8ea31c5218547108e8b0fa2052a035c6cb01260c2403540c59252031425743b18eea2a821cbc1a3017a0e5c1c183b081eb049c34f8125153a16f409484b102ce2a8c05a80a913d614bc4f28aa904960efc23c8309044602ec1f481fb00fa2a84108852504e60d842d480f480b3054c05982570975012e54e85250b7a24ec257807d07d100be33c85bd07ca18742a48095073e088c32c80f903be012c01780bb02ae058c1df8059092d18962de88030c491b2e23c85eb08711a7e50a87cf1006150c43041499552277c3024127824e052430544b1954e160c1ef425b84b62aa20e4cd1b0392347223dccf3069233ec317411399c612c41028335197a044c54e847a89630d2c23e8aa08297277c30541298252052c30542b78f9e0ada23dcb430d3d0a8e05a80a9018204c4258852f1551060e228843a822701743e740c382aa0a8c25a4061899e118a02ec69b040a0cd465e82b7009a02d4054860b0a5e2aa44f289f10292052c4f5822d024a001450a812d0cf2043436d8a790d960e944ac8c3b012a14b423184d5098a077c0188469089603cc628810b01860184089836102ae060c02e81a308f51b2e43388051006200422582ab02aa164c0b484690496015215bc60b02920adc50a8b55025a1b6c42e40c38d36030c0878c51006104ae097812a88f711ec55a46c986f206da15bc60b0292285409686db10c1081634d8205056d1a6e6068c0f015d04de67e8d0f0d35049609281370c1518de04a86368d8f19b46ed46c59a621d6469746c18e221c4c0aa43df954e0f7c5ac84a2840b081407085dd18751afe553893106811af622583bb088108060af82008d7701f403d84a28c1f2a9c2c9860f07211ae64e98b4f13a91ade12a82530b4d00be014802f056914761ba89090a390f766f183dd1bc91ad604a82c68d6707bc6928d388cc3378c3308de48d630c140a942c786aa2c241ab42c5858e0b1415a45a78b4e2a9a2d2caa70b0616920f7c5bb03dd0e062dd8380841716ec10544fd8b7613f20ddc5bb037507ae2dd81ea89bf16ec26f42158b7608522d2caa714a60e2228ec5a502ad097e12f824289a7) (ReplayFast.packedGroup 6 0xc44195412b877e04aa0c3c1871c6901e603c832886af135c1ab4727916615922c6c52f02c21f4430545718ae21632392c255048e2a9c52683888e47112c0154721889611021cdc255048e0e6c55343ed891a0fb44ea4347940a0d1a38fc66509291c7622586ca8e3719940d446e58dca2a7238ac7730a9d1c4e2f5843684bf0ef43294245848a097a388c2110ed207ea387c2110b9d061e71b837b030d189e33c8626856700e4159470d844607d2385caa10ed21a442f147098e2a293c521462988960eec29342bf900a10720fec629057e07f2132c65f04c90d5600b801104ae133c1aa444d941611321e7c451087105660ac812f079d1c1e0c584388b0f32f45508cab08fa161a216c775085917f63db85fc8d7b285c35e4695853e05522d3ca150d290d6e1d2895306b50b064a982c081e738fc0274029812a1542012c029004a03ca164c37d0591130e14181550556130a204caa71136169a195c3d108110ca6553832b06511c1633c81ae826f081427b8cc50bd204da34fc9430d3d116622c843a864b341c192438f871e3aaa381c95d0b1e23aa260c0e9098116362c681ac8a6b1f5429a44bf954e12fc2488a9d00fa24d41c8400d801a08f4380c07309211bfe23e8aa08dfb064428945c99546081c2e446fb8bd6120a0ccc14103311aae2bc86aa80b7016c1f7414995521f040a446f9875e165237bc3170a151bb60e184948dd715e42ca42ed955219944f083e084b725c412d4035955214bc246803505d9002626a800885772aa4504865f12f20aea374cebb0845036629584b901b21792372c54f06e618be2bf8594867b0cf447544c7898e0022279c62f09e51b8650584408417349410546dd840a1b72196cdf1056108c6118832c8dbf0d8c6dc46dd881e17a236bc7c3105d1b4e1dd86528b4b250c2d246d1899e095c24946cd926a1072362c69f0a5d159e4ae85668bc31f644ae85e083df341c0f742359c7a08d235fca0313b607f235cc66f1bb508e61d082388bef14dc2fb8154884315fc210436198a20d84627469f8afe23cc46b469d894a0c1c1b2441d8b66107212dc7b90bf907e6535825a82fb05f40fc469b8cea273a342c08f036513fe2bc838889fb1be437d8ab688e3038419a43e79be20ae20b8c3e702e1051e0a3847088f738bc72041718c8205c220fc0ab0146184a096cccf025a33421a5c6670929087e27e821e837706ec10f420f837613fa0bec17d041d0ac6158834a87f30ac470d42b985623862071c0e30571082e69f820a856f336c15b43e987d22a9a1efc47b15390c0e38a8302870325c41ef4251815e107a00ec021003a0942073c3f91d35031e06380e6831b06341c0438f871e3ab225bc07d0921056e039815a864b0c941c04213896e3aaa0eecd2503b904de683813683df084c0f7407f80fe2a7226dc001094f16e42de8154884323cc2534301860210820c6c18d0692136a33ec63f0d5118d674f8eb31d5e0c2e21184190615187646e88e10d29065e0cb823485c337bc170410f98a2043c627457b873e15ea2d4c04502a910962d48380881b3aac756831d084e10942064331882e0cc2239c9df0f9e275a0a3c473028e050a301c2251d4516a628884da8707378c6f2869d070512be4f385a886fb0df425742c78fb60b1a2e6c2e10c6a17322fcc16f02ad17c669e820a87f30fe41ff80748bd3336415b410585be0412134c28d04d115ee189857a84d3095c13481528ba337b417045bb845a077a2c3c335060115ee048835488c704f423144b7896e3ab22a3c30119f914b64c8898f07111446180842a88db38d471b837b0a210b8e23682e289a7133c269451d9b86375a288c90f0a3914262bf890f0721116e03e845a8a0f38a427ccded05c238521f4ca4d07d113ce69c81ee89c30c0467e8d0e80af025402b44df84ce090a269c19f0b09087610e8380896f10942138156847308e40a944b584ae1612241c0ad040e120a1afcaa9094217e2198c33108920d7a258c4dd06bd0c0e551822303e9069e0d383031c42111427340898112055a256c67905a1123e097849688f714ac31184b880eb01d4554445783aa058429c8474885b2a843778663096d086610c820303e10ed655086f30a560ed220fc5bf0add10764ac892886fb033c13d406580ca0df2209c935095d0fc613a857f07210fb633c80c1092d0c2e16c846d06150dd671a83751c6d0fae71a8e3706f6180c1b743e98f860e221f2caa9014a02ac33385d0806b2aa43e0803487bf1ee43ea84b4842b19cc309412d8dfa1c0c0b041259a36049468e403b825a085413d4033806600ea1d8c33106bd0e7606584ac871f27a44f78ab68227238c089438d8f7218b21c5c9f102c10e0e43b816086cf223c4a98928865b139c0d383211c150c2e0be82e30b0d08e612b8408846713cc17141a786161a6c67185bb046615ec0d38239065a392a1afc30b09c1073e671869b0b76073a109c69b19c6084a1a5c30b0a110c5e185831684630c2c34d8ce30b7608c2198c69b19c6137a0c6c69b19c60632181c30b19c61a6c2dd8302843b1a6c671821c864b1a6c67185f080e31a6c671807080631a6c01840e18d360382180cce3069508be671822e8017338c0058cf11a0905f61af817c85c70d7c18042e18616380a15ccce319dd0ade6718cea85630c2c70242a38b3a)) (q (ReplayFast.packedGroup 6 0x1f5433d8001052e13b40488491063e0d6c1b68a3315461ac42d3429794fe2a8c2f5856e80570cbc53f84851546015c2b78297085e00aa358c679098d10d621a83d3000229fc55180bb026d19ee04f80a100b912f633d86d686130c243584499897a126426e46c989da24a204cc4d5013113be3db84ee8113022436443e992860fa235ac32d0b3a0ac2356c2050d1632b2136c26d09ae0e7c35a43b79552054c1db812f03d91a0665e875285730f9c15c859d82ce375a013c095004d093e225824e83bf01240ef44b5899e12d227fca170881131604983090e01072e04684c5039606ca16fcaa7114613fa127c2df049e0ad224dca9d02c20bcc295859d0c86126a2f4c5b312761ab21c5c3b308be0a2c390420d9542282410642b795520ecc03a4187939e061c1c54205840a17a415b8681066917ce18083490d6515ee11685f2829f28240a74175941e28140ba44cb899609b42bd4765847a1d1a237c46f05e51d8e2e380f48ec33a2407d4747899a1d1a0fec77503f91d7e19a85108eb7254c45488ea8eb3070c24a40458b720112226c675089a12521ffc3cf07fe060a066c8050516254c06647559a0e0d24279cd0f041507266dc83e705720be46eb86ff039237042a384f281c303842f482b70d0211c23a9c521198a0adc3458cad08e11b765508cab08fa1b7230cc22f0c3106ee20785c7095603d40dd42b99be60ae21fccdf307f10ac66f982b08cdf37c41fc45018cde1402397c66f1bb919b633685008e1b19b46ee46a78e1a3402005c70d0015038e0718cfe8b8f038c680440f81c6002a102c205081d13de10284f681c3038420742a988a2285c220407980f22a9a146c0150551045e1e0811682bb0574551408781421a9a040c081010d030e02e80c2833f0a340cf41ef8b8e1cba038c07103dd036606c8a9c878b25fc1e24587812a17ba14ac01f0b0d0a261448294813308ac04c402989b200a2019c0b905220594019425b9122096a2fec7fd114a17f23a8c15f047d1abe66286ff0bd118662558618837717c40dd46198d5e06ea290c0e109ed0f3668383490c310aa61e6852081db2a744a180ec822f0ecc08b82a88027285429e400d8026003208bc11703f10f1633b85f4873b03241ce435f878a0d7a219c10b021e10cc20b441b88360fca33dc4e50cf516ee02685ba894b12942508aa70f722aa2003c76f000d1d3e40289288daf383455384e50dad0336066885a8e9b0f040f945cd8b9a174229ac7f9116214d23a5c0af0b7e07d23a4ca7f0b9d1d1e25284dd878e124a170c5d105c2059c26e434382ca0d0a384caa7112607921a9ca6b0e1101ce553807306a50e8e145815f07451d161e381d080ff2a742df807e8e872aa450482ec8e8320142f0415b816e056a083cc51189e042c08386608e7738d44828e3683a30c1c0e84405880a06ba0abc24f02ad1ce64ed81cc8a7314e424d461f8a8a187a1cdc24907362aa220ecb5b08391a2e65e847d0d151abe07a85f0889b070c0da415d82ba1aba0edc44d03b51a2634484c28b0f0064010803e80f30a5c03c81568857161c215473384ca055231bc4d90c6d1bae1b9860a8d2f2a8429285e48a071f6450a86968a03140428181671bb517b62f684948d4f25643ea805d10b50d561cf809504ce0d5219ac2050669187e4ae861e8bf3042c08785f9082d1a2e66285e88c572a7449a85b90dd5090e14782428827104c54e42fb953a0ebc17d4341954e223c1a044438516110a1b3c93506cd18666898d268bdb27d44fd8ab68bab1e1c3c88ab68b6b02bc447868a8b3f0e8434e454b8cc217422a1c93312560ba226fc23b05b9131e267863683a3132c315412993c219d417841278fa204a409381d0864724ec191420d841a2a82066c0cd10c911ce4b7847289132a84298848889470f2405d429b88d2170a0d0c1bd053504c609881a088ef1ccc30c4453830e19d42d383f2887f285c21f4443889616d21d1c44b08d2110a01dc73300750836298820c86bb04bc2f6411b80ba254c42d41198232046c39d42e7831610da159c46908750abe14586a6854f112c153419f833e054c12b82958492137a13ec4cb04f907f655085310b3d07a629c86f304c1061e4f9869a81170a5421b40878116021c22984c6818705543e980c281bf0d74001818681a318145504099874611da03dc8a712a6200c2ea89290baa1ce440187d912a613b403d896f1552112c2a18a1510b60a2c04282b280f72a8403d809b013215aa03dca7f154613b42ea873910061f644a988a70a86285406f885b10ce00e414580d105ce0acc2a582af08a209545508525153a081c0698aa900fa01ec0f486bb094607f2159c85b10ce037c17382b28bab16f454e85d50b911ce64538739153a29fc2e44739927616f419146d7864238f22b9c9430a62282436b44b98c720e3a076c4b901da15ca1e5c3cb086d0f8e45183e282f308b402681788e6700e4139472f953a24d42bc86f88e57008400c83da8b0f08142c3435784da0d5a251caa7014602ac13a8893094500de14580368e5315242a2822301e11c360718cab03550e4e55389370725036606c8aa0828f285c0a3403b80762a7209bc70d154501c603881368e1f1da4387442d885a2a8229ac9710a6917f64b885fc8d7f1afc554442188422a9a2d2c5a5154d107e05a841e8657) (ReplayFast.packedGroup 6 0x36e409b8db91d362aa42258aa704a612cc7458e0d1b9a3aec03c8e4901bd04de71084eb0a6a0c847148217046a01ac28d81b681bf1c9c7558ead084e0be406f84b10a1a11ec27280fb08b101e653587d9142a01b608b8452803b29fc5508aa9154e0e1c09b8aa31c92383461184f719e6038c3568d310c3203d42f8863b062e3a2c5548aa71b9a33ec54e806d026e2a8c554844b015e2a9c2598953114e007403c801d15463924554844b08fa2a9c1298e0d184613dc67980e30d5a34c430c80f50be218ec18b8dcd19f632f41d985ab195604bc19a85f3058e0e3c2778e150e820b5a03cc3c50bc229ac3ec880500ba05a42c881ad11d60dac19483050d9602e2036ce210642142c07d8ebb00da3a6c03c830d1b72341c1a48d0f0d660b1c6e0857d1bae193c30a81c71d56087475640799d363a2c7248e0d184613dc67980e30d5a186407a85f10c760c5c55383210a1603ec554844b08fa094c2598cfb197a30ec05b80b908f216ac02d8cab025e0cd405d8271061217cc1228079058e043c2be83250c9e01ac0a3421d862a27cc2138506828f146c0db406d954e0a44208401d953a04dc0578aa3114e0c8c6dc8ebb1c922aa4225862508fa2a9c1298e0d184613dc67980e30d5a34c430c80f50be218ec18b84b31d16373467d8cbd016e02e423c85ab07e6016c655812f066a09c40a986530be62854220800103ce0b1c6e080e71bae08740368aa908962a9c12980e715463aec7248e0d184613dc67980e31a62186407a85f10c760c5c2598e8b05b6007420a845d028e1c9a10ec3c514d61f640aa8d0708a615c41a48295043a037c3008700828f051c27c41c79d162aa4747859d038e108c119867b02f9051e17e801b0c9a00fa09bca7f05ea2a8c5538147051e04dc26285ea828f2a9c0a341b79c923a2c5548dcd09de385471483151d1e071c221817d04663aec211414795462aa42258223012a07d40fd816502c601dc262847880ef2aa412984b303da016c1f9844102f601b40d981b700ee051a0d8c1b10bbe12b217acaa3154e131414842d79d762aa416d83b31d1611042e280e702ca1d9439342919552112c1d9853f076e17ac14884388213025419c83990c66009c0848212857b2a8c50a8a9d154214c43ec82230e221fe449d862512a60af416b833f0d120ab440c82f4869b191c1a6472786421c32356c4f70d591c863278237044a180c28cc4311d6614640be4617861a30ea202c4010809116630b84588e03143470a87008d5f08cc0be44598a361ac42188eab1d5a05f42138721046501be223845880b301bc02c466f99560812320c6af0ec50f56744864083ff057c0ff40f78cde03dc1ea4363865a1ad407bc36301ed1c8606f866a8e1b1434380c47b0c291b5e65580e08d63146c2d346418c82108a354c23302f919ee16c851b0b0a0b6c74d466b862a108c74781c68c833acc2c0ce8f0b0118ee6e685050dbe19b231cc57d0c2b03ec327851700d6169e2188eb302fa14662118232844b089428c459d844a3a922c2c6150a31160630a8ea48a1f38bc72144fb9c5a143a27ace2d1c85103e20784fa8957103c255400b801612aa117c22f095510c6772843088873b9427a42339dca08ca0d6c07d03590a1e2c0828687d316e4393428d87d22a9a04fc3110519021e04f808681070ecc221408181060202022c89d00890d7e1af8aa88773062c3a6435d87720d72205c18b08150db61b682c68a970c5c28644b98a963852233cc3b099a028203fca9d126a01fa1c0c4b90c760e0204cc467013108762e8821d0b99141e17c85068aa7041c0c64247848e08e2275ce2109d60f5471645359c42143c2858e2d0642382c21743d58cde16741fc43a587aa1cec1d244fd98a2190c627404f809e3aac7568e3d13e6109c1f544f398a2313c087864308d90e9627e866a843b30ec10e42c79b9a1ae42484287850e21841d282c6843b041c10e44ef9b86375c2e643b18dbe0ec2266cd1d0386346a011c02300420f7225ec0a3014a0e0a252c0b5017e0e0a00dc01900360f72248c3e70dbe10ba066c7d901990d4e53586a885a725bc169835289030b8470a40c9819205821adcd0706b511fe2a38754886b17441fc436d8d720db2217cdc108310ae66dc86c705720cbc6e0435b8a8e0d6a180c5470601032e67d84f28193032c06444198e5e0ae20ffc3c703fd0f6604a84cf0aa10326064827285c70b8c75d841886ef13641bb83d8884b1fdc27743a795520e9c15b441b82ca2a8c53f438f9a0e0d2421243818c720c74320838e86db11241f3435b9a1e0cbe1a486b2863f12f4027429782ca2a8c53f41cb888a38847144133831e06ca091cdc10e19048611d81cb0345028619a8511018a3734258810703d5026e6e184288123057c551405184ae09f2015c02b14fe2a8a015ca330056026c01584cd0446014404a83c70e0a1f5450a897d13b209543dc84a50121026e3a28aa681232aa4225841a80a3026c04f80a1098500ae091802b02421f544be8a15012200ac12a84c7099e19e44e68585070e2a9c294800109020c4c09985eb0ca6014431b41238136027c05084c28243048c0908aa907021a74553409194fe2a8a015c3d3000200ac05d8a7f154500ae1dd8aa90142026c21a82ab090a121c2948aa70a6a154c23f802b0a522a9c050809b0556)))) (q (q (q (ReplayFast.packedGroup 6 0x12841dd836502621942027ca9d0c4a3a6c745804f088a0f143868155070218aa03bccbd184632ac19a8d31154211f4679838f0d5a33ec2f98dc31b9a375c2e683491a0e30ec01f8e0b09ee038c07a85f1058e1ae454e862500e63a6c00e89351552186431d8317154639242258ebb01da12841dd802b06ca0c4418985eb0ca605ac03b835e81db38547458c23153a013c222847b0e1a03dc7558ead09ca27cc4f880ec82630c4408ac3130bd503b620b813680ef055412a8a2f05bd01ce55483b3003a2a7449a889b184613dc67980e30d5a34c430c80f50be218ec01f8e0b062e2a8c6e68cfb197a2a84655847d066a17cc16380770a8a177475d8d07071e0d246e18dd70b9a385426b813b08960afc2e28707142a05940b180731c9206b425a84e50a1e03dc1fb83ea80ef00fc7058c2309ee33cc07186ad01ea34c42f88cfb154211f465e8cab066a17cc1638e8b0c3218ec18b8aa3003a373461d8ebb1a0e0e3c1a482231b86375c2e68e1509ae02541d48057022a03b409b84e50a1e392432780f7088a388427d84e3042e01da08acaa90942025426b83b306ca1b44188841b014d03de3278e8b0a1a0c5410b81c681db2aa4225810b021e055c1d3408d821e11b2027ce8b1552388427584fb1c52193c07d8615009e071a03bc0f3038d01ce2a2802300360be41ee8379022a02342ef403f954200fa02dc6770bcd00fe02d8ebb050200742948a9d0c4a11f46e68c2309ee33cc07186ad01ea34c42f88cfb1a0e343c1a486b30d72186431d836315460dc44b78a4d142a3a6c1908cbd0822088c7248cab066a0e3c2778dc301ee14341478dcd184613dc67980e30d5a03d469885f119f60074140805b1a0e343c1a486b30d72186431d8363064211f465e8aa319560cd41c784ef01ee14346e18e49012a104475d8a9d126a226c1b88a151d3612cc1c380ed015e02e423c8a7514f20a1c0b185eb03ce09c4184824502620a5401f83dd0006043c03b81ad1c4201ca143c96f0ca2144c32988050e9e084424786e50cf2275417884d9109e0a1a076c01d0502016c55183871b9a308c27b8cf301c61ab407a8d310be233ec6838d0f06921acc35c86190c760d8c190847d197a088c6558335071e13bc07b850d1b8639242088ebb153a189449a889b06e2285474d81f50e22062c0b281630bd6178c184847904e2148c3ed812905222a743fc8531041a15cc2f2865f10d217dc2dc80ec852336e403b8e2109d61c8418a8e291c2e119c25885b30a820e0a147ce8902920a3c05c859f0c2a1c9c2758e170b6a0f141268db902aa07bc233428f95463aec294862506e225bc50a8e9b03ea1c440c581650bc6167c30a84eb0fb20f145358599049a09d40aa80e50eb501ce2758e1700e50a1e41b828680ef24d444d896f149a07e44c586c480b72aa45518a9d003a0a045508387069211f4129844b09663a2c74d8c2309ee33cc07186ad1a62186407a85f10c76373467d8cbd082202541118e49126a32ac19a85f30d720d8c147816502c617ac23c827106120914683838f00b613bc07b8077052a07ec01f83dd015e000c08781ad14ea29e470b8ebb0e4e0e04317831c851f2aa455181f5017211e42d5812f0ca50a0629f8aa3082217ac26b8095014f2a8c11180a6846b04c401f421d949a24d44a988930ff214c450487c30b6a109419f85730d3e1c442b58280803b29fc00e41b98b1e188430f417b9d2216741b882250b4d04fe18a860306e21ac203cc30d1b710076724801d1542383461184f719e6038c35680f51a6217c467d8cbd19560cd423e85f3058e186431d8317154e3734190850d02f638842be838f09de385471483150c9e08dc75d813f1d360dc43908307070e3a2403c417b954e04fc7068c2309ee33cc07186ad01ea34c42f88cfb197a32ac19a8aa108fa17cc1638aa7064237341c784ef1c2a11ec04a8aa30692341c30c863b062e1434724801d1d762a7474d8a1512de0dc4535824d03c211cc33c8659082e131c0df81bd0e420f7418a81ad09c904fe04a8aa30446104429f83a90bd602ec0fa40a78a2607d405d80a7027e05ec0dc41b78c9e08dc1118ebb062a0dc404a8225080a101c218844102fa112c1ea8232835b37346118a9d096204dc30b8db8828f0d7432940df954211f46558cbd18462a7409b80a1082e36e433286ef1412122203ccebb00f23a3c3a3859d1d36037c1b88634826f37341d881ea81bf0dc42c240799d1e16741b885850a3101ce714803d862a1c8200ec01d168600f45548387154d00f67068c2309ee33cc07186ad01ea34c42f88cfb197a32ac19a8aa108fa17cc1638dcd0d72186431d831715463a2c5538a9d026e39241c78dc309de38540398e49015e2aa42258aa704a612cc7458e0d1b9a254c45383231d7636e403c8aa908962a9c12983b30b5604bc16b8805007a09c203cce9b00f2037a039ce2109d60c8427d8e29042e193c18a8ebb038d00f6364803d00e504de7068c2309ee33cc07186ad01ea34c42f88cfb197a32ac19a8aa108fa17cc1638dcd0d722a9c30c863b062e3a2c17a8e9b071e370c2778e15026e38346e68cf318461ab467d8cbd19560cd46988aa108fa17cc17a8aa7071e13bc70a8e9b09ee038c07a85f1058e186431d83171d160af4710832109f615f410b8e29046a01ac28d81b6826f) (ReplayFast.packedGroup 6 0x140418b8e21197a32ac0278335018a370c397841909f63aec5548449051600fc25083bb011a194201fcdc31c9200fc03c408d95520eec20d81630da1016e7058c2309ee33cc07186ad01ea34c42f88cfb1a0e343c1a486b3187632ac02780c51b8610647248ebb06922aa400e8cf308920a2c02d84a107760d5406a836480b738847058c2309ee038c35680f50be2186467d8d0f0d66140418b84fb1d362a9c7458aa9153a016c04640d5822a1942066ca7f1545016e27e810f08da016a01fce0b154e33cc01f85d108521bfc1c740a78412068a010ccf30962008c00d83dd024a008204fc0bb03bd013e65e804e813b08441ef4021821607aa00fc223003e00842fd8aef0111023627b80e30d5a03d42f8861919f6343c3598501085603146e1872f0d6a388465e841909f600fc2e886ff039d00fe74d8e211d1600fc554407787e20582039c5eb012a029a00eca7f0039016e2068638809f2a84655847d0ebd00fe2758e151c5201ca01ec4ef1c29007601f8e0b184613dc67980e30d5a03d469885f119f6341c68783490d660b1c00e803d088a373454e804f1542226c5268935083e19cc0968cbd19560cd41c784ef1c2a11ec31286190c760c5c2868aa3044608746dc805b007e382c6e68a9d003a013c6798c230d5a33ec6838d0f1a620d243598cbd19560cd41c784ef1c2a226c27284b108ce3794011801b07061b34418883307b604a202dc05b147e2a7452680770af2044c0224077953a189404e405b9c92193c11b8953088a3aec49a889b149a04fc74d81b7142a25bc2948805019a0cfc10a80770ce2055201eca9d003a013c5508aa3126a226c526803f007a027c046854500b615e431581350c0e03541d7405b953a007444d8aa3007e013c550803d013e02343668801126a02bc1d585dd0a8a088c31284f100ba15ac0ab805a81ab28542cd405b81aa28541fb805a81ab19dc009409f816e02e404a8223153a189453c8a75126a29342638a3f146628e433c809d0c560b7c12a80d5075202ec138809e81ab0dcc19b409d8a521cca046cdcd184613dc67980e30d5a03d469885f119f6341c68783490d661ae465e8cab066a2a8423e838f1b862a7400e804f09de13ac01f8e0b058e186431d83171c4213ec724864f046e385471486251d76023461d8a9d1c4224d444d8a4d1c163734611809d0af218ac307828d01fa36e423384e301e605ec273837b0cc213cc118408d89e230ec01e80951546088c6e68c2309ee33cc07186ad01ea34c42f88cfb1a0e343c1a486b30d7232f46558335154211f41c78dc3153a007402784ef09d600fc70582c70c3218ec18b8e2109f6392432782371c2a38a43128ebb14f229d452680d509ae161c1eb872b075206940e183dd017619e4000856b02aa023432f877301be0c540bd84e709c606b42588c511b720dcc0a740d59c4238547148dcd184613dc07186ad01ea17c467d8d0f0d661ae42758a9d1542189416386190c760c5c27d8e9b01da0dc429487210ee62c7c2b58155062a035432f83a50d19037e39d83a50bda0faa01ec04f01be2a740278aa3044607d40c58aa10e22178c0b1816503f6025400e89350b660eac01e84c71466133c12b86790366175c0bf84dc807b2a7402781f503162a8438885e3003a24d42d983ab0b5e17742a28e21007e382c6e68cf318461ab467d8d071a1e34c41a486b3197a32ac19a847d071e13bc70a8e2909ee038c07a85f10d72370c27582c70c3218ec18b84fb1d7639240ab8e9b142a0fdc01e40df92de2a740278aa3044607d40c58aa10e22178c0b181651b9a308c27b8cf301c61ab407a8d310be233ec6838d0f06921acc35c8cbd19560cd423e838f1b86007427784eb007e382c16386190c760c5c71084fb1c92193c11b8e151c52189475d89351136293461d8137013a05a42bc862b05be183c2f58271026a03f412a80df0b5e0584271846b01e614b41128e891d1e1674759842306160b64757817d1d3e08cc04f8e9a826f2a8c11181f502c605940c58aa1153a1c4404a86251d76007449a889b1c92013c526803f1a6202342638a3f04ae19e4199813702a9055e6e68c2309ee33cc07186ad01ea34c42f88cfb1a0e343c1a486b30d7232f46558335154211f41c78dc3003a013c27784eb007e382c16386190c760c5c71084fb1c92193c11b8e151c523aec26b83d70e560f740d684e301e605ec27383eb142a0fda046cc3b153a178c1118dcd184613dc67980e30d5a03d42f88cfb1a0e343c1a486b30d7232f46558335154211f41c78dc3003a13bc2758e0b058e186431d83171c4213ec32782371c2a38a431280ed09ae0f5c39583dd0a52055432f820d1b72119c27180f302f6139c04681a681db3a6c1b880ec82771a5c0aa413780021ee42f584b7071100f61b7803c8263058c1e540f782c60d72076ce15184613dc07186ad01ea17c467d8d0f0d660b1c6e686b90c3218ec18b8e2109d613ec714872101e60c542718e351c6e242406f40778fb229ac33f89d880e703ec327806b0a3618542188eab1d5a05f421389f304660fac335404f80e6285400e8c2309ee33cc07186ad1a62186407a85f10c7600fc70583171546373467d8cbd154232ac23e83350be61ae416380770a8a021c1c78dc31bae173470a8a9d1d76226c5548e490d9a29d453c8805009e)) (q (ReplayFast.packedGroup 6 0x17ac1288a3f1466051c1b486d3003a123c2c183390eea079433c859506fa13042eb835e806b2a7449a86250a6e15e409a838913060b52006c44f072e0eb2001c4cf0006118c1ec8a7f099e173c07c817f06220f442494003812a000c553869d07a20f4c53f8aa3001a04fa019c857109a24a2001ca7f184632f414886ad01ea13dc0ea8aa108fa2aa42678095067e32ac19a847f043e0d54145844912de29340a4889b153a24d41a48d0706e23a247108aa31a62088c02b835b036614040078e9b00060c4c18384871c9217ac70583cf006a144c1768c3b0302105c1f5818d19e61bdc158807101f60f9c27c85170afa09ca001c095099e088c0d981c30e0a0e7c54e835900ca000c0198345059e073c29782f30e3d0d160ad859e867f293454e801d0c4a15b42c187750cd20b8c111825d0365073e16781cf02c104be11082f302e6113201acaa912de052454e85b3126a0eac1458111079e0bb401a81ef07be04bc10881f1031e115c2b586a10b810ce654e862500550cce03582b882db2a74295816c805700ac34a42e3805618fa15ec3711d15002e00582918cde1a9a139c64f1c5201ac18a858905723abc15e82e302f908b62be84f51c6a38dc1bd8e29121e12e20b6c62304e501e67108321051e112414840238a5601e200dc22d0046006c25e83dd06ee02240b68626866302941ce849a83ab341c1a4840e81930754064847485470e74151432d954e2984126827686532a8c05b81f4864b254c28142278b7a089a18dca9d0ac614cc253428f9b9a0a3c14886df0b150c5e5548a9d126a1b941f0430f81361202144c3c306220a22185ca9d0b661be2146c28d0c920a72182cc23007a154c27c42c9953a24d42dc82c90c5500f66e6803c85fb24d454e42f9953a16b438c83e285eb0fdc59281d485e300c436b835b1a6229fa170ccbd03190b6621a86df050d0b5e190828c85ab2a84179871b02c1073e0e78aa685a701c427c42cf8a122a9a0e7c7c11212164a038c071064a370c0e742cd9d6a1ba2162ceb308850af675982d885733acc37442b19b861cba157cebb08610a7615884fa852b0c5c27d4291865a142a147c2b10a150a36158850c8297151c0a5428785c20fe2068c0d11551055e22f815685071c641f4422b843e18ea040c22b010100360b185eb01760032140c55b1979056e187815a812329fc0484227844e2a72134caa7153a24d444785bf06fa085212cc153073609a203bc077154d09165538a6111320e320b8c8ed129a24fc0b8400f89960d5400741d784b216dc2d441338266075a109c01d1546057c23081f30792084a061ca370e321c5c31f87b9018501ce29f80728477308c655820509ee1d8c2f882b8803f2a9c2c181d3076a09da00cc019003d020e2f58082846b104429f800e84632a74550877514a6224c4a1859706360ed454e88270b49089e292856080931bc437a846e801f0a2c22f839f0bd604c421d80bb02a60124007829d0689084e109801c80e7135c551841100e508760d9818103f508661cf804d0516137a109caa302be089c07c420d92de19520fece21064215f2068c7c3149a03420f3c2eb05a5077e535896f149a224c18c41dd954604c40fa84a3086d04261118108838f1dd4334825c833b08840ce41979c420c840cb41bf815e16cc2dd41b786e22aa20d6c17b0c9d069e05785b10ae9068e0fe8aa082f70c8423d415989b20cda0abca170499053e1e883d30bd604fe55180bb0add027e111869d08220f441e9809f0b3d04e610887690a2504de018838e81e70ebc4f680f2825f2a742d8876907bd04961de8650822b0864551410f844204e207ccaa301761682079c4af075d03b60978496800b29fc0028aa302be2aa42d080b7017211e40ac8652814f080c05340df94fe024415740d581c233ec68784cd0d65033605c81f4811b0eec1d140859a0e0d2402781dc80f3188c37985388087038c255403f98a2313c20b86450699009e1088234804b1a440c581f4800b0094111801d000a2aa41258a7f082217ac0fa80b9017611e409785aa804b29fc551400595520014274801c800b2aa401283bb09422a74550800505aa0074145808d0ca1009654e8005061a308c27b8cf301c61ab407a84ab19f61d5410f8d071a1e2a74550800506922a9c01f84451d36382c7458aa9003a36e4224866d062e392449a85b314fe29e453a8ebb075634c4359804f085e370406284290ba23854386831d0d260e041ef81bf0b2a084422d4005800a00741458aa9004a0eec250808d0ca1009653f8aa2804333cc6118a9d09620084252816f0a2a0cc2002c0791552112c00e828b007e2a8400283c1010a110450b8aa7153a24d444989530c4a025416682cf050603e42bc862b067e190c515884d07ee09da002c34919e6308c3568cfb1a0e343c00e8aa900f2013c0ee84f701c603d43aa8e0b18763aec53f8d31018a370c20c84ab043e140418b8cab04462a9c54e893508960a2c224803f11263a6c550847d197a17d404a86790cea196438281bf037a08ec0028e49039e13e41118aa7088a3a2c554870d04261a4c1cf83510086009c012842105ba16d412a82c4800b043c20b8005011101e653f8aa280b72a742dc86aa807f033400e8a7f153a016c7058c2309ee33cc07186ad01ea34c42f8861919f6341c68783490d66) (ReplayFast.packedGroup 6 0x70401d8469009a02640df893514f229d43a4870f014e1b9416e826701f204f431b860c807734c461184f700062aa45538cab040a171c1e685f104460d240dd8d0712de293455081491c16006c1b88e890892388454e8cbd08fa0b1419a835b19e614041c782b107ce0a540118c3b0076085c72489351136193c2c282af02fa08cc15c806b1d3602545548aa7149a0e7c4b7828b153a117c0d2840503b60d5c33c82e705da004c0e7403b9c42308c54e857d09ea0dd471485f905a5008e2a28a1504462aa44b78a4d1542052400d8a9d126a14a42d9841d00760eac41a83f70045010e0d18cf280772a7449a818b0ad607c40f7857904220bb435282ca8047008c0b040299552112c0028a9d08120954079401b805200740978a7f1d1200a400e80050006156c74d8349184613dc67980e3079a341c0228e4906e2010c1908e211a6217c4115803b184613dc0148cf30086038c1e68d310be208ac744801d000a000c0878a150ab6006c74d83491a0e01147248aa1153a18944b78371064237347108935149a14a436e85690d661ae414780fb0a2e0abc0be8233057201ac327857d086a162c6dc87c305761fe42988a090d7e1814417815513ba21ac02d811d0c5500ee70686f701f6145c157817d04660ae4035864f0afa0b1c35986dd0ad100a60228a9d01aa112c12984b30052062c14b816306122a843ba829f0c4a10442f5847904e20004135851f094e18fc0aa87db050615dc04a803b01d20302014c0d5008a0c8450a8dcd0006388461184f7153a2a8423e86251c92021c04a822314fe043c0cc8d310212006c74d83710cd2051c07e8c3b1c1a32ac36e81a30b8e03d40dd8db90be2141436386f707ce07f432782370a2e0abc0be82330572180c18a8e2909f2162c1788c51189e13f4219863d0a5e19d437784950052175a043c04501aa05645508223012a308c3568cbd052203d468380e7053e2a7431282ab0eea011406a84b304a628542a285b3010e18fc0aa8095050609ec308893509da0b4419381890cb1039e61d800b008a39242088003153a189423e80d508960c846e68e2106e229fc07e8d311c1a17c465581a304560cd46dc86f706b6162c163830503fa38a40cb8315046e08b43018e9b01ee0ecc20380e682b329fc08440c1953a2a843ba8a150446030454e8aa10eea28544b78a4f0bc6071c09486590bcd03060f683f3018206142018659036613640c34029838600a2084c22304a6112c07940e784e210f206ac00315520dc47448045064228546e68e21184613dc54e8aa10c4a392453f8d3101ce043c11080950ab603f474d801b1c1a1b740d185c701ea06ec6dc85f10a0a1b1c37b80d481cf000c5548aa1153a18940738095044603f47068c3b184632f427b86410d5a392423e81d51a0e0dc47448045064237347108d310be208ac37b80fb1956068c19a8db909c20d6c11d858b03fa0c1408440d587ce03520a3ca9d0c4a000c14f8a4f12de28542a2808702aa18fc1418577050a071c2e941098c9e38a418a8581045903f6527896f153a160c29482bc81cf2a74312829f149e25bc50a8545010e055431f82830aee0a1404b81c709b206c206ac0fb028d011606a8159153a2a9c022893514a6160c44d849d01aa1adc162844b1c16308c27b8aa108fa0a7c68381d5044632ac36e85c701ea392453f8d310be208ac079815f052e058c65e833509c20cbc08480b704e2392454e8aa10eea000c44d86b7126a3a2c2c1844b1c4202bc05b85630b2a0df423c8db901fa0c7422080e702b904262258a9d0006226c35b8223012a2a847458e2103f6087410181910412065426b84d502120fbc74d83c1063609ca0acc01d025f08a40af812f016e02e423c81f30ca605cc24740f383ea1bf40f880b70172065423c83ee808b03542258aa7153a05dc2a28aa7142a2a742c18a53126a226c2d98a79010e0afc09a849d14ea2a843ba829f0c4a0c2c2ca804902aa18fc331867501e6011417c825d0dc6025c0ce85510ea205620bbc01d02be24d444d82bf024a149c21d83bf02ee02ec097ca7f03e903566118aa901aa2a9c54e8aa1053a007449a889b0b660afc1d5812e81ab30ec1628cf3003a1b7461184f701c603d40218d070ab60d242b48e9b041608ac55380031552057c1148aa119562a7449a83711d12382c710874b0e1e392453f8d3114f229d406a86e502ba18243e18db8858b2a9c0018a4d12de2a742c18245012a088c5508625057b18fc0e3828509b206ca097c15f155229344b78149153a1c3c1ef85cb02c214bc59b818307fe19d40ac812e853b2a9c0018aa9149a25bc5508149153a160c3128935048a16cc31f830b0b2a29d4142834707c904ae2c0812a828f145c0fe82af0c9e051c0be4227953a24d4113422d844a06de15c82c50d5d04ae116812b1d360b6c0db425f802e097a13dca9d0aca15dc2ff827a8257089409542739b720572116c6030a360abc0be823302ff0ae416682bd0b1105766e686c70b160b1c14e80fb0a2e0abc0be8233057201ac116864e828f0ccc119412b855e0ae4354406580ca0eec25083650626112c14485eb06d1019653f8aa28007000c03283bb09420d940958a7f06260c4455180bb02b9019655080030776015c34e8aa680af226c54e893508960eec250838706ca29fc18983111546))) (q (q (ReplayFast.packedGroup 6 0x2a74026860b0dde1f5c09d400794ea001c51f8a3d145e00a4004828b005e014c0038009005228bc51e8a3f14ea00bc0038a7f0516056c022802c80a7002c04882b2809b1634001402f95420a7c0018a6b0cd22a743ba84510ab20b0c4ed89dd0a4a14ac29783f50e7e03fc075827905060cf2016c4390ade02e41d04029800e0a2c554808d0776112c021800b02ca014c267849e801328e4003ca7f000629ac54e8aa300ea000c551839f05162a74003815f08d2013406f8aa9003e25bc52787310e6a070400481bf013215ec53c8a750e92017c03781831542064c0ca82090c9a02f41c2831700d20762003cc23197a0a443568aa31c92000c698844909ee2a74111802d1546088c0018a6b153a16cc53c8a7500e62a843ba80291552007c4b7802f0e6e1cb40b680a902c20ebc185858f095224bc46e88ff05d2182c4ed80070aa900b661d802915523a2400f83710e5a341c07a81bb0be201cc74d802f154232ac0d1802d08fa02a46dc85010246105c0c6809b086a023c02d8e0c80eb2a9c00580df15422aa4113896f048a19f2014caa3082200a2017c00314d6007c4b78a4f005d002606f8aa3044211a40af8003153a16cc1458aa9003e25bc52787370e621cd40878a7914ea1d2408a818300122a84104812107ca12341c2853b06e6095423b830a80cf0db40b383e680a70714029823c80cb147422484f8800f17540034057888e1154220404994fe1722022c16502c6091c2f5404186220924121402d9a0e00b41974039894e0d9a01ac31306fd003604d830f05ae0032019c45f011500360d6800c805b1a0465e8aa1195611f423884e0801b03ec006402588f6072c287402381360a1a00fca4f0419002e01a8aa7153a24d4001888f14a6107c2c18135154200b4024838b1d360a2c111812d18461ab465e829119560cd40a5800b08fe087c683844b05e60a7c3ba81e5088a382c01280230462007c019816502c636e40618e8b008219b46988277063a0d6c0b7842d085e00e4325854b056a093c03382e50bf202240a18145008a13fc1de804b04120e541c94045997a308c0228c3b031a0c3c23d8217001a39243274049954e2a7449a8003111e294c20f8583026a2a84016844b05e61dd40f28a6b0fb2254c50a806b012a0a8c13b86750cc6045c03a818713e61bb42f74035806a012402b80651551015e54e828b15421dd40018aa7111e24d42c18a610ce60e44334841f0cfe09dc1798675092a1cf402b8a170d7a284c50781cd140e074c1dc82ec80af2a7455389350006223c530828b1542160c13b862d0eea015c1458a9d154e160c00184511306011c196405783a60332024c03500922a9a01ac003064a2a8454e8aa7126a254c44780350e9e16e4015403580062a8454e8aa7126a28543ec89530b061dd415180cd00062a8454e8aa7126a28543ec89530b061dd415180c9006a015c55440cd8446000c553888f153a24d40c5802504a22aa42b08a610d4a107c2e54035954228540018aa7111e2a7449a8a61042a278420f8675006a168a064c00314d5030e54e877514a6000c4498a6b0b060c643ab83c10eba0aa406440a98cea2784377834a811f0b5c04740a78db62732047c0fb09f206b40064087800601ec527898b041a1c5c261407f80060f1402e85e080e3088c04a81ae8083088c54e80a5014602a4198837d061602bc25380410002023c38e40238ca2008c038407986e20032038c003047e0c0c1a9406b8006016e03d8a5301860832024c223153a24d455087750b06029405180a90a560cc41be830b00fe02bc128827f0082062c0b2808f0806054c32e84da80870eec32840298516112c12585eb005100ee4c68987091500ce55385830cd214b40d4402d954e226c54e8935155229344b78583048a1dd414f8669044e127453c8a7502aa129c18b863f0c56281414281e3029a047c17b401b8bd607da006c06b0b0a06da001c00314fe2a8a001ca7f00360a2c001844b001a092c20885eb044600a606686ca801b000c00d80df154e006c54e839f012a088c5508935113600a454e8aa71542006c312889b126a088c50a800305162934294838b14f229d4012803b008625bc5508a15153a00b40064029805200140c581630b06294c14f8135093a29e453a804900b600cc057872880b72a743ba85830c4a28541fb86e7059219640aa8181000202ec0fd404585ea0c2a021c3f710aa04a201dcaa1154e02d42bf80ef0a5a0e444c98049035100b65538a4d154215e416f852d026a264c34c40258896062c3838025004704941df80ba801b055433b853d0bcd000e53f80030132043c00d804d08d2057c0e0822300760e7c14585cf022a029c16e826304ce03e409e8179011201bc21d802d0019000e00d803b00062aa4550847d1a62308c65e82910d5a03d42f884f7037609b474d8e4906420dc47448e21153a32ac19a835b0a02010c6988c2309ee1ab40dd8cbd052203d42f88aa108fa0cd41ad8501003600ec0018aa9153a18941368e9b044602541a48d071c920c844b783711d123884526802301fa052461d8cf3071e0ac403c80fb0a2e0abc0be8233057201ac327857d05b2026c0388db90e86105a021ce0d0dee03ec28b82af02fa08cc15c806b0c9e15f4248842f056236e4021838e80772aa45538aa100360e7c4b7828b153a) (ReplayFast.packedGroup 6 0x44553889b001e29ac00b8aa100362a74002802f05fa007c145896f149a00240088aa70036001400b828b11362a7400f82fd005e088c55080af0b7e0944388818b05e6178c2ec80770a5e004c3328055090a1a14014400980120eec22584ff0e0e0bcc12686130a5603643858053007608440b1860b00961f6c020400980222a9c00d8005149a003c4b7801705162a740178223154229ac01680110036005c111800f02c6062c002896f051600bc54e8aa114d62a9c53a8a79147e000413285eb017605a4388854f01b20022016c13914fe29d453c80010652153c09f802d0052114408883ec8057000c01584830df60594188835509a6011a00dca7f0b91005e111801714fe172200bc005003a29fc030815f065100460ad80170022027a00bc061070e2aa2008c00f002200144b7800314d62a742d98a7f002e0184145801b14fe005c34e802880372a9c01780010bd6010c01a804d0036144a01ac0691541006e04e8aa0802f02dc0078011000a25bc0018a6b114e2a745508017098a024c1898aa7003e12fc25d893511ba01f430589e10615005e0088a7f0aea00741458005000600a434e80010bd615ba008c01107a20f4c059802b14fe006a008c0ad006a29fc10380ad04020054188801109a62aa403080170d3a017c53c833b1542062c0f4807104c2151201ac02b14fe006a015c0b10069003e1e381d1154e003c53f8aa2801f003c1e38039100a00ac55484a10ca2058c0b28050808f0184554402b878e20142af801d154201840b4805d0446172410d826e801f2a8400783c700f2293422f8039100a226c3a28057014600ac4798207068604c40238059014600ac195825505420a9435d859301a5015e02b806a80b30164389406b80fe0f1c03c81db007207fc02e868f109a200c02e884b09e219dc32f806b0dcd015e01c88050686117c09882570932011c0b48239054a0a8422783c700ae020c49a8a9d040e02b40408074810705a401c880508be04c41a1823904aa01e45268047054a0a843a2889b04b20b7c03e8a9d040e034a03fc4a104fa0c4c188808280f300e455488050942117c1a1813100a100e601c8a7f0b9101d608180d680732a74001800504b62a8451f8265007101c6553889b051208e45548255149a18244ee852f0a8603ba00dcaa3040e006a037ce8915523a6c03c404588fa2a8200fcaa7149a19ca009c01f154e2a841c888ef04ea0b543708157130626041c44001954e223c5508015153a00bc49a8a4d12de19cc179800104be0ef4225838b0316110450a8157042a14ac01d81f880032a8454e8aa7111e01bc5268673005e25bc5358599126a0054038807500de2a9c0ef8aa30422011400080af03f6088a000ca9d15421dcc553802f00de1664535896f111e29343398a7514f201c4179893500021c3c03f8579154201ec0aa8677002501fe54e8aa7072216540e6837301b605d2022caa1154e00bc535896f153a223c5268673126a00542e5852f0c2611440ab8675008a0cda03ac5e30b9614bc309845102ae19d4022833680e32a7400b8011000200540c580c70ad600cc034862b0af201340678139082501be0088015154e2a7449a802f111e2a8400b800104ce08e40cf8a4d04aa1c94339857905e615ac2ec8a7514f2182438a831112de2a9c5268011002a0e8454e89350082090c12a86050e720d02036ccf3071e0ac2030c06d003a000c0af87d912de29ac0ff806f01720e840f98a17139a19e4030406f80da007453f85a080db29fc2e4406b8cae0bca00ec007003901a655482ed02ae170a02fc18f0f120a6202dc52f00ab0bcc0b086750eb1014e55081390bc500be051802a80470d246838cf30a42038c1e6802e801b008c006403388ca00ca022c44107920152017c0e101950016003800480572a9c001888f153a24d40038005003f02ac05a80768017112c50a80030fb201b2003ca9d003e001c2df802b00162a8a003c003003e2a9c54e8935005e000c00f8aa7111e254c54e8935000e2aa43a78629001615b2017c06b0e1229fc5548aa30896002c110815f01e5001e00f80071546002c0ff801f000e2a8c0058003154e2a742c1888f126a0e444798a150fb2173c108837d0a5e09d4064869a800f000c00f8aa7153a160c5308245000e285419287d90ece09a436082eb0cce19d44f0811904ba075c26880970bb61544099401f803e2a8414f8a9d0b7e2a8c2d985b9015e001c11180950e9607ec0b181810bde016a015ca9d0b7e02bc2d0401f805e00ac022801f04a6112c02982b707f60ff4038405394fe2a840178a9d0056011400f84b304a6112c14f8003114e001c3ec805304460254079818b02ca058c02d81690aee1c6423c85710181016e0018a15064a1f640aa811b055a00042a4870501760d3c0784053800e000c54e82ef00fd007e0018007142a0c9400f81e712de1c6404381f900e5011654e8aa1000e28540158003114e29ac23e8325184613dc65582050b8e12ac3ec8dcd15523a241b8801f0346079c02d896f0c7e1cb468387631b7234c470688010a9a0b0405485f10bc2105c11586c7187600c403981c906b63a6c0538e4905c20032015c387000e2a74550802f1552000c192802b05c6293c2bb8283038e025c267865a805f2a8c53f4029829e2a8a003c007154629fa004caa10006)) (q (ReplayFast.packedGroup 6 0x3a2423c843f01da19e40f0400d801629fc55180070b4202dc05c8a9d015e29d453c815f19e6005c6988c231956186401080f50be21404550804500123a6c7248c3b000a25bc0018a6b0026005438e81391d12007c008800d195629fc551815f153a168405780b70172005438e8e89003e0044550813914ea29e4004800512de000c5358935006a03443058db90fb60062006ce0d001a0024002896f000629ac54e8db90c361f64375400d8246006400687db0c1627744ed8361026d007e5538054802b000c00f8a7f1546057c00a8e89153a16840578cab0006229c008855d00c600646dc8322803f2a9c000401994fe34c40038cf3002e308c65580f50be2008409186190a022a8c0058229008a002474d80031c9230ec00980011c1a00341c7809500620684085802a8023001c679801714fe34c46118619004203d42f88501008a002474d8003114e39240058c3b00262a746e6800106461ae47068db9001a162c01c810700620e3a004c009003e0072004c0091b7229fc55182230716000c00285fd114e2a7400880051542282454e8aa302d61a3c15d826502022a9c31881fb0a7e02ea008c4a7064500260048a7f1a61002601380110b16002453f8aa300060004706800719e6005c117820f1c920f3400c8223012a17c4120866d085e06f401e83dd008e132200dc435009100460048027000e33cc00b822f041e39240058c3b000637340008cab00463834336842f071600f43b04009804e000c724800b1876001c6798a6b002e004c0028c23153a00246e6800114fe3834551804507163a2465580f50be210bc68383490446025450a802d048206f42198031071e0c3c012864f0b0a004415c8581063e0a040f5400980ae005c00d855b003a03d42f886c700120cbc2c5401b8006006c706800080370d24683801b197a156a00dce490c9e32ac00d4029800e33cc6118335071d009e02b84cd0d6500262248435004a13e47058e0d001208d4551402180ae0d24359401f88c229fc01785a115460a2c05c80b702be04c4019401b8026006c112801105721604744844b0766007c145845f0881007e53f802e803739240228c23066a015c359800b1876001c6798511018a007c18f80210141003e01386830085002e0058a7f1545002e0058a9d0619002e54e800b02be069c0078a9d001608840af8037000a25bc0018a6b08d2006c385805303ba1f6436786d51399003e0078a15000a25bc0018a9d0e16014c367802f03c1003e2ad800314d6001450a802d0fb225bc54e8029139a1b640dc40098012003a006c0090019009e004812a8037000c01b80591542088454e870f0aba00140af829b0036069c4b78a6b004e000c453822114d6001454e87d9142a02540dc8703080a1b6430e4027846a00a200dc00512de000c05280ab008211ac36a824d028210040da400b8016007411a8058801736e40038cf3184600ec683804f0016016c7068017079a015c1a4820b085e009418780c514fe34c2005c00900b6001c6798017045e0f3402b83490416087c3368e0d00163a24611803b085e00f410b806f1c92193a005caa1001600dc0018567009a2a742f48817102a24ec0028a6b12de0e2c093844b003600144b78003153a1994377824d081606a200dc2fb0422002c02c80030ace009c54e893b14fe0014535896f0716049c185807d0036012a026c9570005009e001800b0ace092c02c400b809a0e2c0048059009a12cc129800512de000c53587d9142a002c03d89d708e626244c58987131a0a14344802701ba13b41858aa0809b00dc002896f000629ac54e801d0fb2285402685f513ae1b3c3618987131a06a2026c01d02be11841534037809a000a013c28b000e12cc129844b0e4600dc08280270585016e001800080b3000c553800080af001c6798c2319560814683856880ab000c0004051899a1aca026c80505161782024c28d0079011e27c80250c9d010e301851b02fe0042012c02502f62a9a020c0bf0cca016a01ece0d154e0c842a5403b954232ac0d5868b08fa32f419a8301010900b633a89e112de168a000c0050fb200240ef8a6b0b32224c551803b02be007450a802d12a6000455086251539000601e816901ca17ac4758275000208d4094403d800a00f401680050012077c50a8599112629ac526896f0fb22a7408683c513b2278429782750afe01cc08988ea807b14a40aa402d801229ac002896f03be2a8c01d815f0fb22a8454e818b0bc61dec50a868702a200b43b982ff0c16063c29e8679034900ee55080050012077c5518a9d007a14ac09c82230e9607d42098579007500f64a9803d04ea001400488930b3229ac3ec88eb01ca0104002800903be2a8c05781f50445010601d80050012077c55181f5044500ee01d8aa1000a00242cc81df154629ac4b787d9153a01ec294893514ea29e40aa865f021a2b8c0f88211006a1a8c2ab89d8807b0014535896f0fb2278433a8a1513b100ee54e880506cd00e61f38009011d00d63728004800300141498000805f001c109402d814a028c0b84011802200241574021800e0082015c469043100a602680048037006c0cd4015802a097a00fc06500790046008817c803701240034017800e33cc61184f701c5004e1b88004802308cc004400f8006077c0024009801229fc55140098056) (q (ReplayFast.packedGroup 2 0x1124724800b187625bc5358a9d00021f6450a80291c1a182c0168d0701360c3c033803f0692006c01281eb0c9e0c7c11b800e8027002400188a7000a2a743ec807b06460f142dc85f6802329fc698805700a100366558a7f1546057c004800512de000c2d080af017202dc006828b160609c40008aa70022) (ReplayFast.packedGroup 1 0x229fc2e44001802636e453f8045001234c40028007000633cc00b8c23001a03d42f88011197a32ac19a806d14ea29e430c8501003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080480080080000040800000000000040008000480200000a4100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080480080080000040800000000000040008000480200000a4100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080480080080000040800000000000040008000480200000a4100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 50, 53, 55, 77, 87, 90, 107, 122, 175, 182, 207, 219, 231, 234, 243, 251] 0x8080480080080000040800000000000040008000480200000a4100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
