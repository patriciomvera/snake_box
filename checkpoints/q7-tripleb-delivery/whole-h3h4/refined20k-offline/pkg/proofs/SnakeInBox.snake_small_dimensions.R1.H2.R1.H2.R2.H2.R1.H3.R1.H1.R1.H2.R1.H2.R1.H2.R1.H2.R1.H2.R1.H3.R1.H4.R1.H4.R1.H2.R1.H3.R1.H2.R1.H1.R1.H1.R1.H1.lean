import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee15c1b817)) (.fork (leaf 0x10e1a1) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3345686d)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1021842e859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43d875) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b472865)) (.fork (leaf 0x13623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc658523e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394568a5)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4781f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc2d7e23c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x105145) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e879) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb9d6c236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1a22c448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc9d8c240)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122814)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xca18c22825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x7506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23344684d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb7d68236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722d41c835)) (.fork (leaf 0x15229c52889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (leaf 0x3703005c8b61682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11a804)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123816)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4581300)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x108159) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x87)) (.fork (leaf 0x14227c4d897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbcd722e2)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462895)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12589a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c434831) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1288a0)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3446784f)) (.fork (leaf 0xea19431845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x6704e)) (.fork (leaf 0x17e2844f81f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbfd782ee)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1da1b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6d66234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de2bc3782f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x19623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc758723e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 55, 87, 119] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f2fc)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdfdb824c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12e25449883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd9dac248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394668c5)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x104151) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19431825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11e80c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2c4568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12681c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb8d6a236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x104169) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120810)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374668cb)) (.fork (leaf 0x10aa13) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a432829) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd45a1246)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x15623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f80e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba24c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1a432863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5602c)) (.fork (leaf 0x1be2844f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x20220438841) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467851)) (.fork (leaf 0x1ce1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1a432863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x6604c)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1df)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b1360)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c578a7)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12789e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66891)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xca58d240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c437831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba354668c5)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a433865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x79072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b43284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb8569236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc8589310)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4561234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21a432849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x123896)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be344678c7)) (.fork (leaf 0xda1a432863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438861) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467891)) (.fork (leaf 0x1ce1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c428831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c234466851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x6a054)) (.fork (leaf 0x1be2844f81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc05792f0)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdcdb2362)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374688cd)) (.fork (leaf 0x10218428821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11b806)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a473869)) (.fork (leaf 0x14224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ca31452865)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758730c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb355f2bc)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140850))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc3d802fe)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b45282d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12581a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434851) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x128820)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4b81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f841) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235469895)) (.fork (leaf 0xf61b43582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c64869)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120890)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0x10a16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc024e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021842f85d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239452865)) (.fork (leaf 0x19623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f88e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219431845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x5702e)) (.fork (leaf 0x14227c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11d80a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb035e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13fc11a439b8f6e28c21ccce8b03b23a321cbce5b1cba26bc4d881c2823b047451d4117947629ec08b43959b7637421c6ce2503ae389a1c3ceab070d0e2e52085ff0ef90e2652284e306ad07760ee8eb4870f07747594383883229121bfc5ef0b7d0d6e39e868886a328fc27181de869f396c2488e5c83bb3abc0ee8eb0869b262c0c3899286971d4c3a881b8868f1d3c3a681b8829b05340dc41e583ca28fa13ccccd04f2333a180c301148d0d163d5877a866b22a40dc433186b62912197c74b14950cae0ee8518862f1f3c417430b86160c140d442fd862e0bf2194ca0913d9077e0ef8a3e862b25544ab81b8861f286c5254303924224b452b42ff91b60bfa180c18911820bfe46f81c285fb0c3c0d442fb8d42255c34442f9947e1c3c571870885ef048409181bc85eb09a454c82648313291c45e818911810bce1b0836703790bc67678ede845708ac69742ef845634b2176c22b1a550bae1158d2885d308ac69341f783ee311216ac1f718850b460fb8c40858307dc61f42bd83ee30f20fcc1f9186d0aee0fc8c34857307e461942b783f230c215ac1f9185d07ee0fd8c18856707ec60b42b183f63052157c1fb18250aa60fd8c10854b002c60442a1844e2eca14dc22717610a4e1138bae8523089c5d6428982622e42110c22117010a161108b7e8447088c5b9423f84462dc20fecb63047e07f45aa4281847e2d4204bca33012d09fe51d80ab082e044a13dc391035109de52284db04d70b9c1a9425b822e28ea12bcd411a86094e1748a448457348c0008d24844b076c51f40279476044c0138118843b290c19c8033068108665c48b8b03ff173c52341fb981a072460741f9985630b40b9c6a702e628fa0fbcc39039e30ea0fac601148104265fc8bf715122f32082cbe1020a2f8a005c00b17e62f845f1813b001608041138bf302122e8c5d98bc50016089c0988bf302122fd45ec8bdb179a2f045d88253174104ee5db8a87177104265f18be1173229fc5cd400b84ae04241138bb504022e9c1128b9704422e1c09d81f703f207ec0ff81f500163b7476d8b168017002c59241f583ea2cca0ffc219167907ee0ff8b4a83f307ec5ad41f783ee2daa09dc21d16f104261138201026208841118bc917962edc5dc8bb317462e945cc8b9b17262e045b9810903fa07e45a98b55169e2d0c09d8b4082132d8c5ae8b5f021208aa12bc227040204c45ee8bdf179a09145e28bb3174a094e5c88b8914f22e2a122cbcd176e2a145dc423f847e2cfc0e28b40847f07e45a1422b8c9228ea113cba903962eaa100c131044a2e52098c227045608040fe81f916ca2d9c5af8b5316aa2d3c5a18131168108ae1118b74844f08845c14225844a088c10e8b76844b08845c2422396da000c5b7422196f6071c5be421d83ee08045b441f783f607dc5ac41fb83fe07ec5a441ff843207fc59d42198432087476d8ed9162908760058b22843307d4598420183ee07f45ab41f783f607dc5a341fb83fe07ec59c41ff83fe080476c8ed7162508060058b2083ff07d459741fd83ee07e45a241f783f607dc59b41fb83f607f476b8ed5162107f60058b1e83f707d459641f983ee2cd40fc81fb1da63b4458641fb80162c6a0fcc1f5165107de0fb81f91daa3b4c58741f980162c720fbcb2b03eb28dc593400b94662c62004c0091592002a0f9c009158e002a0eec009158a002a0ecc0091586002a0ebc009157e002a003c009155a002a002c00514ce001a0e7c00514ca001a0e5c00514c6001a001c00514c2001a000c00114be000a0e4c00114ba000a0e3c00114b6000a0e2c00114b2000a0e1ca39146a294a0deca37146629420dcca351472293a0d4ca33146e29320d3c9d7001506964a2800a8347201c00341a1900a001a0c6c801000d06263ff8006830f1fec00341858ff2001a0c1c7f7000d06063fa800682ff1f14001417d8f86000a0bdc7bd000505e63dd800a82ef17b400341758bd6001a0a9c5e7000d05362dd8002829716c400341498b5a001a0a3c5a7000d05162d08006828715a400141418ace000a09ec565000504ee2ad8002826315640014129800e155c002410b800e155400240f9800e154c00240ed800e154400240e9800e153c00240e7800e153400240e58006152c00040e38006152400040df8006151c00040dd8006151400040db8006150c00040d98006150400040d5801214f400540c1801214e400540bf8846002205ec301000902ee17f800481730bf400240b785f6001205ac2f9000902ce17b800481630bd400240af85e6001204ec2f10009022e177800481130ae40004087856a0002042c2af0011020e0c480048103061c002407f830a001203ec183000901ee0bf800480f305f4002407782f6001203ac0c1000901ce05f800480e302f4002406f81760012036c0b90009019e05b800480af02d4002405581660012028c0b10009013e057800480970224000403d810a001201cc083000900de0408004806701fc002402f80fa0012016c07b000900ae03c8004805301dc002402780ea0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8fe0cc8c4c84330a4425d8219050a08fc14084de8acf3a0414d8e828803237446c840105fd08062818200875b07e41d64441838e0294220414f8392066c0b6814e86b337a46f5847306b112660e385c30b7d125652388e309290a9652087ab054903160008498811b071c06280a5011915961528a408ac728f4022846a8ac3071c054808c88a7071c220441588a6292a205c99913361054205439b80120e6a1bfc1c706fd0bee0e482fa8abf2fe43348bf6836318bc56b8634817702cc05d846c835f28f40d78a8d0361045e08b811a8abb1dec52040c38396030a2adc70f147d15663868a3e8aaf00043e44555800a20222a9c77d148115463bc8a408a9f230c523454d917e291a15fc001057d152e4608a468a93075c4a44547906e290a2a2c8351485150e0e4814e8853075c2144541838e023219cc339148513f60e280308317073c0c541d983b213f20dac1b5147914fe0d78a3c835706ac51e453d836228f20d9c1b3147912de25b8a4886ab0d5452243418682290a19fc33f14850cee19d8a4283e707cc517435d86ba291229dc353148914e64f78a4a8a6f27cc5254535801228c2299c9eb149514c63bf8a408a5f27d4525452d93e2292a295c9ed1495045608a8a3a8227044c51d45298cb228ea287c1c70b7d0ac632e8a3a8527194c51d42238ef6290209dc777148101260248a3c81970ac40658c0102122fdc5fc8c030cd22f8c5f38bd104462edc0fa8bb88197143c1498be317c204ec1498be10a1e032c1118bd317760a4425d8219050a08fc26f8281169a29b45a7413b979a2f4409d822281972edc0658bb88a4f29043bc8ae90ef906b60d68a3c8a4b0c6c19181a88a47292c50e874b08c9148606980d10351146651f819b02da089204bc1ff012d145e21981a88233046451d451591ca23b452b4357948a0d4c1ab82db007206f2289ca49157612da26fc4df16c10a4e1498bea87630ec4752451187623a8a287c29317d9086610c8b8c897712ec5ce450d832a065c13d44fb9486011401e833a888f09c41378a43037a0b24223834089f302ac153825e89ef1c1c51f44f584662a4c11b44f38fb62312278cd9706d23662277cccd0ec6333a275cde911c237aa273ca43067202cc19d44e58e52083c0e180050379138668481f91a0d123666d8cdd199a333c6608aab19710d664738a56867b0cf452142ad8f561dda152c60b0eed0a6e2728a448513290c1a08a6b0679078e0f18a3e848b237446c8a56844f0b24246846c840327c40fdc893148d07e652081f9055a1ebc51f41f98f6628ea0fbc359148904c60e2856a820b226c44b81b88207365c1bc8d988017138427381f703f2088461481fb05360a2400581310402089c6048bf718162edc122810317722fe43088b8a82072e445d2810517722edc5fc8bf717322e6c0818639147504165d98ba117622f1c5ec810517dd0a261448bc1054a04245ea429b854a042414d8bd917e2002c60544e78332314a270cc6518ad0ace0cc8c5084430acc270829317e2088414d8bda89c3301c1498beb17c22f8c6028bf915162fda149c22117ae2f54122822383fa2ef2110c1fd05122f0a0fec29309c2139c110822309be07f2273c219171d138625d8b9e89bf291427084df14762d7c2cc8b5c89c328fc5af806b16b9137e5ae806916bd136668a80071a2d135e6a780051aa1134e5228d5d0642357a263ce190706386a262ce7707f639e21d8c3b1149512fe75f81f31d810a8676380091d910a6e1448bc7054212ec1008ba285130a6c25f8219051112fe25d8ba08333311c51e8c4903322922146cccd051a333a1a3ca4b068e0cd44f544bb973202b45cd44b997ee2fe433c8673038512be5218815121a15cc417449f839606f224cc2e106360afa24bca4b1132114a24ac7d91189124e000830d058a0afa248ce5b093e3972247c63b0c6112165238483160a230a241c8bb148d12061088a548837142420d847980f211d605181bc883705ac20d44739bd237ac4778a4688d7083c0d54465949627ac58289f284f70e3c13d4461838e117c047808c88bf013c02a823088bb01d4037823088b71eac32940af877202bc1df4459948a105c22ac06106a5111e521826d04de09cc0de837b088e2952228c213042a06a210eca4306820874238846901761142229ca05129627d2228c07d0379113e14c8a3c889b28f40c88a3d02ba07a40d9444b84de057411b44498202011c51e4447948612ec1be834088830854046443d898610c4234442f891a123c0de4427948a0d741c14425910a22340e14423948e1f6c4828899140a1072210ca4711822bdc461441f85e60cea20ec8bd148d106e137826680f3097c1328079083309c40de44158cea19dc52b440b933e266c4cc899d038619bc3388a568813396c4d08e5c880723ac47881c288031c8c52b43ff846229dc11a43fb898a29221edc705147d01a60348a4485bf0b7c1e783ba84fb333413e8cce83b728fc522838909c60d441a981db013a0f6603b81bc866b22ac19a43d7902606e201ac03514790ece753850b1d510ec674f8ea11416291a1afc4db06bd0ebe52087a70e961df20f0ca9503c10eb62f9877c875726a452b43a986ae29121cdc93507350e966418c988747333413a8cce86bf0b9c1af411b823628ea1d0c8c5148d0d3618a834c873b)) (q (ReplayFast.packedGroup 6 0x35ac6ba46879b42368c2788d6b0ad10b561788e550cca16ec1cc84c70503077428883870d11002e0b282d5050231a4346868700150a06140800a8d1b07c462a4567949238c421a8e3282cb306c0b28c1c85e3159c5244219947a1a3410c858105e11a3652182f1009a0862322c645148d1a2e70786711c191a2675e82a08d0f088406545db8c0a176c2874685947a00ec261868382c606b2304c8f1090504c6304859102611a063e587df0aad061e0c389928cff0b9c20683c28cfb018433dc03b09f919de2948145052519d656b83a08c7728f42688a3d02c6175c234803f0c75151e52185450a8e16041fd81ac86ff176c1bf42e385c60afa338c91d148d19be01f84fc830f061c4c5466d810206f229cc94b0a7119ae1b781bc8ccb398c732834f1c9a394211fc7cd0aad07f66e48ddd1be104260fe8109047d19766d0865b9aea362a0f8cc7d03e231fa2a4cde907aa37aa200c4010a92295a32cce411ca10b3652382cb14660b3232bcc7d0e5231fa32acca51959100e6f484031bd5194e0b1846e82eb0e840ba841c8c9b0c7c18c81a88c9731f43908c7e8c8b34c41658d328917122c32246499bc237d22ecc0630bb119162448a548c8732b4660456f8ade04c2320c5790cc618ca31fca470fb6284c20e463d8bba143a31dc2c50351033606680cf035118e652184c9008e0ce231bc263152a0992315c1b90c2604c2311ca3d0a7e2a3c0da46218d9204ea247c5c7091e0dfa30fca3d0992058c30f81970359187e51e84c902c60b1430881ac8c3b15cc098444f889e154a30cc26f02d21782309c6c70d8a06e2308c1950351114e1c880cd08a50cfe19d8aaf067d180613880a304c517e62e586610c6117c64a6894f037117be3e885568bdb142c29945eb933a267c0e145e9832228f22f3c1f90aa5179651e81ed0bc701140d745e184ce2a0413441e1947e07840ef45178862145a2ecc03b019e063c27e429f853e154a2ebca3d09a2058c2eac1ab153606b22e7c1e903da06f2229c0a90122114a2e4c299075d171651e804503da14f22e1ca3d052a055c0d645c18c06143a2dfc325064e06a22dec95112a606e22bfc90b148d0b2e16587dd148515f66fb8ddd1b7e3722163c2c70af7291c482841c8aef2904363860f02750da6442836914850bae71a8e1105d515d66f68dfe8ae337146ef456d9b8a37622b5cd9d1b65095e12b8d868ad335c46c344d99ae23632269c4d909a5147e6698ce689db334c67644e5995232f2270cca919850af615e8c988333066463a44df98b631d226bc19918dd131662d8c6e85d30adc2bf8dee856f0adc2be8dda856f0adc2bd8dc6856f0a142bb8db4850b0a142708d9e850b095c26b8d8884af095c14282b705d234e212bc2571ae50a1625f82850aea33fa25fc4bf0ae233a225fc30b0ada3352185c30b0ad632fa185c30b0ad232aa185c2bd09be326a15ec2b5057a321215ac199056a31c20ccc2a903323172018c00f001a0714030830b006112b6390820709c90ec652086c70f56181c3bb435b8d8a253c0e486a10d260d6a169c4ed05a50aee28f84ac83fb07f415d423f83fa2f9c11f84c517fd0aa60fe82a9097e2fa21ccc3990761160e2c183b08b77396473445b99cae39a22dbce591ccd16d672b8e668b6738ec72545b19c7639222d7ce0905dd16b66f38dfa8b5737946fd45a99bce37e22d3cde51bf116966dd8dd28b4736f46e945a19b2636a22cfcd951b5116766ca8daa8b370b446be422b99e608aa2cbccf5045516566658cde8b27332466f458f999633822c6cca1196916266518cb68017002c64842d58016323a15dcbe7055107f615d81fd177d0aee5dd8bd285433adc15042b39d6e3aea065c0cb18f10a060658c768017032c0058c7a84430a0462f40cb8b120acc16a82bb0196088461345898502318a2c2c28118c10a8675c82a083bb3ab40ee43b19d360ec2288ce970a210e6673a83988b0739cc1cc44bb9ce212ea263ce6f09750bbe70b82ee85db3854176438d9c260e342638e1e871b0e34715457f9bae15f66e1857b9b6215de6cd84e19b0a135e12b8d6e85a334fc16842c19a7a0b0215ccd3b0571134e69b82b684af0ba426984d71a6a095c6a244d789ae354a269c4d31ac108ae682822a855f340c15742919a020a4226cccfd05090ba62ba82e909b233ec2708d0a89b3136468c457599ca15c6668856d997615ae6538569992e137e64082bd98da0ad60cc8c5885532ff411f4199898a066415e82b5183e2fec15441998332312a262cbe5097f2eec5e74219969e0862178cb4d04310a8617882a1097e3b12150c2a11d990bc617884c5097e3b0a262c2a11d950e661cc8e89098a39fa1ccc3991d2512ee25d8e87098a39f225dc3991d210bbe17784c71c450bbe1c68e2e85db0bb42638e2085db0e3471642eb85d6131c70e42eb871a38a2168c2d105d6095c6a642eb89ae356a168c4d31ad10b0616082d104ae352a168c4d71ab10b062698d6685730ae416082571a910b0626b8d568573134c6b242b7856e0ae412b8d468573135c6aa42b789a6358a115c22b056e138468942b789b23482157c2ef055e138468842af89b2347a148c2ed05221384687429189b23472142c2eb050a1384686428589b2346a140c28105a2032c61182b885030664627423f847e0b0415b82af1841) (q (ReplayFast.packedGroup 6 0xabe35e82ae8b2f1af42cb422b8d7a08aa12bc6bd04ad0a1635e82848f5f0f8c1f483b88beb17d448689008d171a2c0de47a985b20afa02fc0d300be13f23d1ca410d8a0a923cfca4908561e7626184b684b3097412c8224849b093412084f48f370f0c02b83b88d27364434943299496226419447999496228429947838be61e343c1465589d63752277ccdb091a13bc32a4435886a29223cac5910d711dee72d8e5d13621dea3c9cd971b32040c335455b8ab61564034829b0a7515fe2bf89050c710c061808a468f23024c080478f84de08d237ac23504620a640ff862c86031bd4180477394821d2c3b9478b84e609b452a478784de05ac1334785948a0d7453981f6884b365c2128d988f0302ac20783b88d7b33e414c8cf681971af4065877f18e5032e0658c8a8eff31f463f8c6b154631a23becdaf072636b23bdce5b0d5e397235cc5fb0c3905f6309817d06a110e610984390d711de61178777954e08b20daca3d00920a540da47758536136c4c9477394821e94364813a8ee320542b740c7832e031a301c6030c0e06e23b7ca4500ca104c29d473383de07ac52a471b8b8e143a038c0710e361ccc061476b9476103c013476998ae137c51e8c87191207c463484c48ecf1f3c082855680d737c46f984eb1baa15b2034c06b00d228ea1fbc3f714a91d962e586610c6516566668287199d163e2ca858f199a333c6628aab19711d8e4828899120116ce008801704f60b8420683b88b63365c6cc84f11116290a2b3c5670b650bbe17785b285730bbc2d8429185220ae235ec0cb191916ce35e85b28ec31af472342d1871a37b470142c1858219141688d7e8d7f0b046bd467d858235e21c6c38d0d7d0bb670382ec86b3291c20187270e460d6214cc29914790d4e5228993131e273c1298352818f031c33e475f881a0c1c1f84739949628144a589ec8db7017c39c46059146181236bc8a90dad1abe25486da885b1abc52342e5885a0e3c1728492867f0cfc52144df8b0a137a3aeca3b013e0462267ca1b0a5d132e26784cb14a91d6e504852c8e9b08b40b18a3c8a73292c4498a1b0a711d1e70282ec8e8b018c27e47439126292a39fca3b023229c408d473b8ace16c239cc0c7031e19ea39ac37306ee29522ccc2b5057a0e940f88c6880d701ac2cc8a3e823b28ec08c8a7302391cce027805504651cc66f8872f8d7e38041c6472d8042006420c809f0c6d1c6e0378075046501c6033807104651c665fc8bf7025e1a8c51d471180ce1c422bac7a714750dde6cb83771b310dce6cc8d9706e629121bbc37714890bae2ba82ea8e2f390c16a47159492132438a43d7902a0f5a38ac4b70d321b2451f47139c7a3902388c07104611c3e48489008e1b28f40da8a6f03651c2e520813b15ba14c2190c32114891c2605c81bc80db08bc03682348e0f330466b427d808207b40db427984fa09e452a441984de1062306ca4103720d2c306813a8e0b29140fb8ab107511c0e50d8414868b055c0db420d868a2902104c209041a2952380c0a70a811b6e25381bd135e1b6a27dc4e709f606f237fc6bd1c891bee05583bc8df328f40ca86dc8def03fc07b822e8deb172c0e146ef8c1e18340dc46ed83fe15ea375c113150604521dec3bf15620ef21ecc1b3005e0f62374c06507111b9e12982e706a32654571898e83b728fc0ed8a45147e017427183a9007a0d42372c4c308d11b8e02d81168dc31e342e6862c8dbb28f426486dc83bf077c52046df8e9628744fb400380060f3c0de46dd808e06b220fca430612107a36dc00303851b663f585568daf25441c5426784ce29ec13145ef852a08ba0edc06503b50e2e40985ee853b0a74117425f83f21e94055825e84b70a9c11241df8f4a15da016c037005a14f20bfc38b0b5e07e40ef414d84b601440894141828205fc0a646d59476046408b809f00b610ba302c6050c791b4e50e85328da331f463f8207041e06f2367c4170d9b02ac1dc4125824a049c52a46cb817a06f2035c06b14891b0e16484668d8301c4033822c868b182c1a2468b839e070a33aca470cea15322d7ca410bfe149a110c16518d628fc51e8c5703e208846398c868acf1a2c2d742eb8ace1a2c175438d8d160e322c2c1650b09134e32284d28573191415c42c18c8a0b022cdc6450b3516360b28220833308640b281988197059406542578432059432282568617059410c830a856f08643228165056d0a1610c81650c8a0a146d944d78432059426b44bf82ca086425f42bd82ca086415e42b582ca086415a42a982ca0864154410982ca08640844589801616322c1c00b0b110bc6178858287330bc41cc44bb85e212ea263c2f1098d16ce2b385b28b63159c2d842ed8d160bb2177c68b1c160bba35fc5671c6d1af62b38e388d7717dc2fd81b883e7247c0f942cb8596291a35cc16f0a851ade0d4827b05ca0ee2017c1ad005e06ca156c2ad14811ad652381b90d5a1f3c20e46b38746336a358c69f08522952357c54d15e6152a356c89d113e06e229cca050a711aae51d80c902311aa61e480b503791a9e51e8047052a175a1e4c3c907a22952351cbf90cd22fda34fc36306ca295234dc2cb03fe107204ac09508391a6652484c9032212da34bc09304e208da34aca41044614c4303834a8d27360c5228da51b4e1a462788d8b0d1f) (ReplayFast.packedGroup 6 0x2b3431a411185160a1c0de40ed948e223c484854a81b7324c10b8c94818732e466286b2817f365c1b48d98813f011419d40059496291c002852f0d5a1d44520408588e22a4c23640058222291c0838a490a5e224c1d580ed021604742608e951baa0e4c6d680dd01b639ac6df8dfd1b32068c6f582171926060475483971c9a001428d851d1482338c3a0874b0d8e329465c83a30b12164c1158671179a1aec15485850196327c6588cc519b633bc15782c1013e120c0ff81410aba07e43d58a3b015602145248a410a5e047426087410302068c04f8483028205ca042c0270232141c20c8079017e14145228d830ed2168464e83950186169c67582910d7e363c6d28db91b9a37846fa874705de16d417881dd0d120e1c28884c71cc6394c37f8e3d09ea267404286e702f905060ff8a4914821b1c0a08217000a0a643b68a3d02c608dc20c8a4506ce158c01781910966184417c417399c629043a083a3042e324c65285890e9632e42c9822b0ce22f3415485850196327c6588cc519b633bc15782c101ba036c35d86c7148e29240838111028214bc08e84c11d2a224c6ea83931b5a07146df8dfd1b32068c6f5855d0f5628ec0688d830b420e542d38769193a030c67582910d7e145c0b94493826a04520b9cdad1cd629240838d99034637ac754810b01da0e5c7268a451b06363c6d28db91b9a37846fa874705de16d417881dd0d120e1c28884c71cc6394c37f8e3d133a28f43738163092605cc290409f99c629043a0874b197219c45e6852f148e224c6ea83931b5a39ac48b8d6d034637ac6df83a3042e324c65285890b2608ac15485850196327c6588cc519b633bc15782c1020e366433e859f072a169c74a81111bfa3aa462b8769193a027c06184e519d6147c14884d31aea13643498da11b7236dc6e68dc91bc237746fa8df10e8e1cbc17787610e2e0bac6c1856d0ad215aa338ca410d8e044452481410a5e0eac08e839307f20fc406481f514761eac2ae81a30302189431484828b47106427a4141863a291208ec1811d2a35ac52180db1b7e291c08881071b32068c6f58ea90726224c6ea8671064205040a18a451b061f0448b84830b461894520855d03f21eac51d80ab039a032408e45a3979a290410b8c930552393408580ed072e36b47358dfd0e9632e467185a28ce3291c08381810ce1168e65285890b0a032c64f8cb10b1e0e8c6628cdb0b2e166c2d083950b4e33bc157867d1b1e36946dc8dcd1bc237d43a382ef0b6a0bc40ee8689070e14442638e631ca61d8439785a2823b03c408e4037806e06f2338ca43122e1eea308c0690e09168e6f887691bba32746e480c30f8a36da2c1c7ab0d29141e08883ab073e2922265c045083d05ce0ca84b70a8605cc3ba43ab881a291215ec40f1475083e37f8e528223044452541d7809a0ce2088c1110a5d06860cb8610830f15a40c1c51f09a501360268a3c82fb0c2434f8a5509aa0d72099c07b01061782088c899148d04361e08a810785041e0c181a106a1027e2c680cb042e324c64f85831966163c1158cc50d6633bc15782c1013e0a4467580c314961d0452040c3994a0e8c6568706813f063410b8c93000a1afc09983a518fa31fc5518a3d18d21b4438c82bd17c62f845248a3d1496027c105820f04221cac39281a3042e0604520874102c609c4297817d07260aac088810d020e030c0ff84830f7e132a061c0c309ea0a5c1e4417d948217cc525874104e214bc3a587ab013e085c002807904d205cc0c389c90de629142ae82990f2e01b427f8501148e224c283841714aa05f40eb83aa8a8b058c1ef41a3830a068c1a844cb8ce20e7a0bec35104a629043d5817d0a5e0a641c9823700de0f020beca4114961d4c2ae817d0a5d0f7e14a8696873f2aec1f841d38b9e057c29e41cd8826056e06483f0826704cc15484c518d20ad40ad8253148a019420b87cb1491056e1a881a11ad635d46c8859d0d26292c0c0852f14820e4c3a88dad1b72168c735815b1bfa151419a415b872636b40d08d99034637ac08580ed0bd638f475483971c9a1f246db8da11b16360a099c2b5081e0aa42628c69056a04cc0328a448267291415484c518d20ad40028a4b03a60b8418382a7042e29043a0874b0c321f341ef852102b605b42f084f904e21064139826d0a0e0e7c179813309961c140e647cd854e1864055811f147a13440b181cd07520d5c39687110256141c28285010d3d074e3e58a48829f056c0a741cd839a074c2e284190bc11f2e52284e3063a14ea3e4ce951496373c2d4873b0b6a0bc40ee8689070e14442638e631ca61bfc3a38df51bc2378c6ea8dc91126370215ac18d14762f8435182b48f8f106413442a9855206365db81f5177106060c0818d06a11f166758da10522196a3e1c67d1b1d1f0652389170b9a120a329c4c30ca502a60d480a907711efe523848316061532154c2a902121a8c5f14545948615cc40a890d0a891ef6523890507411eee2b98544826704cc1c084288f730b241138a9308e11ece3198631009a0a640d643f787e60fda345c3cf11d61a2a3d8ca3d008200a40d546cd8a121b3230ec5fd0c39191617385090d9d0e36520878d0a4d0ba61488cd719d50b4e01f81a884330b4c16641658d7a0e340b2864504320ba470142918d7a0a42269c6bd09a5)))) (q (q (ReplayFast.packedGroup 6 0x20ce20780c9073d1f7e35d838c897b35d43ef42a19b160ee20eec1dd054104de09b8bf886871324023834285db12f43c58163046d04e61e78138843f37c4176421b80d60bb20c6c21f0436063240bca3f0f56205a418c6bf1b1d20be02081ae905b37cc17646eb8dd610922f8c1950a850e2e2f8838b037120a60c281c29033172c40c430b940a0c2a21cc1950871209e6c18a451aee0e046c58d6b09e21fca238ca43062211c2412ca410e821e342d747f58d3a26323f3c2a70156103c394471f8b8e107238ec71d0e3e295a2a0c9170ae61b821eac10909890f2e6d28610814b02942a0413987aa0f2c09c47c99ad60e023cdc79b08321f9c0de479b817a1b7e16d83ba8617252c36f40bf98d228fc62b8a3d0fe60e0405f836f0615177e6f18df4841731f41058c7e8703136431a8d830ad10c2e3ea830b03050dee3c5838106f50a362fb85de85073334667828d05051d9e3fa8c7c8d13396c4d08e5c8b4b31f43448c7e8b2f204c07287668583165c160422b84560b022cdc5970b350ace115859a83bb077415945938b2616923cac5931b9d18462c98dcc8197032c30842af99e20aba2cfcc890b3d05f60be8a4488930a6422447378e6e290235ec6bd148d029e0538a3a8dc71f24520417582ea291a0f5c1eb14791876363879489db13b45234587902a1872035c06b148d128e25084a305ed15be51d81250d55123651d81230dc50c4e2c3856e811b024404642d7880e1e2a15fc2d7057d063e189818e81a3034404dc09b0f35063e0c7848c9047128c25081bc8f9b1f3472d4821934e397229aca210a6920760fc813a8757335c1d5412b825628ea1bdc37b08311ede3db86e89033237c2a743a5874a138240bc59107b5204632b849e8a7b06cc534853c844308842cf47698ed2167a31acda30c69203e0fc8530901b1e94385434387f20d0a171c50905ce1034171831901510b7e16f86b2901728fc63581f10509201e281841c84132fe409a8bf6827308240de413797ee04dc09c41499412292a0a2c149028a13da375c1cf0f25174e2e98a3a89a7201c269449f9cb639741cb84a9094e127a2ddc4b904ad147e3758a3a82b7103c0ad427986e6134c13c851e83fb07f439742819ca60b542dd8e411c7a102414048098ec2394a403c7e90a3d20166b68a43148a360c27887be9007394c17686fe828f051c31646af93621aba19dca3b0156103c2848a4505ce16cc054852100c20c7c19d81169003362c3f947ff9bd237ac1e583d314a90da651e804706d11ff60e781bc8ff733bc15745e3947a1fc42f187208e6f1cdc3c685528d170f5434547f9990e167a054c27b01511fde05083d507750b8e173827b05c602a23fac4ad18fd1fce6d086348ba70a9c13f44998ba612621bdc37b0f151fc66f48deb0e420f4c1e582088fdf084c0b684f88f9b1f3472e47ed8a421c02119c231151a08ca3f5c3a5195d1fa61d284e48fcf01ec13145b19b2e36642d8888714ad15ae6f48deb0a921a2a0c3c1870ad51f8e6bb8d8a8d1723c434544218b9623c421047e189ca060a3efcd8b0fbb37741dccda10c6a372211dc23b047a0ee21b7cd9706de3662343c6870c691af650286bc86770cc419d83ba8fab31f463f86d103961a223e9c03f035911d61e183bf05b611d2148cceb05211e6e04785408d970f0c3cd86ca8503398c2638280827304e452a4033947a07b401981ae8fa30b8415f418d8f1a063232ec65d0c6912fe25f84d2814f034405381128f9b129c25481bc82eb1f6c502817484bf07e43d2825f154e02ac130406b9b9637746df806a8dd702ac37547718b0e1dc23e4c7ab055a2bac111425784ae0a142b587c589e235aa3dfc5690ad51eee3e786d88efb290c1fc83388a6b1eb429a44798c3211e23a4ca150a5d08fe3ef823e8bbf1d242ef4555935e15520a3c1470c611dd63b58729815e01e232ecd83148a290c6b684f10cb91c6e484862c8bbf177c38d44bb89760a02276c5cd09d91c862a481bd0e2f37a41e78dea8e13315c06d46879b0629146bb8d8b0d0d1ba649d8534800737a46f585490006100a1bfc5c706fd05460b381508d7b1f6c20e46098b961822359c3d503791a4e28584148d131c8439481c28873055c21c4111999a04446674671925e24022a1c1570a850ece0b183b28c67245c35a40538c6616040d64035806a014a31fc2570ad517f66f483cb1bd516662fe85730c5914464d781c2870f14441c343b38a062814234418d8b9a13f40d640db81b606342cc41658efa036c0c6816485ab0ecc16a456b8efa15aa2d2c77d0b490e563be8394833306340cc4257831a036c12b430b831a036c18542b78efa036c0c686bd056d135e0c684d6897f063406d84be8213063408443a581b60e922c4c0db0b11002e06d800b194232da0eec3b303b90e1e1d983868c6b1df46db461181b6327a2cfc0db1939164e3be8db88a0f140c29541eb851e07ac0d944fd922e160431644ed922e18fa029c05309f905660ac8542806300fc0698030891b00fc02f412b854604ac3ae448382ce150a238ca4307f218e2142c0db0efa06346c1828485030ecc1cc828088db28f40ae870d00fe08d2141c28314a90eae276829086d313440d6433b80e600e4384428b8fb61ef20a8c1510a850a1e52588990eb505ce663848c82831ba4522411d8c62) (ReplayFast.packedGroup 6 0x1e8c51f8213042a0bf45538a410c16085c51e86a70322058c2f281eb121210f422881c5007e175c47b833909ce06bc43c85c9089e0a5c0de81ef0bce123c33583150bda028c13081bb0a3a19bc35483e507d60efa21eca3d042e0b14251843c91fb085c4a58713148d23de51e84c903d206ba476c8990e711e8e5208217054a290c51e84c90c16149c14c86c90f4600fc0b181ac8f47084c10a8a43042e28f41d887a3066a06a452388ed0e7223be162843c8d6f142435b48ed842e140c45f47d1947a132428b81630fa518c616287d0860318c451e42dd8042008c522830905e60b7426d878483f7042c07380f90a060c040fd8a4a8feb0b2c23844a38a06291c44c88be83cb26c43fa41db83b6291201bc081006d078e51f81e314ea0792092c4a30249214e525889d10a50c9e193803491d301b443e46db864e1b6a0acc1a90a2e0562472ca4b1132214a471c2170a65237e28480a8817b02d405e84669177227c24745978f460cd21cfc40d08e90af60fa85f3057a0e7a195c04d148509ce13984a1065500960d7802503c109de12989550b2d089645d827681b7036c51e41938a4e15442a98a3f03f201941128193147908061008a4a91b706e42c8862a83af290c18481d6912f032c2c68c569003291c48b8800901b203452045198a322922081c10314891f7e3ef8a4090ef286c43b486d90da28fa448c89714911a6634c8a3e8e9b1e343a6486b872621aa1b7c36f148906760ce8a4890932124522434386220d0a40cc819148d14d64e485348f7722443dd428b8516291a44aca4b0a6e2c1c295485d93ea292a17dc6c505f5176e45585da8a7f14fc524484190ba291a0a7c433029d176618f85d886472104520408d842a0232063c323018d0a3644a828c8b2f03742cb44cf899e292a46ac01d00321b4200fc023003e1b42468c50907751f1e22887c68c63011c2e140538c620a6402948cf94760a9c3b54867866a219a336c46f0cda06ca462c35d005614ea3b5ca3b01561daa1a3ca4b143a0d1a117caa7045d01165218045118917562ea8a3c908b211452548cb9296133a43ac875149523161b3833e8e131c2451e48c385e6230242fc85f14952306522833114ea0d7245fc8451495160e2c18a408977397c74a84ba80af01d402b82608c0f09bc0f4818a88b728ec2c8860708b522f60c88a3c8cdb00bc33648bb863a29123b7ca45063a138c3b7414d9476104c032814c9173085c3a0844a8e27281444041159476105c08a42d59d2a1d84381871305a909de522840d04ed109e5228383084e29d419848b7948217cc1c648b58d9229022edc74f0bb50bee3a882fa916737cc3974385815618da1bec27104cd0dee137827106f60df41c281bc8997290c26480190036132a458ca41096e0a92452c36b0f1500f601e887a905f20bc0de413987a604e2413c525104d079e0b481e68d3307a4452453f89c60c2434c40ff81fa03fc29f48a582d2078a25bc6c9096d228e1e48474913706443108a3e912f138c0ce43fb87f612da446ca410c260a92445ca3f0322138c4364885851e08d228cc4e3110901c614a841900e205741ff443d82c610f2039ca3f09c6019428c404f80de013c1df405180e601441df44ef995a030c66384ee91130a6410b8550910f01a413b4885833a28f2077ca3d0986058c2e7819101dd1b3613d86cc901b184c4064883872603241fc886a9103292c44c852a8c4728f40f680410c4514f6229885081df14f451e40eb81d603bc0d6487f812217ba43ec42b085e194a428c51710a1200e6f8880290f729141aa8ab906611b463688a3c8e9b0a643a644f982d213e2369ca4b0e961b4a43cca3d0532058c0d648778a1602ac05748758e9614ca439c2170e8208ca438c7450a2d21be5258a1b0f311a0e3418a3c8d0b28f414a868490db07b402e81e090d72264207839e90d31e1c0de4853949628144294867869617b2432c3d70be9211e42380708bdf058c2f748538b7a14aa335ca4b062a214a1bcc3790cd5218e402856c8ce3223c33848618752027429d485f869614aa18cc38f06310dbe1b0836e86172264185437188320dc43c541e78322173c0f34827818e06a21b7c2db06b9040e3f9882706de040c088818290bb223c50688dd051514661538518853b0a6414e432994961d04194485b881a01940558859854e148408f485794961d04504884480e3106403881bc90ab0fdc358424f8486093c11a4853943611920a7c213029d21460d48451029d203e305892f07ae1d8a3adca4b0e821d6a3eec72f0fba37c214ec77705391c0e52588930e051e764078112833b06443ce419b833a066a0ecc49d03b1213e34687f8909b049c214484b9cd6131a038c09300e11c1e65687070521211e13788468167022c05987849043208472d484980ba0d9c382419b833606a2423c16107fd21162968b0b0a55210e51d81210eb921062a88adf0a61208e525894b0a450abe66b82ae826f2fe45fb81350e32208c09b45798af2198c31745418bf6150241fc06d03790a866ee8d77054110161fa8405073d0a6e14d8a48907b36942c940078b62001c39a483b947a0a5436e431986321f4241cc7930396109241bc3f90ebd20d63ea8284900320d41804727948a360c2788800848b0bfc39382448137026c0d448358fae19d2341c2950d05)) (q (ReplayFast.packedGroup 6 0x292a084c1090ff2167c3bf83d48ba31744639859f18ae0f522c4c5890ba508ae27086350b1e030c1154015802a292a0ccc5d1033118466d386108db7369c3ca45939b4e164a35fcda50f29167635f859c8d6f1afc6c8467d8cfa1672148ccd905211ace44b8cb08d5f225c659400b912e002a065c0cb196118d60658cb289c3032c00540db81b61382272c0db09c9137e06d8cae85530aa426f458585521612084c10909bd00e62908038862f1cf418b42bd8bfe0af2318c60311b5107620e8a4086530ca452446299196292a313c79f149118863f08a4a8c2f1c4c5254305860a18c2139c4ff04e5181607188528bdb23b452543858a160e12009c39100250bb644f82ec864f034c19345db886a238a2eac5f317c5174e2c785d284571fec11545d3920e08aa2e8c1090b09170e65c83a30f1d0a2616482888ad3032c0058cb30b1d152e0ce8a3c8a87140c42e42038fe2080c10287fe8a2b10e435b4449929614da214c2990ba9107636282ac880b09c435743fd911e2912041c08307fd0f061b6866c82b306840ac437f947601942e940b585b602d41dd436d816e11a21b4c2cb0fb611c2194c4c30322144a192ca3b148a1dbc03285d305c21482050c6c90a25026e522836d06b900e613d809a805700ac01c811680a328ec05080510e7d0c8631a8d830ad1096e51f806509d2096a18bc6c50f050bb63a7837e802b252c3894013802a004c3f64287852a112a135ca4b06522c2c1434143862a292a09ec143027a0be208cca3b081e0462110cde911ce37aa0e6ca4b11261d6a0dfcd83148a16742d087c50cf905ee10883c882731eac51089c90dd100260048c5681ff178420c80fd86da2292059ca45081a09aa004c00914950226091804102010026004839302f61da40848be105522f340648617148208843d58a49080a20cc523889d113e184c09d8625148e189c30b889f112622741fe80f701fa28f43c6840f072603243148299042e1d441a588b90e02236c0e28a450642147404482cb0986145c43c8319034102260558a4501ee28f42428089148a068425984b505c20314462810d01661aca044c2ed01fa28f407f85c3027206a417083c0801305ec3b4858d0112292411081bf18d231cc3fc8a410f1a1e5c63e8c7f0e5605e451e810917c20aa45e686290c4a103c52384530342146c342851708a215143b384c3039a08cc0048514839b28f40d0878d18fe31f43d982a9179a18a4312829902c60da443c86850a2e03ac52180fd01ea114448582330d7a08dc05d83cf03990c0652386bd140a1fd20e6c4290f1506fe0848be105522f3451e81cd147a1b6c0c882990986058c43c81b301fa06fc419839102b1073636d8450811329240448217044228f40bd876905522f3430b810917c2130c52087ab039908ce52384850a960b2c1d941cd871e20cc07e86210d0502265228769147a29241928011002a05ec28b84c305522f343148625148e058c044841d05960c62044c2a9179a04245f0850314120ecc37b8089039905ee3b482a9179a189c30b810917c208840bd8825147a29243c882331482069c5248825147a1eac30b8955069618840b184c30d0610f407a829c8467290c23882c50465069e40a861c82f708843b482a9179a189c30b86290c4a04245f08a490f22209451e81a702f60c0418b8a41102a291429d834b0c0a22ac05685ed0b650c5e52182c508e10c063b482a9179a18943148a4902122f8430b862704421e4441281a702f628f4520858d04662054522853b0696031c0e385db115611440d485d102ae17b41ef87ef0ece1c3a119ca3d01920a6452184e704c20fe4119809103420da2119c2990892112c17b417b947a0aa45e68001102605ec5228a4309ce09841fc84cb08320c04048880704650c0651e84c905522f340848be10602209a0d3ca3d1482185c31387910c52189414c8901126a193c4928a4508a622ac2a18001104e06840ab86dd1486037407286270c52189414c8a470d6a0c5c3e789fb0a8e069c47e48ab8ea617023c8c8ab115223ec2a1ca410a862232090c1210f211fd63fa841c813b29143b7831d0826019404e838889cf290c02384c907f20c44273490f9132291a485c4510a8a1b4229dca410696223218dca4505c20c6a180c1a106010c6e18d853a920f13bc3fd471b8bfe1c6a481c50b0a651c2638484e483c7078c51f48ff886a142c42e48fd8f121e5c52b459d8b3a360c6c7488f80ca138c29d44c585521312387cc69114d096e51f817104b50f0e447870e8117022c05a83c291871c6410487fd0971229e63987f88fc3252c4374483948a008401184828f7307fc211479f832e1e7a3d9c211147915362a6842d0fe91ea6151856e8f471ee420c478f998a336a03ac7090fc1015602a8075077d1c9663e8c7f0e4a1cac52b46a780d20cc2337c40d06dd120e20684828c7b32941d184be8a871d4446d41f38f2e07ca29bc50b0a6d078e0b481e903c504c640a813086c70d8c214424f8a86055c12745c994961d444374493886a21ba02bca3f03c6015c2e7416182c21e3a247c077036d120e522830711850da651e816306d10c5e48b8316887b140c45f40599476016424943eb914e18f215fc2c3057d0f963d9805314850ce616187a885fb01b4336415582aa120a130c3e1148e226452188fd0982) (q (ReplayFast.packedGroup 6 0xebc1dfc3bf0905036e3c18c5701b512ee287833687e3193420683f0875b39441d684ba89bf16d426f45c585e211ca2d5c5ab055116de2b58648891b28ec064848c89bf0bc410f84de89c316a42ef82b909c1120e178848288e711cc0ee45ab8d1a229a2cfcddd01ce0ee20ccc1090d1a06622c7c051148e292c44988568aa3372427e450f8e62131c720866489fb0e646ee873b070e13862da874705e2137e107848383ba398c239c4c7066d059615b8df302c90b466f882d0877f1d842db43af8ec239521d6c6ff0b6d0e666f085aa870f37846fb437f89c2163a005c00b0b1d0bc674a82f086e33a541cc43379d2a0e1a192c1ff0a1d02fe05f8a448327064c520424f8426093a053c0a714810c5e3ca8a4a848b236412242bd8b3e291a07ec0fd06e10a063d5831684d7120c52241d9899a076206dc1d301b508fe06e860483db1ecc52241d38552137a0ccc1990ff106361ca85a881a7290c51e84d1047e034a0c4c163094611a2069c1d3037901465228a4900a20c7435e8519086214f2053c613055901ce441885680b31424522822505ce103403180a880a3014426e8a3c80a3291c671878d149601642f983af179a16143a088b718d631cc3fa822b00a235b437487fb0cfa29242f485cd00e639341358dfd1baa130451e8c5703e2058c26285c50f2235d435b859306b23a5442b8e6b1b7e1c9c1aa8dc90e8e377417782810e5e37c46f5856b115a051a02cca3d014e2912028ca4b00e601443a085f30f1a154c5238741149217a42f9878d0b9a282448b8541104a13f445d8a3d098206bc18a8a4503d207b429b840d01a611d2028ca4700e6292c5248a3d032217343c68059147602ac41285411412103c3a084c10f3a0c54232853710ee0efc06981f5057a014419b85cf035d034e48b85cd0f1a1b840a3882b0d161f02039ca4300e617cc0c48a49147a130c0c88a4b0e821e341d6851d0a3622dc52385cd14121504412879d148a13f418a840d03c606bc29b818d00aa11ca039ca4b14921e343a08a3d098601ca053ca49098628ec153840f0322138c032837f014e034c28b851280e728ec522832509c601942198073014215420c4ca471486292c2a0818884d7292c3a0826b148d15f617388de86ab37541aa447383da11ca02ac0a300aa18da239c6f708e90d562be83551bc10d666ea85ab1bc236fc3d1435586aa1b6a110c47304420d6208ecbf90cf22fda02cca3b081e02ac15388cf00b207d408e471d97f22fdc10486790ad50d6638e8358861b0c3402384d1058a1df2241c2db090520961c98856902f35dc3934275999e09d466644258046008439e40e781ce03a42124129821604a421248078032006c39e44dd9492137421583288feb213c15447f19ad61f2426c86da80d701ac39747eb8fd633020c4c79d0f29041608281888fdf0e943c14321864237223f6c74114951e4665c87908fd7137c34687ea8087290c18383670085079e0f381bc8fc31fac36e47c58dd61efa3d9c8310c211e8e6ba854e8f231fac3c84793839e1cf22a8ca3b01561e4c2a8454f8d6e153a3cfca4b0d5a215a3cec89f10ad1e5618a8522809b011c026871a83470e0c03481a28f2728ec0fa840f0f39174651e81a903421a1207dc0f501f613d22afc5d10abd123e0ae848e8abf2f342af469199720e8c269461187961a44308470787461c1a3c8ccc10f070e8c174477f832e28f23b4c7270f911d3e21a886e8b5b35dc6c186871b16372436d8de30b5a0ae46fa8df709d637546ee417b98fa31fc105817b0da1076e522831d03b515d6034857484fb064413e4029810200a40de473f9aee136235ec5d91479081627287e90e321d9a0ecc20503b1067e0cf88b5147d167e48b86bc806f28f4261802e805300dc014811a8abf28ec5f0855f0b3d179651e819109921792035cdd500d510962128a4309e2291239ec7931489164e1aa85928bd317cc2f48a3f0f56226c51e4733948606f417980428e3f0aa462b404387f2010a2e8cc690ba1153e30883559b06362a0fbc1f7156e0d52246ca3b0826123213fca3b0156009a030ca3b00c209fa144ca4306c20a2219eca47113e1c7a11fca4306c20b2419e41a385b621ea0c4c3d7047e06e20c0c18913c2068c0c0854e8c5b05ac243446b947a130c235459f98ae137a2c0c271085e1e8a1d3c1f9044508be2618163010a119c21a8503099d06c651e84c310f1066e14c82950c59017e21a8890806b0a9c5238a41147a292c01a874b036100d65248391071e066c18e8065082e017c42880d3006a02743e583a708f106c652484e314962874194843508c9017e10b8a49148e290451e8391071e066c18e839300ca22fc42b88510a06003c069805f0bb2063c0b184c310b609fc52185f30cd20cac48b83e5036207fc14c822f0e990cae2c0832a8a23085c0fc813a83cb26340f2851085530aa43fc859f0efe131219fc7e90755010e021833e8e27060c36887e88e1f0e941d182e889af28ec5f086a309ad0a063b082808e031fa434684e48cdf2914183866e8def173c1e383cd0e6515d603283da848b237438e824486eb28fc36388168327064c2ba855286e30dc41ba841886e322941b846e98c6a030a22aca450a4a11540d446e394821b1c371439d94aa1e2c1ce46dd99720e8c66082ae8c6718cc52345d39132) (ReplayFast.packedGroup 6 0x19342aa871d0751155671e858501961c7c27787fb0b1232b466082e90b3a0e546c181ed07321cec3248747041e16e425d82f11c82077439883371bba131c6e48e630ec21a1a083cdbf148e28fc5208a49147a130c0b18e4d07462f342c28ca501961c7c2778ce30ff616245228cad18d2286c2758893051a32e466082e90b3a0e540838435096a10c421985db08ca150c7358d8303da315c3ca84c517c62f842f985350aaa143c6e480310d0e1a4401c87668aab338c1d18ca5179a1c7c6568a3f1482291c1468cb919820ba42c280cb09de1fec6df8d8303da085c2c4859d072a13ac48b8a3d02c6393471e855509c22f8c2f9879c8a6b245c2e5866100a5061e6718ca5179a1c7c6568cc105d2161406584ef0ff6360c0f685890b3a0e5471e877d030e372472d84e0820f36fc5e68585194a032c38f84ef19c61fec2c483a3195a28fc5208a47051a32e466082e90b3a0e5444984eb1436245c51e8e4d18d21b4c3a987511b0607b4083850303f6150c4aa83151cd6184c2b98c570f2a13145f187ab0b0618c43cb8789027a143c40d83a1048a24ec29a450f9ad635d42878d8b084a3722083cce3074632945e6871f195a28fc5208a49148e0a3465c8cc105d2161406584ef0ff636fc3698d8303da085c2c4859d072a224c2758a1b122e28f426181631c9a38f4634865308d20b2c05b881918ae13143d08e6b0f2a2f8c2f9879d09c2372440b86910cae192c08389e30d191e862758e4d1ad635d46c584251b9239ac28741078cae192c3ea82ff020d1e763bd839700da0a642bc450f9c7a16a439d8ca509c216542878396830f38f45e68585194a032c38f84ef19c61fec2c48cad19820ba42ce83951b0607b42d4873b0efa3724270859509220e5c09b80e7030d1b4e6718a3f1482291c1468a1b1c9a11944aa89571cd61aec1f58be30f290fae1f580a68ccb0a640d944738ae6207c3dd834a851b1d2c2dd828d0d8e19aa1b8ce5b1cc60dc473584728b8b255c2e445bb8e961e9438545959c7a177c2b887470e62083c72084bb8b7219942e243cd9bba083c72d8e5d0b7212a44d882f1000612ec0ee433f83da0cfc1e54273879a09ca1d4ce3d0e3e32b466082e90b0a032c27787fb1aee153c2c4859d072a37541cc873b0d6e39346348a3f1b061a1c6e483550dfe13f412b88d5102104d63df86fe805728ec02d802b0751045651d805b026a045217eca410e961e94369857702761b1419a412f947a058c17e4129947604bc3ae4111994a2f343df81110252073c2ca85ba8efb35d46c18d8b0ef90b1621882c48e57291c44c8d830d4636fc5228ca518d228fc5e686ff100a095c0d3886518fa31fc18a8925126a1cac3a488fc8d6301bc35845559c9a1e52083c7e5020e1552366c41305ce1b32162c2c50631109665287c9084a1fca3cace3d1b7e32945e6871f195a161406584ef0dba0dfc1608a3f147a32e46608c6918ae13143c1859d072a291c2758d8303da16a439d83a3148a19343438dc90bbe13843a38e5b1cba0b5425389af13621cc43ea84b904ae15c23c9c8d50412095a389c217042a10f44778451034200c2212c42502521c4a181c921125a17fc18188fd0f4215723a4c9fb0e911e460ff85a28eeb122c2d94075900a12e403a4111994a1efc21288070e7a04443ba467398d219cc51f461187961844212880702220ba2102cc69147e2f3451e8c57098a081233ccbcd14762f8433c44838b521cc439d84828efb32945e687f3020604a438484b90e321e4a3bac71905091c4e3ea869089af2f3426b46058c0a11fe32b869088fb11f423f846e8c0b329424f88d50c0909d665285490e2e09d4389468f907a164c278868e867f32942128807025204443ea833e8ce71efc212880702521f54088825717f22fdc38c86730dd51dae29080608ec3396c2488183026e1c22102cc5704091cbe1d18ce305d1143e07386570a1d1c9e0fc87ab1476103c05585210ee91c3e1d182ae847f08fc05342d38156103c50e874b0f4a1c2c23286c90d8a1b1c16940db97c61c3c06d8bf917ee1c64339876683fb36fc2b581fc8dff37546e48ddd1c9a38f410d856d041e16e417881dd066e131c73186651cb6397472084a913621bde00182d0830f1c240c346e184f6142417281a908a20344434444f898610d44aa843d062a1aec4778469038e113c164861f0cda00fc228806c85a71ab42618163086a255418a843d117e1aec0e388ef08d2113c236861f049e0b4a35eca050e1608fc35e852a8b03329432483871bd237ac2a48ddd11e21d9c2c08dc88db708fc39c870b0d7b227c309446d8e161b2451e84c302c6149c22781b1006e00fc228846d00da06f405782c907221f441d945818d22205a096c42b02c6194c43e812d0d810b7e28480ab081e1e1c46882df0ce904b6147812c8917142c23242f5947a10e426080ab05ca14843b582f5042a114444481a10fa50eb67268e3d041e15ac24f873107590bd6260842b0b020bd21d6ce631c820eb2096c297025a122a1d6ce3d1c9a127c1d643eb8b8e0faa241ce4109051a3617f8800840b2f3410287e8875f252c36942eb8c921d1c177856d05d6377439883ae8cf31a8c14243af9c860ebc20483be8c9b0e8c65c8ca5179a1a440c182058c961394102810b097118163f483a30305143e34887be8907))))) (q (q (q (ReplayFast.packedGroup 6 0x12d444c8917063a38f46348a3b17c600ac1028c57030635dc34385ad06aa1bfc3398d6b09e219bc01885170072110436881bd03fe18fc0e781810971013e0ff8440805328fc5228a41149228f452380bf1bfa0fbc1f183e9009612c40368dd51b7e2f342c28ca501961c7c2778ce30ff616241d18cad086a148c65c8cc105d216741ca8e6b11321d2421884b50bfe130c0b1851b0a3a38f463484a30b5e22fc232848b05321e5c3c48665143200dc62b85b1040613142d380290f5610746c181ed0c920ae40278a411492338c65280ab10ee1bec236817b1ad61a446ba83810269013e5f0864d0d0e1bfc39587bf038e1f446b540298986058c51d80ab10ee106411a822d042a1c4c02780970052026410c846680db10d444c85ff122e292418e8a1b0e9e17242ed85430ea6203c1eb8a3b00561eec1a58613038a15cc35c851700d203442208861037a07fc0cd81608097291c05f8dfd148217fc51f8a4907d20f8c6df8917147a146c28e83a3179a161465280cb0e3e13bc67187fb0b1238f45228cad18d201b403782170e961d4c3a88d83037e32e41eb839519821d8c17488310096069c29d893518ae0c540828277098a029408688990e92360c52484c302c6338c71e8ca50f0239ac28585050a862174329846908ba02f450086d1000e1a446bb86870b5a0d5437f87bf1ad60cb443d805b021e041a052cbe10c9a1a1c2d68e6b0255012e735806d1baa36fc67183a3194a2f3438f8cad148201bc3a58cb919820ba451f8a4717c6291452480bf1bfa085c3a9875107ae08140c186871b9237746bb8d830b0a032c27787fb10620d5471e8589037e0e542d68c57147602ac44c85ff07d20f8c1f78a3d0a3614747268c690dfe19cc3c98d6b060a029402580db074632e43c9850b10ee1bec3cd817b0e32095a06dc54312aa0c5430983130ad6127c26f404b94823934524851d0a3628f452380bf1bfa0fbc1f4889900da01bc10b8a3b148a1d2c67183a3194a2f3438f8cad197233041748e3d1b7e1614065858909de1fec0df83951b0620c45f18205030616b46bb868706aa37546e48ddd18ae1bfc3398d6b060a029463487930bfe0f8c48b84c302c611a405b804b083221cc0ff8233028e166434580db069504ae6718ca5179a1c7c6568cc105d235dc2c280cb09de1fec4188355147e315c3518a410bfe36fc5228c690dfe1cac12b85f90b49041e09981bc81b709dc08640a5922e130c71e8e5b0ca602142da850306660bc434d81dd014a0cdc0d084c7035e398c101880280df01b452380bf1bfa226452085ff147e29241f483e3122e28f42618163148a0c7425185af031222fc32982990f2e1e2405b89fb01b617a445881b10cca04bc336829b09aa0ccc0408aa70e9a07fc037804f00a6043428585050cce0b841cd8a57059a269c16782bb0955036e6348bcd148202fc6fe8a3f0b5e315c2628a49147a128c32984c3031202dc14c806d0bfe0fbc6df8a4702c6338c652871f195a28ec5f180db015604ac3b9812f0cda092c083412b997219347358bcd0b0a3294065871f09de338c3fd8d770d6e16242ce8395148238f46c186870b5a012c1aa86fe820f1b0408c406d948e02fc6fe8899148217fc51f83e907de28f4522806d0ea61d441eb880f078628ec3a982171436245c52484c3119a234c11981ff0b960294095895513c60c5430983a106260b2c3eb81c3045e031434e81e50342041a095c54306a2194c2028872820f0a6c289406d948202fc6fe8d83179a161465280cb0e3e13bc67187fb1b7e0e8c6568a3f1492291c1468cb919820ba40f688310b1206fc1ca84eb143622642ff83e907c60fbc48b8a3d0986058c28d851d1c9a38f45228c69040211942d781890ca639ac4aa8299059602dc1f58c57103228ec5f184c50c9a1a1c2d68dc90bbe012c2b8821f041e16e417881dd066e131c7318e5d09221dec254801900da1b043ae812b0a22045c12480a1069202ac35483c48097315c14c8163074629146528c69179a19cc3c98d6b08320ccc3a682350096187a05fcdbf148e290472681071baa02fc21a85231cd62f342c28ca501961c7c2778ce30ff616241d18cad19723304174859d072a31a451f8d8303da0ea42628c56817f28fc52081071baa36fc5238e4d179a161465280cb0e3e13bc67187fb0b1232b46348c57098a02fc3a58d83037e32e41ca8cc10e5e07b473583a99c7a0e6439d8cb9075237a46f5854904ea23c4343877b0aa10ea665c8e3d194a19243a3820f0b7212ec1788e4103ba1cc419b8ddd098e372473186050d0d051671e86490e8e083c25d8e410e6237746e48768817f39ac6df8bcd0b0a3294065871f19c6162427787fb037e0e546c18c6918ae13140838a47147e29045248a3d0986058c28d851d1c9a0e8c65683a91b7e2f342c28ca501961c7c671858909de1fec0df83951b0631a462b84c5148e245c51f8a41149228f426181630a36147472683a31c7a291465687a50d4a148c2dd895512ae067c36380a1101a1aec356829b09aa0bb42e38527093210f42278a3b17c6036c02986650ca635ac0f68145040604dc6ba83971b16138405f8dc8875332e4660872f03da0ea42f983b10bd2107429385350d5a06c433288bf04060ecc199850e875332e46348bcd098a37547268ce3148a329451f8a3b17c6) (ReplayFast.packedGroup 6 0x16e6608dd51ada1e0c6ba865d06aa372415c8ddd0b6a0bc40ee8337098e398c107821f043609d4402400380062922027c0cb06fd012e28680310a29000e0148a430982000c2158a3d02c6089c51f8a41148a0c2426d84b70b7610e451d862708260c24370805b06ce0d7a001c0291482290c51d8a3f0096291c03a8cb91cd638f40278dfd005235b40258bcd0b0a3294065871f09de338c3fd837f0b3619f45228a3b1b7e0e541d18cad19820ba41ac873b0f4635d428d851d148e37547268be3148613c404c8e5b1cba12444d884a9026e000c3848183028902665e6858501961c7c27787fb195a330417487a31aea0dfc2cd867d072a2f8c51d85b509fa0bc46e481dd0fe60cdc26c84c70306398c384820f023a08242db874680eb0b4c51e404f9b7e39ac0148d6d00962f342c28ca501961c7c2778ce30ff60e8c6568a3f14862904523804f19723304174837f0b3619f46ba86b70b260d641f0851b0a3a37547268a4506122f8c2788e3d18d228f462b8205008a060c26c87f306aa372415c86ff1bba01d45f18a3b18d228fc72d8491093e04dc32b828480eb16d417881dd066e131c731820f043e37a438b8074812f290c260830905920d841a040758ad605ec08e8284809f22642ff874b0f4a148c3b981df12ae28f40b1844e809728fc5208a47051a0e8c65c8dbf0a3614742758e6b009e291c5208893009610d450d8465086228ec21985210a86176c2588bcd0b0a3294065871f09de0dfc0148d6d0b36338c3fd867d147e0a341d18cad197233041748d750d6e164c2758a45148613c46df83cb0b52104c28d851d1c9a13041848be31c7a31a41f0865d0056372422385df057228f462b816300a621cc262864d046a16d40ff880505321c6c2b881d7043e10fc1078370809f37f4027404b9cd62f342c28ca501961c7c277837f005235b42cd8ce30ff619f451f8a41148e0a341d18cad197233041748d750d6e164c2758a45148613c46df83cb0b52146c28e8e4d17c628ec71e8c6900ea00a45218a4506121304523889307c224240258e6b179a161465280cb0e3e13bc1bf8d6d0b36338c3fd867d147e290414683a3195a32e466082e91aea1adc2c984eb09e236fc1e585a90a3614747268be3147638f46348d830cba37242ef82b9147a315c262864d100a15c410f820f05aa16e416882f103ba0cdc2638e631cb612441cb81370cae0ada03acdfd0e7628f462b84c50c9a13643f98dc909c2165472d8e5d0922129c4d781371069014e72d8e5d094a12440b18217148613041848053008a111c3e68873110a019c358405387e60fdc3c58884809f38f45e68585194a032c38f84ef06fe00a46b6859b19c61fec33e8cad19820ba46ba86b70b26291452184f1079616a439d8e4d17c628ec32e81871b9203e408580750b29012e0e581fb10320b2c10e4029949600a4025842b1491012e0148a45147e012c524850905ce290426d804f0be61eac51e8163098610e404b82170e961d4c3a8831d0a3a146c20680a104460a64462835d00a603f405d850309ea106c0ff8633038a02a417185b308ae0262027c4db0a120b9c5208a3b014a085c3a58787063a147428d833b0f0a05bc02740a5947619141c984db0a12290421e8a3d02c6130c23e825f01421c2a04cc255090d025e52085f301420ab2027c0fd04cd012e5248a3f148229140148a47147a136c26180a10b760c740b188931436012c2f981f50bf617dc51d83150cd6104c2a18217005611bc23e887d08ee0df2025ca1b147e00a452284db148228f42618a470142146c28e831d02c6224c02587ab055a088c10b8753053201b42a1846f00de08d2025cbcd0b0a3294065871f09de338c3fd8589147e28f46568a45148200a45238c6918ae131426d84c3014216ec65c8cc10e5e167418e843909d60d3c1d18e3d14762f8c3268dbf1cd6189c6bb83950a9e025c04c87890f2e0a6451d8413143628fc26d84c301420c7444983ef0056012c10b87530ea21db41eb83c3125a013c281854312fa25dc2ac8575048a21843c880ec80970fbc51d84130a3a1c2c25181f9009502666fe8d830d0e37242ef8747090615c433987931ad60b743704097947e28f46528bcd0e3e32b45228a410b0a032c671858909de1fec0148a4718d2315c26284db098602842dd8cb919821cbc5f1864d1aee28ec6df854f0b3a0e54735816309d60d3c71e8527074e1d4c6c186871b92177c04b8a3b09b6130c05083a70826286c28e831d1126245c1f7802b0096140c2a183150ae6161c3b8862f00d21a3409488610ff9025e6fe8747090615c433982f51ad501be029848905ad01b64be897706ea0c52029c4c302c611bc027847b1189013e0b188e8809728ec261816308de04b436a402987462f342c28ca501961c7c2778ce30ff616245208e3d148a32b46348a3f149228f40b184c3148e245c6df80bf1bfa0fbc1f183e90bfe012c21a84b5096210c421985231cd632e466082e90b3a0e5403680290ea61d446c183d710621d8c03781a70a6a14ec62b810504ee13142d286910d0e16b40958be10c8e1154027805280df338c1d18ca5179a1c7c6568a47148228fc524804b086a148c65c8cc105d2161406584ef0ff600a46c18831017e37f410b8a45147a0fbc1f183e9096201b46df85890b3a0e5473584330862)) (q (ReplayFast.packedGroup 6 0x32b465c8cc105d220c441e804504d610342f984d103e238f45248e6b0a7e138c0a7851d0862315c012803309fe08a46df869f03da1c140a08063056a214413d86910ac21a1c6bb85ad07de016a019c003148a00a451e84d1060e017c0158a410be601141358a470a46292429f8431004a06447358299083213c46c18bcd0b0a32940658ce300ba16242d084ef0ff60e8c6568cb919820ba4418883d02c608c40198299005629042f98a47122e15e452280031492292c51e8029060e017c291851d03220a3c14b826b08321034268816304621bd40ff832b10560f9447b81af090a19a40de81ef0d16028c029403383fe00cc6df80991bfa01341f483ef01a61184438402589c614740c8828f052e0a642068307042e114424585270bce018c01f80250e8a078c0f381ef07ce228a029c6370a0a2152022c0030052015451e8003148a292c014830700be291c0b18a1b1126150c2328217017a134402982350832011428d8a4880bb2f341548c5680ab29242f240538052292c51e816300062914183805f148200ac2f98a471436119444985430a46134410b80bd052e011420c805510e60a645e68585194a032c2e1804f19c61fec16081bf074632e42788e4d1b0638f45248e6b0a7e147462b82a9195a33041748831107a36fc0f6865d1b9206440ff821709d629141838a4b081a0294029806309c2145c6fe808f009a034a02ac217122e11cc37a40458592119c52283070046008424d84a100ce101c2088a54806729142788dbf079500a65258a471ad6290c01586a31b0629140018e3d179a1614652804f0196292473584e3147a058c26181910a3a146c18e83291482338c02f84310be60acc62b81eb0a4614d41548cb90b8632b41d187fb198206fc3e182e91aea1a3c6c58dbf0c2202741ac840d0066015410b84510916018c4308029081a0fa402281e903de228c2e740299bfa1cec01480970fe613941bb86eb17c20f2401a86fa80ab000c5248a3d0322291418e84c30056291c04e840d006636fc520805f0a4617cc671851b0a3a39ac02e8dfd0006292451e8191148a0c74261802b148e0274206803319c6290402f8523074632e46528bcd18ae0aa46568cc105d2161406585c30ff6013c6b582b3037e360c3e1868f06b236fc6ba8d8b1486058c2f9853503d6146c28e81f11cd638f41f480550fe60d5415c86ff0f7e1a4426282b518d61dbc3f381a704ee02fa02ec3a3197232945e68c57055232b466082e90b0a032c2e187fb148a013c6b582b3037e360c3e1868f06b237543088d751b16290c0b1802b0a6a000c0f589171c7a1cec02e802903661fcc0f78373073902fe1a5848a80ab1bac39a850500a90276522800319c6360c5208a47149228f418e805f0a4632e46528bcd0056315c1548cad198235ac2c280cb0b861fec3e18dbf0c220e8c1748d751b16013c15981bf0d1e290c0b184c3032217cc29a84e3065210c42198e6b0d46393471e8a1b112613ac05885430bb637f404e84e11b92025c3f984e50dd62f8422f871100ca104c42c40bd84da2212058ca1b0f3217243a980a0814b291418e840d09c61f2c38283b7076a03f431b405d948a360c6b58ca5179a0aa46568585019613bc36e87c31972330430883a305d235d46c58a4300561a8c0018299052e15e42b586490e8e0eb46ee8dc9012e1fcc27286eb0e6a2f84282872c8067291402e80330711028649788a110c9027648b80031cb61e7421d87650bf20cac21440979b060a4432d810280eb377440383b880df36fc0b2406d994a0e943874067837a1b0c52282f3037a02c4460402b947a000c51d82a7148a019452484e3029e104c194831d013a10c4290814d0056079a02dcdfd00510116332817e8007000c52540299baa393471e8074800729140148a43000629042f98a3d008a291c51f8a410f560c1c524851d0a3610ac26d84390e2a189c1568223042e1d4c14c806700da01bc281805a80df136c2158163046a01bc3294067881a0b942be405b9126133a022ca450052290c2788d6d179a1614652804f01961c7c277859b1b06168467187fb0f8620f4634800318ae13146568a3f147a290c0528a4709e2360c6b687c319c632e466083a305d2197435f8e6b00b639ac51f8a3d1486029452384f119c632e466083a305d2197435f8e4d1c7a329427585a90142292428d851d1cd628fc52085f3147a290c0528a47060e0f8c1f08909027209844978097008a19c420c8067147e28f452085f30f56396c72e8821093e26b44d886630b16197c2ee80bf01ba1b1c09e86950e46052c3cb840080cf36fc2758e4d19c6290c71e8ca51b92177c15c85b505e2077419b84c71cc6083c10f8571100a1a444978a1b1126058c5208c7d18fe192c32b820b0da205ec3ea821105fe1f9446b85dd017a083414c84f5073a019c1b140a19bfa1cec0508e5b1cba129c4d787d50d2220146e58dbf0b2902867358a43197233041d182e90cba38f4050405b86b2034471e8d6d197233041d182e91aea19741aa82b91c9a290c1838ca507c201146df805b0dfe127c23f880481a337f46df8098817f286c449866b062a150c02940bd8d8e1bc4379834c814b29043a583b1148e0bb418b40a19bfa13c435f84e11b7e372204cce3d1baa0e6439d8e4d1ada35d432e807586aa37243a383cd09f9) (q (ReplayFast.packedGroup 6 0x13c0658033147a292c02d890d1ad632e42e183a30b36338c3fd8a451b06315c33e87c3082e0c741548cad19820ba46ba868f1b16291c6df8423113228142e585c7013216f429d885d01ca1b5c28580a110ca094c0c283590fee24d432883fd0b4a02dc34486eb18d239343f984c5130a25fc3488e6b09ee1efc11080628067290401c8035147600cc5218a4b0bfe069c0338a4b01be038c02640678b7a0bf2026c94b068d00ce5218a41007200d451d81a7149600cc3a08a0705020cd442240338072290c520803500de0fb46ea8cb914761a8c5f08a4b121a35ac5e68585194a0e8c065804f00661e3c66086dd0b3619f404e80e501c6204c45486d712a221941298c57148a360c39787c31aea1a3c1ac84090d0239ac5238dbf02ea125c2d289871c9a013428d80b0809b31a431e838106aa37246ee8ce30222018c10d854905de013403340639b9637543d1864900c502c61c18a450a3a109c3e580fd03aa07442f0409d9486290401c80351476292c0d3834b0bda291a037ca3b034e292c450892f0bea204c1a58620806b00d4522405981be03644334035947e290401c8a4b09c60c7401a874100a2124c2a54035948200e45258003006a0c2c5234035800628fc2718039147a06444368059006a02945234035806a1f9c2858497148d016651f8a3d19c607c46b58bcd0b0a31ac2d5863506fe3294277859b195a1b7433e8cb919820e8c5258003129610245208039148628ec5f084d70d4602c43808dd5075635d435b859306b2360c02c8e4d012e0d545238dbf084622643498dc90b96315c00c8ddd0dd6095c037821b10120bbc73583be80b328fc0c8831d09c6292c521843900b2291c00084370c2e1f6c1fd84af0695018e10d856d0ae20bbc04e4039948a00e45218a4b1482000c03180b3148e15042dd80bd8d8a1e7a059c0bd0826018c5208039000628fc2718065016628f40c880bf03ea28fc1538259022502fe51f8a4b063a104c3c680b300ca138c3a08737032607e40ce84330862148412e8112817b018c5258a410072000c3a0878d147617cc3d38552816717cc3c68a4b0e821e9c2a94063948200e40018a4300c6291c2a080b314961d0405e8a4b1126215a05ec0ab104a1e7c4ab81c90d8a122c38585b30e4d02ce5258a3f00a2224c50d875a80c70c745258a410072000c3a0878d147617cc52380630f56154a031ca4b14121d0451f8051112a10d428c4039948200e45238a4b0e96252c50e846480b727fc4dc81f2807302cc520803900a228fc5258a071486291c27685cd0a82227c1ad8632807329140598bcd18ae0aa42c286e9194a32b436e83a31972330451e806319c60ba46b58d750d6e18d41bf859b0cfa164c1ac8dd51bfa292c52180b71c9a102402d80bd0a3614745208a4b1486018c4a5831d0156103c27182a700ca18645238917140a1f6c19e8141063603f41c2826908ca10540b68751113a216c0dc8357038a00e205ecc69098a291c6df8917140a1f6c7358d831b1610941aa8dc90e8e37741778067017a01aa02dc51b0a3a28f4059806308122f3462b82a90b0a1ba46528cad0dba0e8c65c8cc119c60ba46b58d750d6e18d41bf859b0cfa164c1ac8dd51bfa28fc635888b032207c427182a7098a1fa4348869909b20e0439083550e8e0bbc6df8e6b00b502f63988de90a9209d402987c4816f191421c82e70726143413d8a47064e28143ed82de80c729146b583a319722f3462b82a9194a32b46608be114761a8c27283ab1aea02cc2c286e90dba1adc671818307020d5431a837f0b3619f42c983591bfa1d1c1778dd5017e02dc2068d6b074632e45e68c57055232946568cc117c228ec35184e5075635d405985850dd21b7435b8ce303060e0431a837f0b3619f42c983591bfa1fc428d851d1576375451e84db05ce02f46348d83118a0d7403180fd1b9636fc73582eb0a92080c390816b02ba10bc0c540bf9c9a10247358067148e01ac6c187bf100e039c0fe40bd85ce136c206851b0a3a2aec0b88225118a0d740ea80fe816f35ac1d18cb9179a315c1548ca5195a33045f08a3b0d4613941d58d750166161437486dd0d6e338c0c1838106aa18d41bf859b0cfa164c1ac8dfd0e8e0bbc51e880b00d602dc26e8a3e816f39342048e6b00cd018e5f08bcd14761a8c27281831ad6018c521405582d20152059c0a5148d018e0318678814b292c50d894b140a224c42e409d85a2019a04cca47140a13ca047c74705de019e40483be80c71efc00f864b107101760e98cc080b728fc12d80651c9a07842da81ef05e2077419b84c71cc620243988ddd1b921fcc13c876880ab057430340538c12291a026c6eb02c901161d183aa807f329452a82830416134a019ca3b0d462f845e68cad0332157a00cc0190042180454a84788057063c01c4025899a11a423780b7093a06f2001c003004a137451e4029948a13a4031831f01650096001802900aa29140148003147a0c1c02f8a41148e148c012802b09fe1404524826b148a103418384d102c6064428e81eb0e1a175c34f85cf007e0e2446080a30376070417087c680570094001802904d628f420c8163046a08541098a4903221f4431d4025947a0a3c14b8a45005213c46c18bcd0b0a32940658ce3000600ac02e85890b4213bc3fd830700be290452385230746) (ReplayFast.packedGroup 6 0x30c3fd83a305d207b403c80290e8e159c00a8a490096393406d80b300b6245c28e851b140a252c05584c1147e217439c80670d260af40ba8a19042e16cc0ff8013034200c428b81a902aa178c3988ddd07721f8c34885a5092a1c92019ca45148200540558a3f148e105c52587410f1a209403580ff02060e34298895703ea07e4245827f00c216cc2288728805336fc071401f9b7e360c6b6865b0772377410f80bf105900565258015143a291c0038a49148a0c2451e801f00be29043a58464802b007c01a8a3b0d462f845e685850e3e18d462b806f0ad20ad451e801f03e21f8416081bf197202dc1d18dbf148e292452284e3000e0c2442484f11b06292c6ea8a4119c601441748ca5106207b4348808f0fc60ee46ee83870a7e110c02a8721043e0bbc0148899002a1a4c10b826b006500d60018051148100a6003801f148e28f45208a451baa360c6df8a3b0d462f845e685850e3e18d462b806f056a07c43f083a3197202dc67182e903da13c40288ca50d221f8c1dc8ddd070e17cc524819109c60c2442484c91bfa147428d8747006a1cc406587210ad6080c48b815d0cca15e200fca3b147e007c3da8a4b148e2904083874b0db6000a00fca3b147e042c0018a4b129600e452389091132290450288810ea21d4c42e8a191baa36fc0038a4509e2360c62b8be1179a1a8c65c805d147a32940148045056a338c32687e30772377463483a30b0a1c7c31a806f055e20c419f80f90ad20b040df808f01ce0bbc10b8693081a1eac524830907d2147428d80b100da15b400f80071492291418482e50872136c17386270151007e72680db003e0b4421180ed034e016c04c838b1bd217f40ff897f130a0f4c0be80d1051e112a00fcc69147e360c6b6880502ca15b400f864b0ded03e632483870a921c5c6ee86d101f1039e5e68c57056a360c65c83a314761a8c5f085850e3e18d4037805d055e042c51e8a3f194a00a402288311b7e0cfc5238c69000e29142788dd50c9a16043f183b91bba039a01ccdfd1b060e8c51d86a317c22f342c2871f0c6a315c0378cb900ba0abc0858a3d194a00a402288310ad20b040df8a3f056a001c5248a45061213c46ea8a471b7e0cfc0478ce30c9a16043f1874707720bbc6ee80e501b63934172843909b6189c01c40e598d228fc62b80e51479042e51f8a3b01fe292a083c0ff1495041648b8deb0ad622bc3204035806a036a081ca4b141229043a088bf113a1f7a05cc7a300f21cec2da809703ba0cdc04e80b9041d036e40485b9012e077419b80a1813a028406d865881ff29043a088b681f30ee425f87e281db108c0d382770b8e14ea073c21f105a152438b856d0da201b2072c731116637a46f585490ada23c43b3806c81c719241c382750541036e2048e3c80171acc00540d38e3e1aba068ca3f0a92088417986a709ed02ce6c18dd51ada0e8c65c82e9097a032a058c8d5003e11d405880b30b49032e6ea8731116602fe13a8862817b0f3c20c40b98e8e19241c382750e7e0c846ee409f88320dec04f40b78e3e1faa058c0b1148d02ce2108a4681631f64475867481433994425409d9cc6212a04bce6b05e1023e41e839880f30e541cc406f83a605ca036c257148901ae36380bc80cf1d24525406383ee291202bc30d1485013e63e8c7f04161202025c6450722105c055804a80730b9c20688de806700640de4007948a291c01980071482292c44988568067001c5208051147e290c52385410066085c525838d116e07d42fb8a3b015602f418a870b091607e42d9806108a1001e5238007000600cc10b85ec800f001c5254029979a28ec5f086a309c9001e0018a41000e291c502894b148a00e40198217042600a405586bd0a6e07e43d585b30ed61142014c033000629040038a471296085c51d87ab0d79001e5258a490006290452388231ad6360c5e68585194a032c51f8c6b0b5613bc6568a41148a291c51e81f118ae131403687c3009e166c33e83a5117a00a4001894b1486016c01c840d081239346fe8033042e32e41d1851d19c61fbc3f481831aea1a3c04b835906aa39ac047851b08ca01ac24587391432285433c87bf07260a9c37d81db07a2001a014ca49007200cc52282e709b60c74014845904261b32014c0290066085c51d8a410f56291c00186db149500a601c8a45147a103426d831d05ce0d740198a3f005222f40318a3f081a0854109850902e2145413d867f048e02e402b4063842a094428a40398066000c10b8539148d00d626e8e4c8067292452080390bfe292c01980030e820e3401a4033806a290401c80330bfe292c3a0838c809b0ebc5254033806a00e45208a4b006617fc4a582fc8067291451e8033009a290c5258a4100b600d401c85ff121a105c18e8a47084622643ed85c70132019c05b80ab129617b420a87490d261d4450c83d70ec6069403c825305b609dc1c586130ae6161c257806f00c501e605587ae80df26cc47e40679486292c4868a471132026421185c7140a17fc0338a470bfe290c21185c70ea20f5c3b1890d113202643ed805b1082231c36b834b0c2612bc4d9830280cf2394296881511921d8a031c069044618bc0fc87ad0dfa102c08a83530a1601e2026c035007229040268a4b0bfe252c17e404d806a29043d580391486069c5e68585194a)))) (q (q (ReplayFast.packedGroup 6 0x130c523889914120a54003845302c6146c04f80831496022c5238a0902c6114c0038295113202ac28180c9003228fc04788470832085c109822d03fe024c0de80b1010200ec07084510232000405a40818106058c14a84c30ba210c432980810355027e02d8517076602ec000838f00ae021c482809f042e2a9c11681ff012602dc28f81170556048c03d409f82c60a54055884707fe17bc09181ff023e08cc11e809f047502ee0b1829508a2211c1ff8159024608e408f407b80f60bda05bc8ab111902d62e0888c8163023c0418295000e1064423821308a60924058816301060a5411681ff08a6226426180ab081e241452280c7104e145c13d85b305c2027c11940b1948611c4023861e813f23841e2408f8106058c14a84c30f61022e5028a4680f7130c0af88bf0a06007c237405b832e033c33d401d84821aaa00cca4b0106012c52388990116140c05980b10096016c0418a471132022c28180b30d2600640ae828709f21ee403d8a3a8033016c0418a471132022c28180b30d26006404f808f01060fa452388990d26022c281801d09ce0a2c1e7839f1489027e0de809e8163001c2a280ee813f0a540c886228117291c04f83e90116012c041845307da0a540b184c310a2145c13e85ed067202c2045c04b01060a54003808b02c62a9c116809301dd02ce10b88be8163085c42340af82c608b2054c7ab0aee165a02dc05b148d018614a8191089a20ba02dc89900c2291418e805a813f020c2ec8a44811f023c10b874f042608542df88911489023e0418a450bb20c7404f808f00ea224204fc08b014a291a047c50300cb0194525408b8106012c14a800702c6130c13e88468107000c00280a5148d01ee521804709ce00cc14a84c9032206dc2e7869704c2292a003c00700ea000c03940078006130c0b180bb149601cc03d8343148a103416d800708a6130c0b1831d01760cc446080690106068428683388107103448782db000e114c520831d07d20ce43428a3f0352072401084c3000e0a5452180510052012421e875307ae020c18a89550c1e18aa041c503004600742a184cf0a16022c365808480f7291400182951482292c03e8a470ba6215c251821709ce241428182cb012a13d416187530ea213fc261807b034221440ac8a3f049a08e4121851d01060f5c001851b12aa144c03683e309aa15ba041c4cf081a02d203ec4c302c60db4329407b88a6000a03ac00308a6145a039c77f0d0901be52584530a8a130c14a85a3037a07fc04a86b50596071428b8319010a01ec0ac406d8c620124028406789ea08b428182170a590196450862880c3292c50e887480bb024c014405b80be28f202ac157019a040201ac049147a0a5401a81b480a71b2441d4051947a130c341404580fa020a001c0450005012e2c78a40808b291c0028a411496286c0e6403f947a0a54023861e807306840d64035953a06aa019ca491486291c0198a410b1e28fc5258741006a28ec371841d0f3d00d60398a4080670fe452081f51496215c0198a448057196c6ea802a80670e4c44c875e8063058c0d5402d82ce099a015c02b01d237546df8a470c920e1c03a856a805736fc3d1865b1b7e291c32483870b3e100a014c4c302c60f04329402586d6213200fc0250249005628b801383420552002ca47000a29040288003104629240038a45000a28f400a841700ca138c18d830906de212415381e701560a9c0c784510f8e05b40154005948e28fc0028a41149616ec411806b000500165258a3f0066000c002894b1482291c44c8a0511021d443a9885d042e1a4c2ff89091baa360c0038a4509e22f3438f858519c608ac2d08dbf18d2034c06187fb074632e4652864305d207b403c8c57098a00a451e8163002a02ac52484c1082e012c2d98e4d0a3614741f783e907c21ebc43b83bd0162094c348801f08461f6c3de838b07ae03b40ff86c70b0e0c4c00980690d1606840168116803f37546df8007148a13c46c187e30772377400a80ab197229242608309003e201404f84cb05de036c2b6826505a20a8c39087ff09aa0d940ec40059baa360c0038a4509e22f3438f858519c608ac2d08dbf18d2034c06187fb00660e8c65c8ca50c860ba40f6807918ae13140148a3d002a105c5248dfd00961d1c726856701b6146c28e8031072600d428280050e2e19bc16d873109aa04346ee83c7077200fc3f140059bfa338c6348bcd18ae13140038a4509e2291c6df871f197200cc6528643147a29046ea8d830b0a08ac2d080d301861fec1d182e903da01e401487470ace0054524804b1c9a036c0598a4b006222740018a05006a11241a585730ea21aec4a58a3f0a16001448b81630982230c3ea86910fc60ee46ee873101ca37ac5f188af0f561874082819b0ac604f201aca4b00620e4c5238dfd19c631a45e68c57098a001c52284f11b7e1c7c65c8033194a190c51e8a411baa360c2c2822b0b42034c06187fb07460ba40f6807900521d1c2b380151492012c72680db0166245c0018a050fb60cf428e851b129602ac51f84170d9e0ef4057805302f61a443f183b91bba1cc46f588af11d6230c0728be30be608fc32089e70bd61b9a018ca41149600cc0018dfd19c631a45e68c57098a001c52284f1148e36fc38f8cb9194a190c51e8dd51b06161411585a101a6) (ReplayFast.packedGroup 6 0x338c174405d947a0a540ab86f880b709c41164057812e015a02cc0611479009e52080271495015e19b81dc803f007c52540558c66292a029c5831495013617d8a4a809321ac52540478d5a292a021c9551495010644f8a4a807f1d4c525403d913a292a01dc751149500de5258753113e22fa019c04314860c44260828907f200cc51e82950c7200fc04882150b4500d64c1888707b500be26d82e7085e18b2002c27b02b5000e00280a5000500b6524845302c6103414a80298986010401e803705c20682011ca3d032a00860018a3d052a00a200fca1b13921eda00cca4b062a133a009c38f0671001e5208023002600640038a450106290c1fc84cb0066139c0118a4b0026013420c894b052a011c2648021015a085c038850300ca14bc28584530b66098c0d0848f00fd006639c8a468027020c0038033052a290c1f683f9148a132c2738019147e007c51d87ab00e6058c02b80530aca085c2d180750a8a024439980130351001e525801f1476008452380070bba171440740079496008c5238857120a00b40b18083052a291400c8a3f003e28ec3d5860b005e255c4aa803501b21b1c2c8881500da04c417c889b0092085c4f1846b000e01ba01aca4b12aa2c2c21a8163052a1eac305834b1136128c01d8028805f292c0118a4710ae241401681630986020c0398295003228fc00f8a3b0f56182c010800700ea114c013803503fe024c1198153005e01540008451034205641ec405594960d2c42f889b0a4e017201ac019147e007c51d860b149600b45228023004e020c2298007081a291c42b816309860a5401a80d901ba0ec440a80810c62085c024803d0b4500d604180231496114c0168a45000e01cc00f8a3b004202b400c8a3f006a00042d980590a7500d6523885702c6130c14a8451034205642a283d8805f28fc3d580d901ba1b1c2c888150c620be42568034805b292c00c8a3f003e28ec0118021015a291c39c8415014a142c0d3834b04ee1eba013c7510839007e5258023148e215c0b18083052a007c261802d0a06022c003802f0832009c04980ae804f008c5238857010600b404580070a060fa40468163052a007c26188470426009c21885d0807709c40498066805f0a5401740278a06020c14a866c803f291c00f8a050059007e523808307d2008c42b808d0342015c4828163052a12d40cf851b07c6147426180c9004202b4003805b0c1e2054480864f0076007c10b8055023601a435c401f82c6020c0648023004202b400c8a3f0aee10f40fc8653004e1aac421801e80b7008c523800701060fa404681a10002058c25a819f0a360f8c28e84c3019200840568019147e0d2c152843d08d2021c02d80df12ae19ac481878080b718340fc80270d56210c03d40558246049c17b88470b460e7428181ff093a0b1c042403b81aa03043d44023949622645234021803228fc525803b00ee1d4401088f908b60cd2010c083149601dc3a082950ea61d4410b8019147e00ec5228a3b0f56182c1f68a470042006c01188b904de057404883ff0a0601540418a4b00ee1d0414a8021117207fc0ae821704de0ffc281854d039e291c3a98019147e00ec51d87ab0c160da418088f511e6116c33b8529069616f40bb88290aad015602a808311e624142bf829300ae111403481a102a2016c0d44055812a0b2c03784708043291c0418a4b00ee0a543a98751003228fc01d8a4514761eac3058055081a022401084e7000e0b6c48283d706d2108c04c8763079e0434286861b02c60ac441d81a306f2151a044ca4b00ee1d040418a45042e01fc2a281bd003228fc01d8a45081a020c0208a4b00ee1d443a98453148e0a5451d84c302c600f4040c3d704ee0b840d0806c807b06ac3d8803c80ff292c3a08217148613241fc80470a8a107a02ac083149601dc3a082950ea61d4410b8019147e00ec5228a3b0f56182c497880f08b614a4521834b09920fe40238001083e024c1ef813f00a901de00c8a3f007628ec52580a90106292c00c8a3f007628ec30587ab113601dc293807f0a560a7c040845300bb140c0b18685148e0a7428b8a0500b9020651f860b0a561d64293407f9616292a03bc7ab0c16292c29685330a06255c4aa85770a4e06e405b83250eae058c14e403b8076291c016c08308a602040d082950192292c1f68899117e02cc3a5802d1496103c04184530102226442b88bf0166027c3a98751052a02ac06483d70dda01dc4aa86d9148a14bc41382770a16055c1dd8781046e0f743de8089017901de5258899081e020c229808110ae22fc059809f0dda0a540558019147e0d2c0e281a902ae08dc0478419000e1c0c34987bd079e1b7c522402d948613241fc8047024201dc5218047099202cc52589550a5e29142858827083e09bc0164077869607140d4834509f601dc03f815111fe099a04fc1a101060a54165836908e2001c3e784c302c615141a581c502b20f62040c083149602045238899117e027c0ff80b1071e0b2c21880c5148902c62bd8056813f000404182950192006451f87410ea21d4c1a586ef0c26027c04483f91486023a04fc083052a103c2d18899071e020c273800705b224141eb877101321d8c34588cd0219023e0d3848d148902065238a4b113202ca01dc40f0106032452583ed003228fc28180ab0116)) (q (ReplayFast.packedGroup 5 0x291c0528a490a3a000410b854502c60a5428d84c3046a21fc010865300fa003c07e81a10966011404387b100c500060008007000600bc01c8a3f000a00ec02483b119c6292451e8a47001a36fc6348ca500161acc0b1829518ae1eac18e8503087a00dc1c98743007a010402381431baa184c0538cb90b8607243508465002e10342298837064601943fd81a9005200d43e68d6b0012018416081bf063239342318e3d017100060018039147e001401d8049076228f45238163052a1eac524805b004e000c01d8a3d00da024414a816300b6291c0028a490002001c001840d007628f40368091052a058c02d8039147e292400680050f560c740e486c50d4206a413d83f100520b8415f80f30ab606f410380108003011c30187390002008c2e840279136009c01080470e71012600183b1147a291c0b182950f5629240fa889b004e014402380d7087a1de201dca470fda001401c8a3f076201ac3cf83230eaa013201cca3d0072292200bc017000500e6001804b148e0c742ec805f002e000c18e84c3029e176401c8058802f01fc2a287430146005a01cc53d04f610c415f401d82f2291c3a1801d0f2e09142164017842e1dd42284005949228ec00b82a7147e07e40028003006600ec0018a3d0986291c0b186150bf617dc35d80550002140c0a4806d14ee024407a803880771b1401d870a800b291c51d8017054e28fc0fc80050d8a00ec09d40058006005c51d8a3d063a0a8c15584130a36012410b87ed00e6001416d8083004a29540404049800607e41538a3f147a226c40e85530d8e06c402380f5087a01ea012c00308260fd41e38024803b000c31286150ab9005e51e8a49148e000c51d8017019202ac08c80f10092215a00bc0031476031c18e80170426021200bc0031476031c18e8413010a000c2618163086606542f8805101d6007407d40058006001c51d80c7063a0a5424681bd0b46005407b801700090216003800314760324055800501e20462020ca41065e01041d88316805f37f4003401b803600ba041c50504e5009601280028103291426a809a8063145c0d48525057d00460018a3d052a130c018400f82c61b92003ca49000e28f2006c003001a003c00885d080ff000c0b182950a8a016c10b850680f30bbc3ee807880f7000c0368759117d00560018451050e024400a81a88007000c5234061994a32e41d1806080f320242dc80a100ad01de308807880b328f42e7805880eb315c084402f8856142401740738fda1512037cdd50e421922036c163052a1ddc2f7405b8126016a022c045107d01a603c86550319019e65c870680cb17541ea40618c86) (q (ReplayFast.packedGroup 3 0x32e45248a3d18ae163428d82170a8a147400284ff000e00e46348075114e00245f040078c86338c03384531baa002c35985c30ff60b040068dbf1b0606fc01680071c9a20c40f680770022118c18c85d1002a017439e872100de35ac3a3865b00f100460038e4d0f9a360c71e802f1b7e291c0f680690e7616d402b809d041e1d1c037802b002a0b146b5400f80e208d400982db01021e2c2e881a102b20f1c12782410775001e0018453003610e40de827b006100160018039147e2924000803f148e00cc00287ab061e007c3a180070a06150c00c80430d8e1644029801d05f1002602780250da1001e0018a3d0076) (ReplayFast.packedGroup 1 0x291452080031492003400084530a2d00060018001042e292451e803b001a058c14a851b063a1474002840d08a600b40078003005e00ec6528001065e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000040000000100020000000080400200890000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000040000000100020000000080400200890000004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000040000000100020000000080400200890000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 84, 87, 91, 101, 114, 123, 157, 172, 206, 231, 234, 250] 0x4000480000040000000100020000000080400200890000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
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
