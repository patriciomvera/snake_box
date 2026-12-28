import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437869) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762744d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1161f7)) (.fork (leaf 0x114197) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x15a29416825)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678cb)) (.fork (leaf 0xee1bc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b724c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a433865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcd593242)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5b036)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d80a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5563234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1141d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x18620c21803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12781e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45282d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7)) (.fork (leaf 0x1422744d895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee19c2b847)) (.fork (leaf 0x1161a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4748b1)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12589a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10813f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1422741081d)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438861) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6d05a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1131c5)) (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11b806)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2b452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x19222424809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437831) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45582d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b432845) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdfdb824c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xce595242)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x17a2844e88d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbf57723a)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb224a)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6565234)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xce18c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2c45682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c32849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f1ed)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4d82302)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x122894)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee19c2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x12681c)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63bc758cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc8589310)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10c16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc024e)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x117197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdf5b736c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842f85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118629450))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2b45282d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3783f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x6604c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235469855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63b47586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc658523e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x87)) (.fork (leaf 0x17a2744d895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17a2b44682d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x15629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x122814)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1a433863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x72064)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102159) (leaf 0xdd5b3364)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f4768bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0xde19c23827) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe35bf37c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436831) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19231c62889)) (.fork (leaf 0xea19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x85)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c27847)) (.fork (leaf 0x1131a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de344678c7)) (.fork (leaf 0xee1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43a869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x15a2944682d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c841) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb2362)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb6d66234)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc758723e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b44682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x121892)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63d479873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722844c889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4d62234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021e42c839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19416825)) (.fork (leaf 0x15629c51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdedb624c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x19626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x120810)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c43786d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8e1918a5485ab0b5416781c885c30b841b6438189c2138c39f437d94ba1dec50189e486f30f041de81d086ef107428f43758aa2144a1b8c8fb06e10da61b38369039106a60d488cf06e323fc0ea436d85b207221b5c06703f50d7e55c878c869f154c289434d913e228c0e7433f8a260cf61b2836303910ce61028aa904010cde4448a548353295c46581a9119d0cae1aa835103910c86194832f03a10c6e7868f1c84db09b46a0431584da34fa189c26d1a790c3e1368d3a85fb09b469c422d845a314217cc22d189d0bd61168c4c85e308b462542ef845a3122118c23118850b2e1188c40859308c461f42c7846230f2162c231187509161228c248587091461142c1848a308215fc245183d0af61228c1c8577002c60a42b984ce2f1214fc26717850a661338bc0851b099c5df428b848e2e8a12ec25d17250a1612e8b9084c309845c2426984c22e0a121cb7504d2090c5b3428384d22d8a140ca4b108109fe52586c484fb292c30f403b949200ea13dc3f514b109e614f883514b509d6501860b0f1909ce1af81c884e3295426f82b5063909be346868f14d109b669a80011a6d098e49e893f039d094e5298305007e0c32124cb9b173a016e306805b14ad091660c81ed183508c661b8c3901d504466298c5502222932116cc45042e311a110cc07180a2a645ee40a7814e2fc2005c00b18022fc4112800b04ca099c6008221176a2f145ea800b04ce091c600822118062fa45f58bdd17a22f0c1368bb2844b2a545e4422197e22eac5448bac801709bc1168267178e09945dc8263175209745cc8253044a08c412282490442002c78d8f191651002e0058b36844308845a2424984922d3a122c24516b908c61188b6c844b08945be425384a62e2a116c26704ca091c12e826117b22f6c5e48bc5176a2edc5d68ba517262e141388243045a2d945b38b6116aa04745a9427196ea19bc5b8426f84ce09941238bed17de2f741358bd5178a2edc136cba317362a045ce426b97ba2a3c5e4426984d22d440f38b5284d308b45aa4267977607c45de4265848e098c5d3424784ca099c1238243045a2ddc5bc8b7116ca2d9c5b08b5502322d4a133c261170d099612e8b9484c7098c13082531711098e12e8b9684c32dfc0018b8084bb2e340f48b8e84a708941238b7a844b08c41128b6a846309141188b5a848b09241228b4c849309241298f191e2e2c9a129c00b166909261108b42848f08941218b68844b08c41128b58846309141188b4a848b09141238f171e2a2c92123c00b166509161108b40848708941168b56844b08c41128b48846308c41218f151e262c8a121c00b166108c61108b3e845b08945a3822d04623c447878b1e8463002c596422d84422cea112c225045a3c4c7888b20845b002c5974225967a08865248b3880172914595400980122b9c005421f80122b94005421d80122b8c005421b80122b84005421980122b5c005400780122af40054005800a29e40034217800a29dc00341f1800a29d40034003800a29cc0034001800229c400141ed800229bc00141e9800229b400141e7800229ac00141d59496291c53241d19492291453141cf948e292c53041c9948a292452f41c79482002a0e2ca3f0015070e51d800a838328a400541bf944a002a0deca23001506ee4e3800a8373271400541b7925e002a0dac857000d06ce42a8006835321440034195909e001a0c9c84d000d0616425800683072124003417f908e001a0bec829000505be413800282db2094001416b8db6001a0b4c6d9000d059e36b800682c31b4c003415d8da2001a0adc6cf000d0566366800682ab1b2c00341518d42000a0a7c62d000d05363138006829717dc00141498bea000a09bc5ef000d04d62f68006826717ac00341318bd2001a097c5e7000d04b62f280068257178c00341238b7a000a08fc5b9000504762db8002823316d40014117800e16cc0024107800e16c400240ff800e16bc00240fd800e16b400240fb800e16ac00240f9800e16a400240f78006169c00040f58006169400040f38006168c00040f18006168400040ef8006167c00040ed8006167400040e98012166400540dd8012165c00540d78b26002206ac56b0011033e2b480088187142400440bb8a06002205cc4ff001102de20c8008816b105c00440b3882a0022058c2cb000902be1648004815b0b1c00240ab85860012054c2bd0009027615d800481370ae40024097850a000204ac2830001024e1408000812309fc000408d84fa0002045c27b0001021e13c8000810b09c4004408381fa0012040c0f9000901fe07b800480fb03d4002407b81e6001203cc0f1000901de077800480eb02ec000407381720002038c0b7000101be05a800080db021c0024061810a001202fc08300090176040800480ab01fc002405380fa0012028c07b0009013e03c8004809b01dc002404b80ea0012024c0550001011e0298000808b01440004043809a0012020c04b000900fe02480048073011c0024037808a001201ac043000900a60208004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x297428d8ad50a2d147652e851d156e145a044c1f1011117ee28d8a5c8a27144c52e43838706295a2fcc001105517de4a98a5a843b0874516458d9106295210fc21f0b190f9e1f38a588beb07c431a45f3919a295a2f8c001050d09f6035827c8bdf233c52b4219843224c22f6c88d14a917ae4428a548bd3221c52a444d889a296a2f3c1ed01790e161c28a56870f0e1c52b438b8716295a1c4c38914ad179610b86de860b0c1452942cd800a0b3222ac45514b5112e2258a5a88a3114452d450b8436142a0a3c1471499178e0a08a4c827b04f45264145828a29322f0c1ed0d4509de00382768bb30c34529430b8616294a183c30714a5172e4aa8a5a8b93256452d45c7843e28f2192c32514a90c7618e8a548b8b279c52e45c193d629722dfc9e314b916de4a78a5a8b2b27b452e451593d22972160c9e514b90a6628a8a5c84c307a42fe422580121652047c2c1011e303c6028687180d023e2db829917e2089414c8bf10b6e023c1308be317960a342b78249050a09a42c8828316be29ec5b0422597ba2f841128260811f023c5e444679bfa119c6ff413f827e29322dec55d01ce091a213c427039116ee485891314d116462c88b7285330a645fc43f587ea3b822dcc3f51dbd16de14c8bfa849309245cf456f8ade2eba2c9c2db05be0b442c9898e8b6b26744d0839e8b673aec2788ebc8b63077455181e08b5f13ac26c8a668b5b36ac1988dac8b57336c3db8cdc8b5337f44808dfe8b4f1d8c0c781d50b4b00140e845a39a36096c68c45a199d233ac66d8cdd199e2aec663459f921a29a2184c30914a5167615a84868b37295c1bc8a57068e0fb41c5459993f627d45344597937212c44c7459393722952246ca5b053614ec226442391fa23e4534440b914222941bac37514b9102652d8297091a11421f4c55d03f50f561048202866b29641f483fd07cd0aee087823f04710a7e204840b0517186c338426b88462972133c3d51202295a132c7010e06073a123c4ef09d909160f385c084631bf437b81ce81a7034c526422d877e0eec53340a79b560cd46d6400b8b26165c116823104ba30d4122829f0516002c123826504ce30546028c1704d6029c5e48c070c922e72053cba3176e029c5e48c070cd62eb2053cbc517662f0c5eb8be9014e2ff2145c28b17a20aec1108be4853f0aec110829f17d22ffc0058c168b2f044462f459398e2318a161c11118b90976161859305322ffc12e829f17d5164e609829917f22fc46088c071536301214cc25d17ce2f94135826184862f3212ec24305162f4a121c2990b26165c12e82610b22090a2cbc2491741164e2b78bb08b232dc42ef8b6e8b1f349c0038d288b13358c0028d648b0b294c6b88d7305be296227bce39081e38ea272ca53149a3ac42688eb287eb0fd476e84e51db50fd652d83f51dba13dc76d43f587ea29722bbcefd043e3bfa15ccf0500123c1a14fc28b17ae0ae42b7826517690a2e14f857704920a2a2bbc56f176515ce6ab82b71aa915be5d5806b175915b66d28db91b7636ac6d68d9f159636522b5ca5706920a3c1c5456983aa07c40e8456794ba27fc3ba89ea85cb0abc17282868acb20cc469455580020b5c14882868a9b265c58989908a97296c0da819512a5152645486010bf9151e52d8a55106625640c981b5110915163648543925a210a2a0c0eb00d61e740fd453d89ae14de31b8639039d0d0e1a18a528a633a3c24a8e908a5f06140bf85268a571d0c0ac813703a9149e52b8523162a2342291c8c914ad06460c88a6682b31cfc0ac87428a330d1419d81d08a232044360873e8a13294c26882528a0f294c0168345060d14162ae850300ef01dc03281d08a07037c24545019bfa37fc1e1891514ad13fe39f874301d6056413f44fd831e04f227dca5d13c62c544f5427386b609ca0edc06d00ba076a27cc991160a266227bc52b09eb139452d44f3901619c2054c3ad01520eca276c2b508f913a6526810f09820502273c935126e073a0aac15502c21d02272ca010a5e297226bc675029a135634081d4899b027c52c419b8332066c0e4409d813a0742262c3f304f6199a25eca8303bd12de10580cb03c112d607281fa8963216c42e81ce8877123424781d0887310ec21c81c8894f12dc25f8a66894727f4249449d94ae233c58788d0829b19d40a686708927232c52b449192a2296a245c20b040501de0fd820100ee122610681d088ef0dc41d784759222245c0ea447394b6123c066845088d70ad452a4469890e2a9c24042ad855a0f341d743db8aa60f6a1facedb1dba0fd45028a5688cf241c48281d488b714ec1c1431f863e2952229cc8f1949113e66d821119b91126576867a888f234c52b439f94260e7a222cec504363b1a1e1cdfd078637fa221cdcf1bc9110672382191c9110f6773843c87b30f64778443d87b23bba207c92b081e2952211c51d1566144a20cc67715d619e220bc40114a9105649585dd074d104e31b85fc882314b428c440d932a2c744c943ff9d1e124474843f59db614f476e43db833a147a1ecceeb043a3bb21dcc5dd07490eae3c58789039d0e6e456839a875328c452143a78ce22bdc33943a5901618ec338439f942e29a21cec7870f0a073a1cdc8ab039d0e663308af70cbd0e465088a1514d106a60d48a5686db29541918ac7063d) (ReplayFast.packedGroup 6 0x29542e989b90bd11cd6492861b0bba19c20b3c49102ce1722399c67b15ea19d2398c67f0c2619da397c52d053114fe30b826089eb14fc27a472d91362264534472b8e420eb214ec279053a295a394c9af133a2662393c1ff154a0802392c1bd14d11be6308867f0cf9036e10580db084d1bd637c86f5039d1c8e08581c88e4301ac03486708e3f20bc41d85f88e3b16342f481830a551c6e210841f039110de4a0843714b91c6603586708e2f07fc156820b03a11c56499854f04d5038e06280e30bcd1c4e06281010bcd1c4637d89b9131d1c3e106870d80ca07fa385c21706f11c262848a4c8e0f27fc1604705949a05dc381c02d02811bce5418388884f080c5458204884b109421346f1840607ec02781d0891b296c06884cb0536123456c844a8ddf0a3c2f846ed856617c2375ca5300561b92374c43508660722373c13d155604fa0b9c17302ee0742372ca530536132c18246db94ba27f449982c085db10c436d42eb85d60bb40e446e3927224ec0e746e192721b7e41f85f884f309e452946dd9c1638341e18df11ba6377236dc55d01ca11f236cce6b1d091b5e7358e7e861b396c717830c8dab380c70c46c78ae637ca347cdd91be5197e6ec8dec8c9b36c46e3464b9b0a366a2c7cd851b4116162c785848c93338467a463599c233ea319c577199518c665a8cca8c5f32d466842ef85de3292088c111190118b66338c808c57044463d462798ce31ea312c6231d2a197c73e462389ee197c74044f789ee188c3268e5c89ef13dc73646238c460c343258e308c47187c3248e1a8c3f187431a8e048c3b15cc3198dee8ae715cc3188dda8ae70bf43178dc885fb0b1c3168db2858f0a143158d9c850b15cc14282c705fa352a2b9c5731b0d0a162d382850c4e34322d3c5910c4a33da2c8c58b0c3e338a2c5c5770c3a33322bbc5770b2232da2bbc2ef0aee329a177c2c505de3242162c111058a31f2088c2bd022231a22b4c345112a227419d85688adf1d6c0c385a6882722b42ff81e90efa185c20944e59032188a222c9c10d8d00f62c5803c8487090c347426984862fd4134856f18190af612182bd09ca2fda1fac44507e919ae33583f48cdf111433746d38cd619ba368ce8d1d411b3e7458ea08d9b3a3474f46cb9d163a7a364ce631cf11b167318e768d87389418946bd9bf6384235ccdf91c211ade6fd8e0e8d6737e470746b19b9e379a356cdd11bc91aae6d38dbc8d4b36a46de46a39b5236fa350c2f51b2116262c48d9084db3404136469f9a0609b2314cd030c511a7666c8cec8d37335c676469999b233ba34bccad19811a566578cc28017002c64e46918016326a347cbf50579090e3478243179d1a3e5e58be285733bd415c42f99de60ae2165cef51df10b0e7798ef8811f023c6424283811e320a005c08f0016321a12ec28318d5023e34782c305f20b2c047825d18651a3e1418c6e8d1b0a0c63642b99dee0ae21eccee907b10fd676c83f48cdf3b5c1fa45b99daa16e2336ced30b71111675784448cd73ab422245459d561512334cea90a890c5675383148cc73a9418a465f9cd213de3268e58862738dc189430f9c6a0c3a220ce33088213dc72044418882393a326c64b0c9a38b427b8e3c8c9b1104725464b9c2e192670086359bd618ce6eb86319b8a18be6d7862d9b3218ae2b98d8285eb354417a45899aa60bd2178cd4f05e10b266a682c88b0b3524163457385fa16142c48d470ae635622c4c5891acd16162c28d7484db345413646299a2e09b215fcd13057d168e68882be851b343c146458f9a160a1217ec62705fa163c68485a31a39163e2c78d2a8c4f33cc312ccdf0c3f332430eccb30b23328c2bbcc8d05df31e4162c11118c90af66058268822315bc08882ef058a30ac60482bc8223044462b456f97e613965e58bde84932d84124431b96be092215cc31b057215dc78142b985723c2a18dc31b09ca15dc78044e585723c22222c4451d86139475c4445888a3b322a2c5451d82139475b4545888a3b2a18ac3151d7e139475a4315888a3b22189c31309ee3912189c4411ca50c3e18784f71c850c3e2208e50861b0c3427b8e3e861b110472642f585ea0c342b98d60861b16246b742f58b0a35f2178c2f105ea15cc6af42f58b1235b2178c5851af50b2616482f10ae63572178c5891ad50b262c28d78858f0b1c16485731ab50b262c48d68858f16146bb426d84da0b1c2d18d24858f163c69942bf862a0afc2d18d22857f163c698428d86260a342d18d20851b163c6974285861e0a142d18d1e850b163c696428385060bd40478c2f05910a0e0888c5a84d309a417882c7057e30b2134c11118b10926146856f04920a1413482830b210a1e49d86af0ef6178204ec00114a60c34129809d050d09fe07582b704fe1514140433f94ba153c19f460f847e03440ef459f9bfa37fc280859e8c1b295c303890b119d159652b89090ac916762a7859c85cb15344cb84f114a9031e00082e4817b07b421080c7017915260f48548897b082c06584bd096d13f6526802d09f911ae4dd89b908d6121a245c0db09150ea60008291083e0a1a08ac1ed022a038c05e400980120ea2304c1e90825181660386871809180e1d98ac9076917f61db8a870761050e3318af10cd105065268141153a050a28dc817001226f44948a428a2f))) (q (ReplayFast.packedGroup 6 0x772029c05300be0772475c8090fcd20767328e6f1d121b4436983d9103a10f43368829905219a2473ca090b8d0d0e6d583431b5917e627388310bf123966d58acb1b591b5636a830c83b702b40ed81d091c7297414c8ad30bf523562ee85e88b03160452c48d3949a051c53e814491a3042408681c8919f08c44c742df85be294a466c0ad03a1232e0ec805503bd23266678ce4918f0284175474f90c61d3a2b6c56d104d002640b80088913082c24448c586a6230e296851e918326c44db84228a2f29742a8819d0a2d0d661ac88bf851e0b3c3e848bd892e299a3e2c55d0969063666d87c519b906260c4818d14cd22ee4318e7291730a540e84387957e0e1a45bc60703a9121627084848b6f034c2db48b58f0628644f7429d853a294a459c0c5149922c6407800303a122be00183cd03a1056e0ad8744914b080c54281fe911b06240c6822c891f096c403806903f5115e06c810b0bcd0336066848f08ad222e02c83868de736546db8d810c9515ae6448c8b030e063c0e8434986920a3c379856a89ab19fc26a407b827e01ec2f148898cea2bcc33c407d83b201f40ee488794a60a542ec48858bba19d2060c0c101b2179a441c34905661bba440c0b103a121fe31e8664852f0a5c225487d949a034443dc02b021a04fa438c5290f8d21be2bf86da90db085c0ea486b94ae280c3fa47ef94ae1fbc2f9474986363a2436888290e911f2e18d881f104236ec6e68db50f951d4618d881f10421d423bbc31b0eed21a618d87488cd70c6c3354623903e208412487530b66188a361c81f0d850c36410881f0619198e18d866289ef16cc410881f04921d4c27b8e848883207c220468d8b661a322c2c7530b090a162d9875304920a146d042c98ea60b222c8c5b30492164467d42f18ea60bc2350c7530d4109762d9825c822309242d98110811f16cc047457384921d4c2d985731bd90b1e2d9875304920b1a319c5b3049218ca2c5c5b30492162a30ec2490ea616cc30e42fd849216cc3a982fd1b8d18ae12485b30c55169e2d982490b4d219e12485b30b2233d2177c5b304920bba162c5b304920b1215ec5b304920af2110c5b3049208822bbc5b3049215dc668469780161a5a34ac00b0d291b1e2d9875304921b1a369c31b0da50fd618d83f48cdf0c6c337454586361512334c31b0cd11b2641086c88d8b2084362430f903e0c3a189c81f1c4e0c4a432c8211cbd218e4108e6090bf18fc320826290b303942f34857839209cc42ac2b30759214e3f6862890a304fc01c8144909f039c101484d952e08e2425c6390dfa0912424c6ff0b2d211e3bc8255152e08e2421c44f19d121064ce89a114d11f2607e85cf09ad1f163e487c503a918a640586fb0fcd162645388a9039d15a66d585691b59080612d881104010f1e1e383cf14cd0afe3a9881f10420c6c663844f0c62339431a8cff057e18a417885891b1a1aac6d184431b721acc6e686c31bc21b146fa86cb1c161b4c71083d9061e2074730843d1ce619b47438e9b0cd120ee16b82dd039120e652e8783143216fa39cca55137204b439c4837946a1c4241acc070d0e3012417c63d179120b652b8dd50786090a141c6e30506073a415c255047120a674e8e7b1d050dfe747880f1d210aae19082ab064909e613c837f00b6124a413cd9714aa36e46dd85ad1b3e20966bf8d88903736d46db85ad1afe192a348c3d90cda10f440e428394b627f44188490801716cc348828318ea208c40d800a85070a0c00548238f563182410ce55086e395a2d9cc2701a630a218dc5b314aa3af44dc4249949a294c18d803104911d4e3a98a52903f38ac1fc8e28903b3bec15c481b84ba023a40cc10f102b137c2594813856a137c23e480f92d625a40ea47ff80d6186c1d8411d856a10041db4119823a046433847fd94ba28643b647fb8d061a1453447f78cfe184433d47f594ae09e430584928fdf2bc422347eb83aa174426b47e394aa26e42ee82310e391f8633f86110ced1f7627084b28c1318543044793942e1e4a3edc40114aa26e43b547d785261f423eaca55137217742c646a7839e08c435d86a68fa30ac42f843f98fa20fe452947d1923a295a3e6c61b074d1a2e2a7851e8d131a2c3448a688f97372c3a8cde31bea1d42271c4e30bd10cce19981d08f8f154428f47c3942a1e4a3e0c06b03f514d616e82d7035913267418e9684d3132429a821e848737746f88e068443090c11082688f7f0b7416b878e8f7b36d43ddcd891b3d1ede30a81ce8f5f262c4c282c08f5b3a3c4b58e908f5732240bd8c8a8f5337f41e98dfe8d4f098c35347a79cde3a0a3d2c2c305f11e8e644876319151e666588cb8824b097463f8c93192a322431381250c0a0c6c12144759bfa11d46ff4793936a00220a7c447029e124a3c8c2b308f90ba617482e3039106b60d581ad03911e3e0cf81a103911dfe644875b19151dde73d83ff0d963a1c74d87488edb145458e85c48ea31af436e86c31c421b1418787508ecf1ebc3b3476b94aa103c2ee85e88ed317840e74469856611a2353c1cf0d4e17823b3c7b514d11d566fa8e0a825b03f407c812d0a551d4e6a1829d1a891d463658e610e921d3e739874d9d0e3a6a133c26703a11d26369866907b219b4161843d05f11d1e3d981d48e7732e4667473994aa174c4dc83368e6f) (q (ReplayFast.packedGroup 6 0x1f5217ec63b124a1cc43f542c7948e26fc41782c70c9a293c17e4691949619bc3484081949a032c469808103bd203e4f181f1101d17de04c8a588b6f034c2fb8b190b6d29962ee814d0e39298e2ee89b90e85298631a828c94bf03ac39f4a51938a264206cc6e90a3d01060308041119902fe06c80bf0bcd293e6ca88e51b2d292e771855f1dc91a565238cab0d29168666a85a094931bd440587e680c701ac031867a948f327c0d28ca09087331c6698842945b026452c427b94a6295c1f3827b1459115622a8aa308a113f627e8488948b161c2bf85948e4722ec743411382261c8a521c4bd1479290632584278c921612018c0311499020e03c8083084d28fe32f86d4947b12240e8805903c10ed61da8a8b076d1c362a9870c9477336c1098cdc919332c42278cb9119128e64178bf1106a0b12102c48904090af641782bc946f32ec66789d6841f01a41074a33925a368a516c60b0a4528ae0e48a2980ce0eb215ec83505791c0652c8a9707cd178638085e08923034c06884908ccf199c3328031049a04fa4bac3eb12e921b61e6891110d914666d585191b59289e1468ce519f128966d588bd1b5901c603881fa94470eb456683ae940f281c2df4a1d905a11024d7c2570707065c4264297949a08fc52d80d10c1e21440a288cb010210ec14b81d080bb0e0c02e838a8b471afc3ad8740817b039405e428d90c60a32136c8630d3233541368ce90d4233f435585a3088624b43598da30d8636e43658dcd135e21a22c2c8630b09286e43185a28d3f218c34f4a0f90c609b2163c863058d0bf643182fc9417296c29d80d108962b642264a09868e0eb41d884030459281e5848594940b27c43fd4a018aba01941d8486d90da07424e2c9c514a527ee37d880b0e85138e26f84e2854b0a942f849f9937208c44cd49f5945e28c43fd49ed8d7617840b0874a8e6b027c31e8734919f0ad42ce807908f901264dc88ce808b011402483ac80a30edc02883ac8e9f153c2af85c085d709cc0e482eb0dd91ab66c48da50ada1a8c6e686ad1bc21acc6fa86c31c161b2c4a0874f10d115b66d2856c93d7034411f878f00ae07624f4c63b0fda1f9a49bc0f701e617744d24907926e241a3cccce90b4216ac3cc49e78a52153c1ae81a30a3d279627a89ff03b1278e24c849b03a127762ee880b02b122766d5889d1b59275e2278ce493a7399473748b1893622c239ac8110e69130e292821e8667130c52940a79b5636b40538332835306a452b48b1893222c24e7c079090d22de30b8670835322dc0d4497b94ae23ec4bd420f84ae07ea104c20f0412299a4e6c015001e0cf2452c20b01be22924e5c77b0efa073a4e4c4f1093e265a4e3c32114a527162688a4c938701a420283ac90c7341c1268d04811f218c04789c118fd023e0478c96938332246458aaf18e926fe6e189811b8126f637187688a1b13d428685c0937706642188858936f00d40148146936b24cc52d42a7854e17c2321c2b7056216320bcc6430c8a073a0bac17902ea299a4d9c933075627ba130c60104c1014e0e8848900b2014c02f804b0111091e12384ef056a2b6423f49af9bc23a6c6fa8e871c16250445d49ad94b20d1c200896c8f57318c3168a4d192632543d58c750c4d26ae12d85dd0e8526a62f789a784f6294a4b6ca5905a225b20c3ca4d0196061c0a249a584621cfa4d1ca3504ca202431d87e6933f381c70485a91bd2197a4abc9570489261640186830cf526061b08a5892f720cc3f7497587e2299a4b6c3ed07cd25ae2c485f892c3181c33f866692bb10bc218890a92b724943e6495983be2a0c0f0438994ae0e24541838a92af00c45294955952208e234ec9fd12a11a6634e869919b633746698cc715751c9652d89ff0921071e0e387248a2f13d44fe851692a7003c00a8273055e10041d6495194ba0b0458585948d93190c32282628d8b2fc441782208073296c2288145027e00e421d431386261b22164c3130d890a3614682c890c7023c64c46c990c61b2217ac8631ce90bc6178875305ea364a4a7c2f11b1d24b61788d8c861f388c187490b8142242a3aec3c314ae11d43b0875d0b3d13c62788a55137d09361268a4c9257139c4964923802624aa2fcc0f50bf10a0e1418a5a90a718ec4294125905e16cc0924715886e1c52441c40114b11f5e17183510fad00264db800890df161c4374457817e115a2b0ca190ac2213a3e4c0fb0f9120064dc8a55056a13c423e476b88021daa370c63b10021a0c33a410191561b82071c10101c50d66219835885b30b642178882917b225428c889d10d91f0e7478e910a6222f21fbc9230f8509a61fb82688aab107c1ad82b30aa90a8614e8a45054118b6346862c92970d1c20082b50769251650c851492833884187437d94ba24fc1be49318bba1cfa497c0a30dd108ee120823b14cd24b60e782310d821dc4483492b8dd21f42489c91314b9247649989fd0b29244e4508a030eea1ff2485c0a30391242652c84070af20f9a483c6af0bc1212e2ea884a920b295448287d48edb1db452e4905907e1f8a2e3ca0b0b8d10ae0d787c6885310a421581c89207170c12246c38d861b12480cd811b11077616282ef08a61eac63a404b8096013c0ee48659c0e11064328e1d088123e64728db491ef258474848ed874637a202fc05d00da) (ReplayFast.packedGroup 6 0x2b566c58d9e95a7020c440486d922e21b2567c607122e1272566ca37155d297e1a387008b63016c2d8475194be07fa312cd951b4637a46318a4d14a636046c4856d1b3e2a1435886250ea22a2c560cdab1b5a1bcc19d889515722b02565ccf11c2a2964751858710de2acc4e58a8b19621bcc55dc631084d16ce3528de918c629345298d81101e0fb46c48dd31b4a16cc22187510b1e37f46ff8a9d0b0a244455c8aba959336d45458ddc958f365c52a8e1514a636044d685ad1ba609b240dc81b15152b16248813e958715ac560cabb0b092afe2e78740957b293411f810311a50c8e52a82a906520c8a55bca8b146e2ada55dcaa70c912ae66448c8b0ad607c43ad426d98c609740478a89057a1eac5438cbf0b4233f450d892d1b461a5434c8a0f0d421aac2218de9149a09b43a887a9153a367c2b58d890aee289a55bcaaf0bd921f6526823f10f921ee43d8a4c956b00ac09f4ab39bd2378c5524ab193fa27ba557ccf905190b360e88321059922061db805111012ab6529802d065e0c22553cbdd17e220d43194aa59bea1af436e86c31547250436588bb1d0e3a6c348c6690d21203e4078a528077177c01d45f1855e17c2546c051064129f612584c2933f17b4545480f8bb229f418545a78b4e16123a6c6cb1176188e3a686228073293452d80d10071123e747880f1d2107f612d8807091e2ac403481fc8ea7377c6f8899f0ea6381a482c179039e175c12240c7818e072245bc5ad1afd02ce52a80b30bba249445b46738c9619321f9ca5307e60c1231bccdb042a33722f3ca550bba2bdc49285e70c6e24122f3c6130ce5011e0238a4c8493092430e8de90b521b52064c0c90bcd20864f9876c8fc736ac3968dac8f7b0eac314445588aa296a1a7c35d069d12b63c084ac8f670d7452c4047808e29623d8c0eb03f51b7e2078a550462177440884150a22184425887e2825f04bc33246198faa060c26b45ed9b2e29545298d810b5a1ef20b7c16f0fa9176e37b86c1120d12be3ad8740895b186413044ab881e101454a44a986e2181c24e449f8bb609121c0c8310dbd0bae2a28690838f24840e34047893e17b452d8a8d008e0bac051898113fa12a425784ab09e2137c52a85dd0702260451a822f0df6202c36d882106790e061ae87af0f62067c40f82bb01d6096c1c0449f8952127c25684af09561f72175c04706ba2972059c7b314a9011e25480b3008e028c0cf82ea81672a342f68a5b095612a4552893313fa02cc5518aa69043208439f40b3895a12a405986ed155502ce553855f0bda296c25584af095a12a455289fd09ba134c546849f0df61bf437b823d0b121ebc28f85250a4202ca555c0a30f1d2a9e25584af0952137c52a84e109e2177405080a3154e028c05085dd10161cfc075881f05d52a9e15d825b0e7e03ac40f82ea954b29742a7826a9547262c37e86f70b1227ba550c1cb10a11ab61fa85b90d592a7e3d481d1153b37f41e68dfe9537069c40f4a9998c6077240dcd9714aa362c6cf881a952b1f843f54a9381fa1faa457cdfd1bfe1ea445784748c1318043044a91906613520d4c97b03512a3e1e981d0951b12a405080a305d6069425484af018a21622a5c0d314b627f449988330a9616dc525c193066d1d6e3ad876303a9056e0b4815a905f29544178151126d26ee06289ba948f20c43f749d3906204022b1c5630aa216524dfc80b05f9260e126808092af041c07f84d50cf62bb43f0490389aa1f242e7889395ea19ea434c81f0391218e2e682651206073a417ca55124a177433881490f6712c43d9482181d6207e06285e682670d74135412b825604cc3a1472f94ba0d4c39745ed8bda296240ec98313120b02226c0d108991ece52a85dd124a053448247b18146028425482ea8bdb028c05084a90bda067c17545ed81a212a425788590146028425482ea847b08f41278238866f295419b8aed0bd91e9611e825104711dce3b986088eef22540ea47678daa09243a9c3c31ba51d263d987b10ece224c0ea46ad87b210f43d2461f8bb6255a063c33d018d02ee336843c8167296452980b312ea1762059ca59017625d453380b307cd113627a89fd089916ce4df8a4b0d590c3652582f50e921ddc4e941dd948e20bc0ee4249937e20bc5238863061a1d4c12485b30c3e3862136c9bf149609b23e5ca4b10390afe4df8a4b057d1d464df8a4b0f95189652587508c47292c434431b948e20bc4df88630c450c564df8a47105e218c18d85b31042207c3a982490c4a0c5227bc9bf148e20bc43184f68c9b26fc3264285948e20bc43182848b2320bc52385908d6326fc3584443937e110a088c82f022115ce4df882f148e218c2b94633905e291c319458b905e291c2c5461d937e291c41788630c3918ae417862a8b4f20bc52385a690cf20bc523886685df20bc52382ee858b20bc1624221905e0882229ca4708a515de523882f0aed1a5e52386968017291c0058cad19851b1e4df8a47105e218c36343d994960f6221eca4b08792a2e4df8dca9513291c6554a87948e32a2542c9bf1b9929fe52c897514ce0fec1f3445188a229fc01c4a8189ea14a41604a7f88ca1c3a53dc031027d29e60ba827694ef08f413b4a7589aa29ce224867694e3295449285d70b1929be1ef830494db202c2ea89a48e8f1ec43a34a6b924a)))) (q (q (ReplayFast.packedGroup 6 0xfcc52e8ecf14b21b6c34e807300021e243c584b11b2e3604631825d011e1a545448a4d05be00bc5ee82bd0f562a1c65f869910861a7c3508a5314aa16b43558cc70ef2232467f8a1b125a368c6dc8a850d62100415a8e15089e32c42ae81a5106a3a8c0918471041e293422c823f1d1e39ec5598e6501a202f409f802b14550b3608681091455048e20082df14a629345848af7005629bc18440738f121e2c2588d971b02318c12e808f0d2a2a2452682df005e2f7415e87ab150e32fc34c88430d3e1a845298a550b5a1aac6638779119233fc50d892d1b4636e454286b109de202c37d8e15089e32c42ae81a50c7620d42788ea30756079c08f812314da05643a180eb1cf61c3c11f820f149a2ab420082b514a60b3421d845900e63a3c5158ab30aaa399221dc48113c610ec7488e6515650b365268aad080213ac26c82b514a62c240c3845903a20c8474782cd000a203c55983c509aa0fc426285b11cc9083e54585ed051a18d4318820f15d516c610485b08897296c0688a5d05822a04226845908950a5e0cb8a4d14b603442308451052e10dc54047158db6296c52e878115f6098c22682c08cdb0f4c4364449952a135422445718ae20fc453e43f3829208cc52983f314b229340d18af706ba28a2184ca4d05be0ad411f830887e719b452c430994a629342008a2b00a20c22017ca53005e0fca336c433086a242a184c02b061201ec19044fd8292294c52684f109fa29741e686fa89cf099427389968c1f153c0e4833d10a913f60a484f1149a294c37d8a5906ba15fc38a443f80862332210cc93150d05260a4809914b10c664c98b19131d05265298a4d14b20524086810904e60c6451443cd938a132c4da8996863329340a4810909e2220c52c8a53160e11bc23884591d1e39ec2108d8119e2318c12e808f15122f7415e87ab150e32fc5268109021a09cc2ae89c317e220d40ee8cbb0b4233f450d892d0dfe10dc4cb89c5131e217442d810314ba385463a8ecf032e113c34a8699141e1a8411f8a531d461b6c34e89fd1396331c65888c90c6233e4324828d0b0a36242c7856d1b4a2a1435186b106322a2c5598e6501a2155438d843f129a019c4f5860f0fde07ec1d883cd09fa26aa210ca5b0aaa242a18cc8f9158105265298a4d14b2065c0a48af7014609cc5144149949a08fc278888314b226bc0cb884d04aa385463a825b14a62c1c767844f1d4610dc22c8e8f1cf6052405183190d3a296c0688afa863339ec22c8e8f08e236046788c6304ba023c5448bdd057a1eac5438cbf149a08fc4d78bf1106a077465d85a119fa286c4968197109a095463a824f01ae157422786950d32283c3508de9198e1c3c51b8cf9051a36242b68da5150a1a8c358871708420314732885115662a2c18c8ad1068e374c6f08df50d7a1b0c36586d307b20b2c15c843d0cda19a474d8e87117625047058dfd071e37fa38bcd8119e2318c12e808f0d2a2a245ee82bd0f562a1c65f8699141e1a84526823f135e2fc441a81dd1976168467e8a1b125a331c51b8cf9051a36246d286a30ada2a14358855d032e11c43878e7b08b23a3c426825518ea093c06b844f14a609cc18c8a8b156639942aa890a871f0e3c38b431994a62b2c6c08a5318c6293426c831711ca0c6408e880f1b6a25d42c783cb15852b2e6ca8d9f158105266c08cf118c609740478a8917ba0af43d58a87197e2fc4526883503ba32ec2d08cfd143624b42ee8e151d9e297434a8699141e1a845298ea3138a132c4cc899714b6399442d885d0dee1b6c34e82310a6e272c66381490ce232c4464887310c218c467c8d951b5a19241468da30d4a16146c48db90c4a163c54286b115952c1e5268a5906ba2bd40848a290866242a57ac35d032e028405186e915ee28a255bc433121528a6050890b124720ec37648839d4629544418e7b12463b3c5838a5914aa294c168855d056a2934514810d02122bd413983ad00ce2c2c55b4a2994aa294c16881970aba0ad452680a316122adc73280bd0e3609cc5144b0d821202f2515c27314552c2e38d8e649613157457b8af4956f065c70a8a5314aa16b46c08cf118c60974047869515122f7415e87ab150e32fc34c8a0f0d42365c355884319fa286c4968da31b722a14358855d198e29342388459041e2ada583c92314aa220c15a8a53149a1a7452d80d1099621f42308afb08aa11cc2328b0702122c0c52c4b0794b6293452984cb10fa295415a823f007201445808a589607294c1688273155a2202580c55504e62bfe3c7881e95f710dc22c895109ea112a230c46d08c2115234eca5d12661a72491c54f14aa220c15a8a4d15f604240868a53008a0b5238ac9c50996265c38a8a5a85ab0b544914afb8346153c52a8883056a2934529836514b20b4405186e915ee248a57cc8af0da92ade7478bf1156620d40ee8ab695ef031442c4af5856a09cc3e88a2a95e715bc645436586ca28a2103c065040d248e19e892303912bc66da8a8a85bf0b7c52c4aef9bfa37fc54f83d1079206223c0c7810c111d3670586c312821d32575cbf103b92ba6526890b018a2af2573c453197502a6054848895cb202c4984ae388a618c24abcdfd1bfe1ea443646118c22255a570c66315b716e421e4a419482193256cca250c992b066318a4d158236d256bc841132d) (q (ReplayFast.packedGroup 6 0x18ba231c633089e1922230c35312d9115674d8e9708a319a433186ac889b22ec7378e871d063a6c74b866906d5112e136868e887b150439f443b8f562a1a20bcdb71515105619d8ce487e7033c53342ad855a2a3a140c2b705010f2e4d68dd2878b3224645856b03160f141e585ae87cb185436f43dd856a2a321e8c321101d04ce40881328793204420a43c78bfa0edc3ff840f074d0e762e7867a86d70fd433183d90b720b2c21e82b8867716ac6634297852e1612121cbdd18c629345f8883503b9085612184408427336c66e818d042a084c2d2431785ea3a1a186c09f14b10c266d588991b590b3644a833b0b0a2ae414bcae30c9109b66c08a5314aa365c2d68672844f36ac6d6889d0eed083e2e88888825f04bc33041c385a229520dcca8b11ca1bca0dbc57f13cd06d66cf8af08337113c672415782e605d41fd805082671b0449b41279bfa37fc1e483d114cd049652e854f026504560da8a4a81af10d4219890a817324f41ce860904c500be52684cb10f500ae015802f146a297452c854f0b020d741358433086a242c52c402f8056294c6318a4d005e02e4084810318ea049452680b90212294c06b8a59024e052206bca4d005e02e40848a590056161c52981b702061bfc67884f11d4605247678a5d086e204452c8a530142026406b8a5b1cca20d44fe81150bba1cfc3cf87950b89049652c81b70b0e2fc441a8125150e055c526810914b2294c0a48a4d021a296405086e882af3b3c0a48d8119e2331c631825d011e2a2465f884319fa286c4968c751d462fc452c844f14a6318c52680a10132035c5ee8e6503ba2b340ab41559c1637744a08df106262194186412794b210cc485412399fa286a05cca4d19e200ac6c08a5318c609740478a891d4629642c3812317ba0af43d58a87197e049c05c8196824f331c421819715ea33f47678a1b125a066c7328555017a242a06bc87d0e3502e65298a59149a049c0158a590b0e293411f823902ca294c52c802b0b0e02e452e8a4d047e0284051871b14b627f47328e7b08b23a3c236846f02462f7415e87ab150e318c41a895517e2077465d823904b618f45178a311d9e38546788d8109e23a8c63a8115089e07cc2ee87f701ae10544c2885714460eb40628dd307ca0f7c469880f062e36541368dad112a1cb4224875b0f721afc0aa89650bc9049e0a48af681af1e5c3d0876c8173293457a4039949a2bbc3818a9e805f293452984cb1cca33c40158d8118c609740478a891d4600bc7678a590b0e049c015802f14ba29642c38ecf149a294c2658e65138a33c42788ea300721bfc0848103081a28b441a80d7013e04540a44039832e13c40178a5d138a00e42068a53005629642c381231d9e29342658e65047e33c44aa80a3017220d452682df14b213c475180d714aa100408a8b08824f331c227809f0d8a1eac5438cbf108633f450d892d0336049c0848103191231d43138a2d08a628dc41a8cf9051a055c0a441b7813e29620cdca4d032e296404f86c50f562a1c5f8844f047e33c45298c63024608e45ee8255106a077463a8a3719f20a340ab8af70291055e6c08c6304ba023c34a869b141e1a846c48da50d461b143d58a87149a2fc45ee81dd1976385452c8a5308b23a3c73d8ac70c4a16b416883170b65045663a8bdd057a1eac5438c63149a2fc40ee8cbb08b23a3c73d8ac7089d035e42d885d0bba0e742888609096100e6529802b005e29642c38ecf09e23a8c4c380d70072067c0a4403994a629645268149018a207c23c847b08ca39ec74781150071052605182731451048e04c8a5881af00ac52c858714a6035c05c81a50c12055c118800115d1035e73d84591d1e11b4237802b130e00bc52c85871d9e13c47518039034a067c30482310002242a05cca4d047e08e412a4039902231d441a8e1514b2293452984cb1cca133c05c823f19e2318c4aa823901322fc4362863d01ae2f740ee87ab150e32ec22781f3047a2b1c2ee87f700720f843b583e307ba0ec440783c7117900e605c8a53149a133c5048dd3099639946c083ad075e0f941ef83c7101e0c5c45e8d951b5a09b2017ca4d14a600e40868109067a29640178a28807329345298af514b100be55b8a588057294c52c812314b6155427e802f07e629740a484f10056052437d402b931e264c21b893f127a1b240158a5d0f0620243f381c314b62934226876d047e1154232846301a2118450584f103361e043f48039020629b42ea884b0f361d0c32e86550cb606e42f7867d036e0e7a01cca5b10fa29340688a7b00722c04482841700a100ae22a846508c2296c526823f0056293443e878f11a2089c1b5419b94ba1e0c38a4123805e0fcc0a484f10db61f7c18c40739d1e278c748402f949a13f452c83f314ba0524529802f14b61554039812309fa00bc526814907e629640398a5314b6155423082b508020b3420082b514a6296c2aa8a4d01a211840cd81a5017a28ac11f8ab48337293411f8853052d048e52a885b10ba0eac225823f086e098c0f488d10057293452d80d108c204fc228802b033501ce5298a5b0aaa03442308a5d0f062bec38a847308aa079c42e846308ca29543c784011606042440f402f949a13f452c814907e63b3c52e86db0d3a15743c587890962295415a840100e60004166814909fa) (ReplayFast.packedGroup 6 0x21c23bbc265120910563bb8a5285df0bbc20a49458fda260a43ac2ef128912a62548a568e2b21d438a40ed81e203b237ac7790de90aa61548a548e5f1cbc52e43f387e629723e8c7d114b911862308a588edf20243b749c3921629621e6c4c1079926ae21a81b110b1228e52e85c1162e0b02167c2cf135519062198640895b228c256426784ce37f24ddca5307da1baa4dac1af0479235646a8a548037006c00b856a8dcf008400e856a875f15741d743bd94ae0a541de83888ccb1a0c3324037864a00dc18e44a38dce2932116c29d051e128c52b4075845a0e22038c07500e10f761ee8a54936727dc50243dd87ba0ad419249af95322932491c92314b90a9614482a4911701ac1d346f5946a214a0a3c6bb0d521bd201fc03f028d0bae74b8ecf05d5121e1d386130a55120e2438aa90905203640683f684cf37fc3d482668bb3295441e85eb112a1762322c4d503aa184c33c44f38baa1914279438593060e12443c031060d1dde52b8295110e02b41c4457599620b1a08dc11b0b0625743ee453385ce295210fc575043d0f5e20d858305ce1dda149ca570a660f5c445409d90ba29c2048c2930122027248ec91d14b910fe02e843f0715247648e8b1b10711a46767869093570ac41d4427194aa10041384993946a18a20c2c185036617aa4b5cdf70d7a1b0c36586d3059602ec3348e9b1d0e22ec4a083c31c15256e27a852d0b8112f60cb823f0979255604f8a58929b273c23e49498af62962153c289054d251620a8aae8a3b1b2c187438d9c1211021c2c70503a1015602a8384870f29742a786e90a39018602c805f07190136030804d07650e1652b806d070e0e123ccccb9108633543cc438580da01541c249058962241247cc401056a01422bbc2d114a5105615e868d18fe108465d8577082a114a146c58b051917d666385f48ad715ac52645998b3223e249bccb1198e113c55d46919cf61a42229c2bd0d1a31fc210862708a6066c658858b089e298249ac4c110311dde25d88188993151426487771d31044e08984c109651b8e52e89fd0dc50fa607383e88dc71b8c160456194ba0b042ca81a50ac1248e1d582c0913b0d6c44e42a986520aa20c0c18102e10aa61548324823301ac08c44a98f5a12a41bf491d94ba1e0c4a2448581ce121218fc033063d173e6c4856d1b4a1a9c3518df50d621af42e74903923a2972193c1d1064200cc19344c99cf60ffc26448f9843a29a20d3c1a701c5233e2a788ce91ef122442748e791ee3a3a409c54f102523962a880e703f5213e2a8884e889b2024145430f9bd2161436e8441061e1132471cce50d35233649181c8917b277c4ec898e8ecf36e435844558db211522d5c4270b561d4a2b9c5730ecd2246526823f112122c63fd8418913f18f4224489d85c617c2448c0d102891d264488748913329643e884351215224e3fd867a907f03ac2574737907e19220daca551b2e16b40da464185c61902165c2cb057104de52a87370ba604da441c553067a147a43bc7630e8121b60d880bc86770674462428d94c20cec1464867813e29622c8c0fb0b21218e703830e8ed309541c146658fd2199221cc94f1b45031e21c80c68deb1bd43b4410b821626ea3acc52d06960f6a09bc1370e89104627a89fd11c50fce0d18410816f02dc1f9429989ea27f414c42c385860be2166cd8114a62bc420b8dab1b5a0b3432543658aa60d92208c34b082104ae09581d4835316440d447578eae1d64534482b82560e72397c72f15be20aa1c0c935070121561108626908f36e4353436786ce242a3e8c35d0fa120b61b4837490570d4c20847ff8cbe1b543c0ce711d063a7433483f505861e0417c471590b612c443b87148ff3040c41541559b4636e435886b302a91f5e52c80d7149a296438b814914a50f5612783d48edf1dbc4f447d18a9e144a3e5caf1082e2274325818d084d1ef62ee881112b51ee6081858082ab367c3538af11bea05523d5ce711d063a7433483f505960ae43c0cadb0cc63a5c74c83ff0eef399436b47738d5a2a920cdccb1197218bc0cd47719bee382a0c5cc890316322a1b5ce9706d51d4e658858b084e113a31fc06b077112b631f84ac8e5b2bcc64447178212066238ac6c113491c0e74788b11d211bce644875b19151a4617a87cb1d0e0ffc74d86d10d211b7e54d890a8c830d9c3e840ed8c8203b4431469f81e203dc4b542f18d3e0bc2364ca0f05e11a8634f86a08d8b283c35042cb87b20b2a161c3d905851ac654286b08d5b2a146f146a7950a3782047c08f15111a6e67f8a1a8d2b3254543467d946a1ef232dca35136519564e586a68333066457b4381913e0e02324ca6b14a913462688a7a836f10740db45f981e217e231ac25513550d261a48a568c67069442345c78ff2171a2b8c4cf0ae1176e3b885da8bff17fc3b945b78b6e296a22bc9c51391107e20f87d6886310c422b45858ea620b2231c4630b091896220868f1c0d188e40482fc8bfb246c47345f590ce16122f7cda31b7117b602c80888b9f1b0c7058aa28b8f246c2e3404f83f6013c10145b999ca298220ac415146d16ce4a689490fdd16c640580b28b2303f4481428d8b220a321c1c23f07050f2e6ef83cb0d1d16966fb83cb1bb9160611f81a3047113f630985f4898b135444984d688f71b2c311447388a6))) (q (ReplayFast.packedGroup 6 0x29e24480330301016605b8a5d086e28d401884f51146294c3c487d90fca020443f8a5b0466191c11180a700b2257452c40599322263c4d0899d0e7a1ccc341868507221654450839b0082098412240318062296405b8a5d146a020421b887f14b608bc114864712ba016402088a113fa247436d89030fca1f642af8a11142a263c4c880e703f626844ce873d00d6224a02cc6fb0ef2294c43f8a5b006210dc05b8a5d146a29644ae8223045e0cbc32381d900b619945268233014e264433389a1133a1344342866107221f3c3e988a309f616fc4d9805907ee070a053c43709422942018ca59016e020421b887f14b608bc114864712ba00c4038c2df14ba28d445089fd123a1b6c48187e50ac21f643c4878b0abe284450a820d01ce082c25881fb14a601ac4478053081e0e9c33b873d0d062b5a029ca55064213bc149403185be02043bc822f0446295c02088cb03be00c4207892514aa13bc529820b00a60a4a018c2df00b208bc11187790082076402d81df1196375452b8e7b14b2257475182df01463854658832f17ba0af4346808f197a10ec3cc80b714ba28d476786970d3221fc7328a5b046e08a4323891d198e082c464869b05e204643ec87d30f121e2c3988399025e12c41bf8d8114aa029c529892d08860fb402980310bde01c418586a71bea0dcc35e8dfd0e99046605b8a5d146a21fc52d891d05be10dc2df855f045208bc04080e703f61de46588697065e2f7415e868d011e32f434c843b0f32331c464869b05e2088c02081df0416113c4658a571cf629644ae8ea31c2a02dc52e8a351d9e21fc5298d8107da24b46c08a531baa295c7328a4d0486018455e863104ce01cc0e88a610b9e0a54476811885270c7c155405994ae296452983ed016e29744c0822f04461de402081df1196257451a843704160a4c02c8a5500a6203c526429381020a540e88060823310fc40740cb9172203a05bc0b714b10076010801d149a032c0b98abc816f028c05086e88113181c27e4061957a05dc526404194b2028c05086e914b2027c037890b011a0004050802714ae028c19580810ef210dc11b822f0452191c1118a5d146a257402087d31146293427a80cb00b2293452e8a35114613d452c8a5700c22952020ca5914ae010452e8a35149a032c02c892514ba28d427a81cb0fca158445188eb115a1f643c483ab067204643bb404194aa0cd452983ed12122934065804080c3294c1f6806114a6032c1e8405994ae294c1f68389149a203c0568a5700c20744384854d0df501061c48a5714a6203c190804100a60cb403682930a7229e405b405594ae017c02c8055011110f64e28704865f026452c419b803e28f2040ca5310fe296c3238a59013e08dc4ae86fb123e28d421b8593044608a41178e650ef2028c05086e901322f740cd89811142295c1f68b1704660cbc0f687891216256c526808d010201841c4880f064202b452a81d10a121532197c8a114ae26b42d8419b99621a5c2298cbd0d320af421d8799106a2fc44d7819b0d360bc451a86fb1d9e3a8c40585911c2a296473d8437123a331c227863114c2253c21e87890f1616c42cb85771b2e368c35188270d62294c6c08d89036a1ab42d286bd0d860cbc23d88bb1282382c2d48a571baa25aa197ce8f091e116422e832f08020c9221eca350df6202c2df86db0abe295c50589250bba0ee44dc843c9417294c504c9ad14a9029e52a8d97014e1aaa2f7ca551b2e029c2f7491f94ba10d4219890b14b1223e342891f0ced1de6447877914ba10d4219890b14b1172e2e48afd0b950ca66c48328911f21fc52c888f0142028c52d86e90edd223e52c80a1014628d43748a5c8edf223c52e4329836a3772029c329065e014a1d0c19b146e1dbc663407188020f9c13988ed074201c2502c071121527de27d8a56812f157c2864027812e009c0e449b794c2173a29fc8ad0a7d12e625c8047096513f633f88ff09f912ae20084ab14a9199e3338a5290ff293443f8a529073297451a88a1017220e243fc22f0466296405e855512150986018813e808729744508a350756248c131861704c100fe4db836d008600fa3c6c60b10fd05a621689f682572774095416182c205a43c64135829a19d409a81d493d3153c06c4637949e2bc22f8cd9f089b2bc44f48dac831b18dc0c64429924a11320a7c14f088e243c0ea433d8852072419e82910be10dde2a7837680cf019c1f4496384aa0fa20c6c18d000628ec0e848eb8f0623aa447c933111d1ed650687b5121e258c10e446788ce000c13349f789820b4c40a49eb86960b02371ca5d114e1b8a447c9ff114514ce26082e10a651f963f287df11451f1e27a89fd0f8e0d4c52b488784b6204410142ab855607422e6c5cd04891b9e37385688663294c2c6888f048a0cc444349e995e21f2c44a8daa92d737744b549e788820f0c70345ed80ca17b24f1ca5d1266159a1c0c85b0701273e450893315610e3e3878dfd1bfe16a41c740c98e3603224dec0f701e6034c06889bd14b527260188a528a6704143ee42718a6609c24d3c01f002e065c28241dd83ba29324d1c523134e1c024c1c9a9053a0c123f6ca5701f203fc1b888a10be5114e047825d18c50e162af8a1e812b1fb41c24091812a0242146c28d08a5233613988cc920b1e0c4d14871833a) (q (ReplayFast.packedGroup 6 0xc411480ae825718c44db411981f62a4a057c95314090256018809510fe296c11b8233045e08a43238223014602840804053806221fc52d8237046608bc11486470446014c04a8a59014602843e8855d020101e6235880109e226e403c8325006e02bc440805b0a09040637d8a350aee24cc20082b501c2016c1f383ad11f201ac1dc83a50bbe0db418e845714a60c8417f807a81c3100440589a70a06030403587210772177c4e3836c81831f1442b40b78a9e230a058ce7b02aa11ec6c4848f00360a3204ac09f14b1014e029809f14b1014e0298a5513721bec11b8233045e191c40585dd12621f542f5814d0a5619d4075885b10ba294c0c2819514b21f4433e8a4d0cb2194c40f80810a4d014e52c805314a5016e1a3835d06c2295c04a8a5c80a72934051822f00b609cc029405b80b608bc11b803105a22934200823304460f9c1f583f100a6242c02c889d055e0c0418183b50bc605cc1e780510ab605d204aca350d390226058832680b729544dc80e7149a08bc11b8a5514b21f44119805b0faa207c529885b10ba027c40487930c8e1e0c43f8a5b126628d405080a3006208dc48582730a66052404082b3053a295c4fe874f0bba295c4fe8809146a1b844448671078e1a1430a890509ce19643298841122a148a040c0a10146010c485405b845e295452c809f04520fa403583b880b30284051890b107609cc1524043851e2332020c4450c4100c602c8031046e08cc117822900b6010452e83750aa2213c2fd81cb10b227344e140418112191c114822f046e21fc52d80310082016452c8043012a020452a4033806605dc0b840958082022404a87d905fa20f43c4878b0962249452c887f14b601640188237045e08a4323804301021f5204ac089124a21fc52d8933146a016402d822f045202dc06080050112249443f8a5b00b2016c119822f0452191c04a806b077102de05b806b0771032e01681770bc5025645588ad04ca2c5c4998a3501ce0ce40fd850d041a202c3f38a4d1372294c1e680948183022402089be816f039c47281fb0abe16fa044c09f14b101c66cb894f1b461a8c41384430d4e37d435e86c30d96382c4a088bb1d0e3a6c33483f505862b6c3318e971d0639bc2208e07065237c202dc64714b2027c405859100b20104018887f14b608dc119822f0452010c038822f046e00c402c8647045221fc52d804114b2027c02180a100b621fc52d864714b2027c02c822f046e00c411480410102010a02dca550b6226e42ee8925107a07b42f58a53121620ec44a83ed00b62932038c2fd098a075452a85df03e210042bb836d00e203041908a5280e329540388a52810326b452940718146020448540439016164452b840b0a2e0dc44bd87ef05fa13140ea8a53106229542ef85d503e2100404482d106da010c10883210aa2037c101405994b2191c1178233046e21fc52d8031008202dc02c80a3013e0384080880914ae028403881011012295c2568401019613d414c89fd14ba17ec0fc836915362932065c7fd0196295c0f685910231032e1b482e907ce0fe40d4407194aa01c406585d703da25ec41c8369053104662ea8371148e073a080c80914ae1314208897a81c3016452b8237006208bc45087d08197010404f862280b3032c11b803114b202840518a4d0e2e01640e440cb94aa296439a40b794b208bc11b80310f061f42046c6570ca21272038c61b14ae10a422485d7106623ec1a684110fdd0106038808d14b200c443f8a5b046e08cc323809f124a177440583b90e66185c529804105be0b6c499883680831bec0538a351266165c3c48040814f1bec405811701fe26e409587dd09822932046c07114b229742a88031046e08bc11480a3013e018439a80e5124a18fc0fd407194b200c411b8233045e028c0468a4d14aa294c04f80a310fe296c0188237046608bc11486470e2e242c00080710102295c4508933146a295c4fe8903124623bc47a84f2811b297403089ab1165020619588be80e3000438b8a5b126628d416887c706d20d6432082a714ae0a7445081670fde22d44e289a1133a01c43ec87df0756020447b870514a502062ea81590e661a0c460407191fa273c50a88df11ae22c2030c82d14b9016e147880e80b3294c16883ed06560a3c377896d0622203a029c0e10e25010635486bb0bc100c6018809f14b100c6029803114b202dc52e8a35010210dc43f8a5b046e191c52980410fb21f7c3c4895d1322263c4d0899d0e7a1ccc34186850cae0e4412283ab0736240c2ca8a57128e040450440418ef20204529801d14b202dc52e8a35086e21fc52d822f0446228c27a89fd14ae010403088cb03a20a542cd405394a6191c114822f10fe296c21b8779010202dc02980710082295c16f8a5900620fe40518a5d146a08dc111805903da1e24485832b1146023427a838b149a007403080a680b310dc0388a5705be0fe452e805b0f1612c452a801d00c2066c02c405b94ba28d445189e500b614fc25889ad14a9029e0ed880e80b3293400e80610642032a029c95d14b100c652c895d016e297421b8a35006213d445187890f1601642588a5505be294c52c80810ef221fc52d8233045e08a4323822301ce13bc0388a5700822a0c29c83ed03c20834105805307c2101c1fe8209014e294c20a84c71499) (ReplayFast.packedGroup 6 0x299a014c029006a178a0a3c9af0c61032e0658a4c82571fa43f88a6881ef059c0ea4079845e08dc03c812b146a03da095c079045e08dc51a87d114b103de52e812f086a04aa03cc07901ed04be00a800f14ba10cc19f412b92162962080c2df138a129427c40f7804e08cc52c890b0332293203cc03110fe296c0408233045e088c1148237004e296444e840f05c60d6c1f3855d0df60ad42078051013601e4529840f06020bdc18188150632050403d887303a200d41b640f3886a069a071c6a30d4a293c6d140e1857a189a060ca550bba204437c871c8163190c37740ab93ae2aba04dc09b01560eda057c5cb14b502b607780f301ee1e240a340a78af60d3a04bc7270ea101fe1db83b1081e1c8203ec24f04b2299a037c4850906120407584f109be24c452a404b8b1e012a02fccd319d1016e4af896514d10116402881714d1009652a82b50a9e0114012404b8c6e1f2a019c8110515009e013809f14b1009e52c802708de00c4040840f08da01142fb8bdd006639ec43f8e6514b608cc11786470446028c374824315ba29746c082bd0d1a023c005843b197e1a6465d85a10d4213c421b8c63149a28d476784591d1e3a8c236847108de103c6f486fb0dea0b9422b83a1131e32c44d0899d0d3624b470a804b04e60d1c02d806f14ae374c6638851071e113c095404b9c2a360415e868d011e20d45f8843b197e32ec2d08a5d146a1bec1d0869b125a1bd4658862f14a6164c00586990d423b3c2078de9075a0edc028870100d60fb41f88a571ba6012c52e86f51962202c51a8ecf15da24844948a2510e6216c42e867b1b2a0eac3418155073e167c15f404b94aa365c27785ad078a368c3558c751b72110c146899f0ee5009e01885f717ba0af4346808f087632fc21b8027010229644ae887f14b6028405186e914ba28d41218cbb0b423b3c7518e151252248400586991cf6103c6f48e650c8e012c37d87110dea1534439885b10ba21845298d811962365433e83ab1b5a18bc3f4884113e2140416085c11302284c0de87011d220fb46e982be809710dc16f8836804f012c52c4025886a1ba401380250639012e43f8a5b0062029c02d80a301421ba452e8783146a295415a84370102103c11782230dea15dc192831d006e01f447c855f012e13ec02f804b1296295a03ec87f14b6028c05086e914ba28d42bb80310dea016c3c182b5086e0204207822f044601f42ef80a301421ba452e80310dea21fc52d85770f06191c4c98a4d00b6202415a80330102103c117822300d619ec34086530aba07ac0fb83b508fe220403f8217097a077c0ea8a5709ea244441989a280fb0eb4301855f012e02b427d81d114ae1c041b7807c814f295415a8081081e08bc114855d015e01942bb83250a060c84529403394b2257405180a10dd2297451a80310bee027c7678ea31c2a03e407f8081081e37a443f8e6514b608dc119822f0452191c40586fb0dea32c4019867f0c22177433d855d00d60302019ca551b2e294c6c08a4d0b5a26b452b8dd308ea00ca04ac67f0c221f0433d408180a608dc117810100a6297452c80a301421ba202acc8919161d7c3b28a6880a7157452c8053012a2952029ca350df602c452c809f101608bc11483b90bba26e40358a5305b601542af8a4d079a014c08d8a170f621cfa02ac00900a702c452c887f14b624cc4dc86fb146a294c16d809f0c8e202c2ee86750d0a053437083b900d601540298237046608bc114895d014e1fac0bf8193030603844fe89f114ae2104040899b03da1f1442e87b681c302c452c887f14b624cc2ae85c9012a25dc46a40b180aa296404f880b00a621fc52d822f0452191c37d8933146a02c438883b90bba26e42a6885d00d619d4370814d14a626741d5867d0cb2194c070800902aa26cc32d814b039e07b44f6890b0fd614bc219808081c31a142af85b503f603ac07381708163296452a8031013e0284051822f0452191c058887f14b624cc52c809f0142028c0188237046608bc1148647044602542a780e114a5015652c809f0142028c02982b7006221fc52d8233045e08a43238223000224e40b6890b025e28d42ae805514b208bc000890b149a1574405823312ba1bec40f80e301d605c404a8a5480ab20dc37d8a5314aa263c168840109e201e4374805482e326e4498412f8f061f1403583b90161046607c811882031f4452c405380a605c40298101086a10cc4858a588203040404f8a58820304bc51a86fb00a610dc43f8a5b045e08a4323880b020226e441b85dd0772153442d885d0dc219d403589a1133a0eac34281730abe1d3c28d89b282e705541cf83e90a8224c2080c647045208bc119887f14b600c40298a590142028c21b8223016205cc0188647045208bc43f8a5b00a608cc11b8a590146028452a822308da04020b9c05514a505c652e84350866242c52c41558a3626cc2e040e1946a04044d6855f13ed01564c98a3514aa15dc20082b50dea202c192831d006e0aa42ef8505074a19d402d806b0d0e0eb42af850d09f601544a28320816329542bb87830aba0382019cbdd057a1a345f888350876023c65e879900161a6435086ab08861acc3618e7b0486318c1d0869b125a368c6dc86a71bea382c4a088bb08f602c4747848f18ea116422f8032825f014c4ae8a58815f))))) (q (q (q (ReplayFast.packedGroup 6 0x4c60ee8cba823f0af431640f5857a1a32049c2210c590246049809081db04bc44c8a5c806f004c01b40e991a206a2064c14f14ad031e07789bc8023004406440b585de0a32056c17714b9029e0538a5c813703d43714095883a21c2043c0ef01d9020e5038a5c80f722a40f04071927602b2036c58714b1014e34c805280bf034c392405982461b22029c16b0d91014621b89330811010e110868c807b331c227805e8077039c1234025804a08a401d803d0b12175c01288a711521ddc258817904ca153c52689df13c2276452c880b149226e42cb89f9021e09341998043085a296402c8a5280872694531815901d604c40de822f1372202c2eb809f10fe294c26880950a96075201ec025004e009445388a904ca00ec52689df13b200f44e2854d0982294a01ec03d03da009445388a904ca00ec450854f13c2276452c8981008601444058a490bba26e40b8824d026603ac15f81af00a608a4012405383f6080c390840f121608cc159848115422b4a028c02500a2103c0294059820a13840ed4051804a2284526898114a607b42a78a590206088c0a4890b00a6032c043846905660764440830300f5010e2bf8a58807b191c012403b804a01e452a40378dd21bb2012c037004a293458a88a11302294c52c81b700b100de03881ed14b2028441d8a52804b01c40f68a590afe293445488a71302009408780370a9e10b4463890b046226e40d782bf0576096c49880eb0f22134c17e8a52806f2934012807103da2964450898114aa10044aa82e70142028c4858701018e0abc1bd8a5505ce1004087857f0a9e09c40b484df07ae026c1508037054600f401d402580e207b452c89d513be27844ec88a1162a22a44538981046200941188c6304ba023c0058a5910ce2fc4110843b197e1a6473d8ea319e2294c6c08a2d0d8a090c65d85a1024624b407180830a3626e42a68133198e28dc5578d890ada1ac402180a114b1010e05182df1cf607b452c8cf11c2a37a437481c90566010c1d48dd314b63994353899d134237d435e86c3014a07b40e482b305be0ea47328a5b0dd229640218dd3054a26e409981af198e17742bf8a2d106a2f744338bf10a9e31d470a8051081e10046ca8d9f016a367c20789b902662fc42a78c75072a03a46638463126e15ac483806d01d61c32074c64b036a03a42ee864d1b5636b444a8345023e1224100411f93da04d205aca01076215ac03584630cf2192c0da867f15b203a2028c1c905660b7c1d48e6514b61ba452c80431ba6233414e82a50bba15fc516883517ba219c5f8854f18ea38546f4860f0e020edc028806b05ee15ac6d584630b1e06d46ee86dd1be2250445d8e870da202d441a8e150cfe1a043fd837f089e245428e827b0ae902d620c867b10e620146ca859f0c96381c32684410ffd020e52c857f05be294c516883517ba219c5f8854f18ea07b470a8de914aa365c20088f9056a04742d684610346368c38080b51ba60284051890b1b720fc422186a70dd20b5419e82a51bea147c17b8a5b1cca15ac35e80cf064a0db443a86c309e213642ef899f0a221b74663894100fa118c45d826d1d0e161428e865f0da2110474787ad01061e02012c049117a29542788401056a064c380832514a6009417b814881d337a436e894111763a1c36885850a3a197c2208e8f1d221eb43c0849b15f1020e0418af880b3040c2a78a590afe08fc0d185710b0203cc06b87a50a3e097c4858059029214841598157053a29fc55e80e9098e136c2db811f092a0bec285411f949a040c426814104be05d2038ca4d130201c40d78553048a10b452c810f14a60b6c26081db09a60bf2038c9df13b222a4453807109620122038ca59149a01c4081876880e329642c488a1115227644ef8a4d05c6294c4c08a550802229c11885930e020fc41f583f90afe118405085d50a6e027c1218bf1044210ec0d7855303ce33c46318e15162a31d447c82b5023a1ba41d6851f00d6033c038833d021221b2038ca5b1cca39ec0388cc703e620440f581f70fee19ec400847d0d0e1d0c2d7856f14ed01c66e98a5514a616b46cb825d011e32fc65d85a1024636044968da31b721a9c005869905e206542218de91bea1af4361883517ba3a8c51b8aaf133e1b744a088bb1d0e1b4411680ff01f22584303891708ea047c291807105d22642116c72d08c61c0c11642ff89ba134c53f42fd94b215fc4da85710a420e0c12c8a7e85d3250c74842e588c609b2171c09914b10aae2c582aa857f0d7421542ab8b5617d2154c4f706363a6214cca57068e0ef2112c55904490a4e29183f907cd0a2e2a784ec84cf0d741bb41b99912322c00d848f0ec506d60da81b915e1098610683c10bd9092e16d8a52848b2524216851e846f2bc420b8a4f0c9508b640d826d061d087e275822484170c0418184a283f3293411f84e883c31e1c304405794ae015c22d41df8a72092c1f7821e83b70b6c2bd84b283b3103c38041c38b8617320dec42d102506a60d680bd039102de0d180b6834f1a0c3f9878c833737f44868dfe816f0d2c05b419987da29620cacd9714aa038c35588b71259064e1688a528303154425a417f89621cda0bbca13104105ce499854c82db0a441168a5a82d71e64091415d8b0629620aac16b02ba1d120a5c685124219e201ac4d309ba) (q (ReplayFast.packedGroup 6 0x14c1cc8443006a04a45298a4d0712296409a82d7078e0424485413594a629341c4823f14ae29641f6863d01420d1c1f383970692242c4688253045104a66f483c305320d1c15c875512820c4c09487bf05ae12f405083e312162344062838312b2234c52182f304b207940f184cf062104a652b8a59068e0fb414c8389047e385467883e703b218f4050840307f604a4050863d14aa26e42ee823f10220f14000885b121623443ea88d5018a060c09a85a311a504a60cb84bd0782096c1c188d1051e0d24407812907260de41ca8341099e08221e0ca570786295475185dd1baa3654658814d0f9222141bf868704c228942b581d1052e00b40da8ddd1be2219417a8dd514ae360437286731cca197c73783c085e7295c42882f3027d08261048200878f0e0c31e890b04a707b412943058dfe1bdc1c1825384b602ca094c30504a604a201ac10f14b20b6c260893314ae29541c485dd07da0f1c1a383e70806065c1c1823d04b600d2177c2ef07a3318c0a743cf8c7a29544dc810f0bba08fc40887e1078a000442d890b0fb61f544ae80c50306003441f8144878f29544dc85dd07da24941c1863d04b602cc41781ed0dee27b448584c5051e17621c4c09f14b10bce1bc82f3071104a60948a42878b29544dc83e507910efe6c082c68777299452a43739cf61b3a078ce7b0f860dca01ac3470c7a03c40878583021625742ae88c712160acc03f83bf0776129c01a84b287830c9436a8454855339ec154435594a6295c52d853b091a293202bca5706aa015a1dece1506ed0ee62e98876870f0f0c08843639baa295c1cc836282d705ac4214363866a110c1c343159d060b2c74e836285d70c5417543879bd20f0c1c34225880e15e4112439b88720ea21b5c6b715e21b0c1b5409d94aa0e6c474809c86d71b2c6ee81750ee20daa004ca1500110e866c481bd045e0dda1c3c6b307410dae1658941070d0aa6367878084371c8c74d86690d6e21943618e6f05ea3a0c1b5400b8552002a093c1270436167a1dbc7a914490ed675186688767239c146826f14d2200c53943b19202064a1d4c90104c9088673d8e9b1d3a3a3c74887ad1d06126c11043a18d860e821c7c6b70ee20b241c7438b82ea0e2a088c6b70ee20dda045c08b104604421b8c6cf06e10dbe0ba836e870f1c8c1c343a18eaa0e3a1cccd8102ed0e3e365894102ea1c8c1c5c2cb070f3a6c1b1437b8eaa0dde361894106e71b2c391837182ea3a6c1b7c2c306c719a400943618dae3a6217ac2f50d990c9617a8e88862b22ec36642f99bee383215ccdf50d7109766fa8e0c82af055c34c41759d9e1b4a05dcecf0cdd004e76780ba80170c540ba825d18fe038434a8cb90b42048c51988471bea382c4a088bb1d0e333c5138d891b3e2bc46ee8df11c0e11047378e831d3a151456d800b0d321a840bb84430d661b0c36783f500260f6477d401385720be42c38a58801f004c007400d801a2bfa01bc363006d0046006801083bf0d44192414f8262053a078c4bf03bd026e078809a810f21740434131823e04c2088c11108410d5e22186b6831b12644b4849b03190cce52c82db07da0764040426f91ce0a341378332845f37a4117434595e22872117c6dd032637d20decde90d721acc6fa83c31ba60c7a0c9c193045e06f20cdc50103360d121a7cc070d2630121a6c8e7051a29a21a5c6fb13720c621a2c7570eb9018e7478e9111ce1eb4381837f12d2259c3fd83c10ba212ac031860284d7296437a8a5d0afe0d742a7802704d50cfe1ae83610db50b9e17389ea867b0d741b08950836b362c6cf81b48673001453a421195e2005c247402199ba084466d401f8042007c138411781f203ec1134019820e045c1134017802e006413843359b020c7a13dc27b088105ce51a817286673a3c74888e706fe259c344432f8f6a2102196c4e1085a041608281da86570da404a404b884e012a194c4270096377211bc2371bb90bee66382fa864f2bc40de432585ae1bba0c6c56903190c7e6c481dc85f72b9c17d431b8b1e08da01dc55d00750496374812483bb05e40ee42e185c212ca03bc55f091601da188c88d07650c3e2658a52845b05042138d8114a619cc37382c68087010c11642fd80860bf2185c4fb004a27ba17ecbdd054106360c68a40852f331c22782968443088473742fb999e0bbe2278a2685d306d452942e786ae2962171c7570e810afe1fc83ed09250af641a8140855f1c1c52e42a38c76135a150cbf10c0a08b2146ce8f12ce3a420edc4c103b509ee6f48584844f089c52985ad14a909c628c8a5284cb1d9c11781a8848f043c5264243823e318a021cc750085077642381dd045f293c6cf422d98c604c2114caab1099047e08f84210d2a2704070422388e6289c22742218882119c703420397e220d431541f782061da20d8ca57141a17ca0c0c1b1030107860b4884282db1d243a34093998e113c66788e28117024c210869513822152021c04318fe1a54631885480a71a5c029405982ae05a434c884300b1003e007829d02da022c24984f5070d0446021811083bb36ec35341bd9b761ab20d4cdbb0d61064e6dc86ac81c7253c0714179929e36920bbc92d01c505d62298cbc82d7114c65f400b88a6002a047c08f197905a60478cbe82af023c005414f83ba18ba0a0c1dd0c61) (ReplayFast.packedGroup 6 0x4542db40118d3a068c2b885810a9e09142908a7f010a07e418183e703b20202005c035052227f40028a5501aa26e4499800b04b6095c2ee8011114225ec1c08925074e185c11889a5090e165c2f5815111e2273a008c0d5006a295400582571c2a00146e98bdd01ea32c404782430f3233c4091844f1972331c6678a27066a293463a8c6301c236046c481e51bba20d45f8820914a63a8c0298399088636546f481bd0d1e197c1c682f912820c4c1b783411bfa37fc3d48a9d122e28942b58248801700146e98cb1149a31d45ee829101aa29544dc893318c60384678844f198e090c65c8ccf144e36046c481e51bba294c01a89fd0aba3a8c52c80f5011e1e640918335032e014c1cc84430706140c37f810d021215342c98e15001616a4450897b0022374c2d9803711c2291201bcbdd01ea32c404782430f3233c4091844f1972333c513833518ea03846c08d8903ca377401a85a90ee2014c1cc84430d6e2504189809f06562fc4348883504121892008ce65006e15fc5228e7b071e3a444a188e10fdd002e14880d514b229341c186ff1c2a294c4998593032e157428180051ba6318c6638ea3134e002c1c1810914a61554485400b9cca0de46ca8bdd01ea32c404782430f3233c4091844f1972333c513843918ea03846c08d8903ca08bc0298399088606f44a0831304e237746f48df1070604240868a53006a027c5f8890b106a082432f838d1cde0c941b980110f5a06e473d88af001500de5ee80f51962023c121879919e2048c2278cb9199e289c19a8c7501c236046c481e51bba00d42d4877100a60e6422186b712820c4c1c18109021a1bfc52981971b2a295404f8bf10142242c41a82090d1e21941108e6f06d21ba419282a715720aa41008248802337a432f838d1cde0c9409a8e9b006e11441448e970ad6004206aca4d14b2065c01a829113fa001452a8583013e0aec31e825b0bba26e406a88a112f61314182815881ab294c52a8035000a0a4452c8a4d032e160c15d810b118e043c11e863d014225744858001044e157412d80a304e6027c2ee82b300fe1bb414e8e7b1cca36545ee80f51962023c121879919e2048c2278cb9198e333c513843918ea2fc441a862b05e6109c6c581e5045e38544a087231266374c19a80530732110c6f482b9059237746f889b9047e27f426082e109a6035437b86fd131a25e4118858902ce17243008115057e076426b40d59c2a318c2c189b90bba096412d844f196231d431a815900de061c11680d5115e197c4ba8a7f10ca1b542618e6f01750e2e001864486ab3a5c6fe8dff0f52245c381407d8686007c00b807c826b37a40de865f0d860e34737813485232934148434b94b202841ca429194b6034411f8a5914a6132c43d80a107290a3e54e856a80fb01f428242278976043c05080a3084a160c08580e9118e12cc023829114a5004612486d8800b385452c834b06aa3a8c5ee80f51962023c1218cf100a61e6409183991b2a31d431e8a970142028c04f8bf1106a18ac5268c6305de10e41d480051b2a2f7407a8cb1011e090c3cc8cf10246296404f8bf118ea20d4177843900a60e6452a83a918c6028c0508a970c7a0d2c1aa80350e6a204403d8611068e294c1f68d81051e28c45178063072636240088d9f036a2bc411382aa8023295452c89b9026612c440887351b2a10e4526823f0bba028c0508a971c2a24cc4fe8ea307161bfc37e89710462162400088310e3e242c3c784911cf6234c1d0875b1cca1d0407580108717365421c8a550bba385452c89b91d461c7449881d91cf603ac3df82d710760e84468838a851f0d1c1c4852d0346035c3454005998e0af422781971b16079406c8a531b0208246ef83c119622f741218bf118ea20d43158cf105de0af46c58cc7089e07941048ddf1b02296452a8d9501ea023c3cc812308720ec40cb80d9097a014c1cc83a90bba38544dc80350b52249418286b70ee2250418983c70aba0804363801b0f461dfc147864504b6001428243c78b5239ec12943c19bd208bc0de83c31be225044328313072a39941cbce6f064a0dcc0ba82c31052004a1cac55501d1089e3bf8226872714b40d189e88717004473242018bba007c00b856904e212240ac806504010366296855106a6036210ec9fd1b5636b418485690fc6226c1c8805b02b623f410e42099b02365452a8c7504110e2649989b9026601ec34e84b1114e01221bcca9714b10d5652d853b149a1234529434b94a60b6452c890b02162932040c4c1079d00d601a8a5714b229742bf8a5d0a9e0fca01ac03506aa295c52a8379146a0d2c5298a5905be0fb41a381d901010de652b803514a60cce52c834706650dbe3aa89410626197c36a8df110ca0d021a4c835058d02ee73d86cf1d063a7405d82cb0992004a1a0ce71064a39ec1b987aa857b113c6638cb117ba0af42134311942e146a17ace6506ed0bce6318140859b39c419282a8851f1ccc0a6868704c21cb2129c86504420c5c73283ff06e10886737832506e608841b74035806a29740d18a5714b215fc3974209858e1dfc11641e59b2a367c1668a54806b296454b803483c7179c0594135864a04a617a838a806b37545ee80f51962023c121879919e2048c526835514a60e245f8883518ea18ac1778335047e295c52c83ed1c2a))) (q (ReplayFast.packedGroup 6 0x7fa020c04104f901a62ae8069080a22941d78a23055a1fba040c9f3061500de005887f14b500460058a350df629544dc803500221e0c01b89fd12660c2c5098a17061a177431d8ae500f604cc314879b09621fa40a58841133500de005887f14b5004e52684b114a607a42aa80d510fa2344434401181c2002c51a86fb126629544dc80130f161e24008880b0c76294c52685970982318c2278cb117ba090c65c8cc7199e20d45f881470b7236046ca80f5011e1e64049843902ae0bc41cc83a9105e06f46f481a51b12367c01a8a590b2638544ee847515ca03ac2ee89fb18ea1f4c0ae810f066608fc0c38dd30ad20cd457887551bba2504189855d01ee1c3c0408e651cf602ec3d98134802703844998a55006a002c52c8a350df6294c2c98d8113fa36546588bdd048632e407a808f0f32024c2278cc7199e004441a8bf1028e16e421c815705e20e641d489b913ba11d457280eb0bba27ec31d8c750c520c2c3f88a4d0abe39ec1e680f7027e05cc4ce8013101618ec2ee880d02861cca009ca55006a002c4dc86fb0022177440589fb15ca03ac0708a53146a18ec314824d13fa24cc185855f18ea365466389dd08ea113c6588bdd048632e4667883517e2051c2dc80f5011e1e64049843902ae0bc41cc83a91b0229642c98e7b149a0f3407b813f063221fc73287e90fe205cc4ce80131d220dfc0e3814c80273a8c0cb8d891b3e38546f481bd006e1b0c01286cb02ea0b2c00986691d361c8c4a08755045e0cd45788dd3097a080201bcc631b2a36246cf8a55058221bc11981870ad22bc401b8dd3004e1d6201bcde908ea20d45f8844f198e365452a8cb117ba0cd43aa89411bba37c401b821b0372169a0a1ca110ff504fe4fe8a3512660c2c2af8c63149a09340cb8d891b3e20d45f8844f14b2160c12381870ad22bc41d886b71c2a32c45ee833f0666374c6ee877112820c4c09a887f1cca02ec4518de8817737c443283171cde3a0c05d8e9d0daa0bac32f81b90b4e19ca09ac42d0ae20914259852105fd03de0cb83d481c3002c43f8a5a810318ec068823f021e224409f856f139219fc0a14011813e2962005c0351b2a29546588bdd048632e407a808f0f3231d4678805302460e640028dd308860a444fe800b01023a8c52c89b9126601b45188a2f1c2a004407b8003022e0d3c3d18a4d18c608fc0708a53044604d404f8a58826b10e419a8bf10f7a204403d82ab1bd2362c0da82b91bba08bc6f889410626054437f89710462000441884911cf6234c1dc80eb0342360409a41519d46298c6c0819b0ce6054209ac9411bd219cc32f838d062e04d41b887a900e5068606b86de81ef294c52a8a4d0342004401a807b137204cc2588a5900160a4449989fd03c61bf44b882310b1220c438f881114aa177431e80a30fee0d2c07b41e3802229540d087bd1bd22f7407a8cb1011e090c67880530f32048c1cc80051ba6110c5f88835149a0bbc19a82b90102204401a807b137204cc258800b145e28c41488ea314c610340cd899d0eaa295473d85dd137220440ac8171026601b470a8a2f14621e741d3892103c6009445385890a6e079c1d9834b05e9078e4fe863d089229cc41989f5121e1fba0d0c09f14b1004652980051ba632c45268c7517ba06841a7800b010201b401a8a59013e2fc43158cf1089e331c1218cb9199e289c3d182971b1607946ee811701ea023c3cc8123066a38545178a311d46014c1cc84431b2a3604339868f05f22504631861d049200441c68e710b520c9435b83130551068652980051ba632c45268c7517ba002c040806d006a296404f883517e218ac678844f198e090c65c8ccf144e0bcc2138d8b03ca37746ca80f5011e1e6409184391c2a28bc5188ea304121bfc4c386f70706318c12d81e31bd208bc6f881a0841300146e98cb1149a31d45ee800b010201b452a803514b2027c41a8bf10c5633c42278cc7048632e46678a2705e6109c6c581e51bba177407a808f0f32048c19a8e15145e28c414889b91d4627f40298399088636546c08c6304121a3c17c8941002216a4450897b124a1adc432831301be085c3bf8159100a087412482cc8343113c6638cb11b02082400840df8c7a1912008ccb1048632e46638ccf089e289c07a808f00a61e640918399088631d46f48010806f15740cb847510ca04d43398dad003e005c2b488610912141406f81ff04b6222a008c0110cbe322c1c6819b026900464a08cb1077e37a432f838d026a00dc6fe8dff122e00420a8c865026b25046f48a3f006d03560cf81a10aaa21f40e440818016262c5298a55001629340878a59013e26e411f863d0706096c4c483bb052200d412589731266028c4fe84c102162574139814903b20a741818ac4806f39c419281bd06260aa2008cde91b2a295436a83b70ae5002e52a800b14b21cd452a80350022296414889b91266293411f8a53001627f4002833d006e027c52c40378bba0e24408807b0266009442485970962035c118854f0c7a000441885f90fee242c36f87ef056e0314075807f11a61d041e9856e8023293401a82910016296404f8a5300f6204452a85dd021e08fc2c189fd09820b6c49989b902660cf431e895d044e1fdc259804709a6137414e801114aa12c44dc85dd114e162411889f9109605640e184d103aa) (q (ReplayFast.packedGroup 6 0x314428847900fd0016002809f14b1001652e8005146a005c0028a5714ba018c52e8005149a005c52b8a55003e002c081802f14a6007403a8a5d000a005c00f800b0442296203ac6fb033229640b98299087a0744093406394aa1774405863b14a6018c1998a5280c71bd437d89b9033200bc02683190e42296416f834703b10136005819712c5007e3c18852802f296452b820914a500160028a5714a60204526400594b201347518a57078637a46ea8cf117ba03d4113824302d22fc441a80430b42048c0ab82f118ea021c002801b01c6110c3598e7b14a60fb41a380ab00da38541048d95066a08040948a1d1b0236246cf8af10686007c00b81170422065c7328505053603f4127825900e9013652c855d044e295c52980ab05b6018c4bf898913160294092800b043a103c4ae812101ca06ac1dd8859039a221a00dccc7199e0bec513804d00361e8c10940ab97e220d45ee8227008600146638ccf01ea090c0b485a102ae33c409182f118ea021c52b83c31baa37a473d8a5302163a8c0558a570412294a055cd950732110c70a8d810d6629346318a33015600646c482011b3e05d450e81b515e200d4231410b949a294c52b82d9020101fe26b870b00fd0406085890a80c70b6415a84df05da242a002c00514b10136658883517e22f741774005844e295c52e804d000a0824529404d94ba089c63a8a5714a627fc3ba810114b22934631816f05ba15740318a5314ae0d1c1f68cf1106a2fc45ee8875053215ac1f1804d04c1018e0318e6500ae0e52031ca5314ba040452c8a57044e39ec678806d135a0fb41a38a55137205f475183c31bd237545ee80f5048605a45f88835008616840ab812305e20e6422186b3145e204419a8201025618f4308806282df2974529806d135a085c52a89b90bba29641a383ed146228bc4088933024a02940b781d9078a0f242e288890e3e284c3cd868505c608b210bca5514b2294c16f885b078a04920beca531312262c16d80a503b20302080ca5914ba278c5098a1714ae27fc3ba893305ce0abc4088bdd01ea089c121816917e220d402185a102ae33c409182f118ea294c70a820914aa17744dc816f05be0b6c08085930e52266475186ff1b02318c4d087a10f3e0e9c3a0892114d21d7c6448875042e2244732416f94a608241f6812503b20f140be816e845b29645298125014a12aa10dca5905b6086a113ca59149a07da111c26f073908865298a4d09820b6c08d42119bd204a41bb82111439087616c890a8437130408d42199b2a0e6a010cde905720ddc008875505d21ea454e80210ad60a120a2ca33028a0e82068c06d01a20f9a0d3c25f0aae087a068ca5d14b228c45178de91cf6294c1f583f107f21f0c0d380d1025508563aa8af1042a04a210bca57078637a46ea817708861acc6ca8e7b1b120c7c1b18d9f04023a3c74887ad02ea126c2b48344841f1fec4908218841b2964104ca971359081e0e181ce825325041898397038e04a2102c8110c7a1842101cbdd023e0a82100cde907861d520ffcbdd17e220d40a041fd90e61c620faca5d03ea16fa0bac94102520c4c1ff8e6502e9018e7478e910f5a018c4b48929152905d6737832506e605d473d831483eb2c6c28a412992820c4c18b837100da04a200cc847063e007c00c8ab905f5078e6638bdd17e204c40f141e983e607d41d641e7908e0daa0f2c1f718e9041e07c810701bd078e66780aa838f0ffc73241a18d1e279a0cdc3c30ee105761e186b682a303d4658808f04861e6447183d0811720d45f88bdd1972022c17e414d99620bba0a2cde91b1206f418f8d9f06ee2bc43aa87a904e1036e12a819701b5015e52b829b00ad050e3aa812a827f1a04107413d8aba1c3a09ac0a312160da4167412b80da0ef2093c55d032e0954073820d040d04961f68a5e81fb090413440fb8ce609ea07bc09f14b10386047815680af0fb402b40b981721a3a06ac763157d0346093875481770aac136402397ba008a05ccbdd17e20d22017ca4d14b6034411f802f14a502a620e80950e2e0d9a017ca59149a00bc0508394810f2f74101408194b614ec24640698f520a3a028c76704ca16b4412404192ae0dea01bc0a101460e52005c00b14ba00dc2bf8a58806f29640058a5d0142028c0924035803e006455c402397e220d40a340138b52219434840119bd208bc15c83768017002c01a8a5513721bec51a801101f603f42e980870026201c3c1873f0e861b043b08589061a0a8c31d831111d602e4490882b02561e6c040401394aa002c00880fd01f61bec4dc8a59006e10dc499893d127e296c0098a55001600440438037127a0eac42f803504c61524035893314b6174c00186fb1372010452a800b0022021c01b826303d224cc52d86fb1372008a020c73f149a03ac0cb825701a20c3c102805114a5004e4df880b15ca09fc0758a4d0e720c3c00940238ba629642ae81fd01d603943a28a4d0ec608fc068830f027a05140118a530aaa072201bca550016004404385d3000603e437d89b9006a296401b89fd015206943c58789075612c42c4838110621a7c15b80690c76202c415804109fd02a601a803713fa004400180fd01f6002c51a86fb14aa26e452c830b0abe02a404f8a58815326fc31d880b15ca046441580eb067e103c03581970152) (ReplayFast.packedGroup 6 0x39946318d97087236044cf8d89045e0e8409481b905ca09ea010ca4d14a6005c002820d1ba638542d68007198e33c441a8bf11d4637a473d8bdd01ea113c0fb803718ea090c0218e65010e05ac02c80930036038c2218c63002232c415e8d8b02f2077401082b91d1e3a440dc87ad09360a1403740119cca374c70a8d811bd236240de831f02f200fc6fe8dff0f522a7448b891115721c0c553804b002100fe3aa812906ee21947478e91037237c44b48aa70651001e01f8075149a001c5298017041a374c01f8bdd01ea32c40478e1519e220d45f88ea31bd239ec04581f70b4231d4121812300a606541778443066a0ae401b8e6518c6010203ac00b03ee2932020cd97087236044cf8d89045e0e8409481b9017609ea003ca53000a297440889b90bba29340fb800700f61c543ca8797134a0e9c43c869e800f00dc5298005002e08346e98bdd17e200fc6588a5d00f6293441a8cf118c60bbc07a808f023e014c22781f702a2038c22188110e2a017c5178a3100fe399400b89b914a600141068dd308020b4452e807b1d4637a473d8981114e0f9c31e823107d60fc42068d81037a0c7c003813314ba01ec25885dd137220444538589040a14dc11881c302b211d41bf8142807303ac38f84ae803b040c11f80750451001e7328005002e385436189c514ba294c5188a2f1d4637a473d8103003a069c21e803900821d5409f894106ee248407880070699017e2ee8401056a297449989fd067e1d3c02f863d03fa0eb201fc005002e00fc52e807b0eea29542ed84b100be28c451789b9149a177440881f700fe229c4e885890a6e08c44d281c30c22030420681590f3a07544908985065d01fe2ee89b914ba01ec408893313fa1db405687a10f3e0e9c4d2874112421c7c3ab889e80eb054c574406f915e085202fca5d1266026c024403f94a6293401b8005002e0ad4529840100be29340fb8c75047e318c52e8a2f041a374c3ba8cf1106a2fc44fe8bdd1cca01bc3b6803f10ea3224645875f0eca0e7c48c85650c1a1bca01fca5d0eea00144fe801719e2294c1068dd310222934631823f03ee31d4732806f0eda1e7c2ae8d8117ba03d408f816902ae080c2d086a1024605dc2218e151d4639ec18f8d8902f200fc37f810d021205c403a8273133e18e42ea88f900221fdc3814075880217fc15a892b000228aa01fccf117ba03d4002801710220ad452982d10802017c631811f02d2293410185a1024629743ba8d811b1205e41068dd302ae1a840bb8443037a0c7c4fe823f03ee31d4732806f0eda1e7c3d0855d146228bc2ed860b1c2a01ec7518de91cf60e0c0f481f30c7a028c13980c511a600fc58286fd12e208c406a828310621ad423b81b0807f05c44cf803f0022088c020406f8aba297400b8005080236045ee80f5023e05a40ab82030b421a84091817708860ad452982d100be176c70a8811106a2fc47518de91cf626042c4863d11f20f9c1d681e90baa0fac1f8806b03d6087c3fb867b0e5a1a043438875063e06f4068804101ba062413b405f8bb629743ba807b102224cc4fe86db067e1d3c2b3809b0b1218f41d682310baa01ac4c2867b0d0a16d44cb85c713620e7a020c48f0081005e52c809f14b2005c5268a5305b6130402f8a5309820b6c2c1895d1031017e08d800a802f2964526801714b6294c2aa8100802f2934002801700ea01fc52c805f00de29644ae801700ea001403f8a5d0dea295402f877d114e08c44dc898114a600b452c406f80de10bc080406f94aa29743be877b0962043c52984c1000a296416d858313721774501860b002e1f742598047053a21ac3f782bf123618f4037800106b6272c11883e703b2127c30f83310ed60eec0c28657060e0a0444d8805102e106442285bb09ca09f2037c10114b1017e002801700ea01fc52e8a591266280c02f8a5900de10bc080406f802e01d4002807f14ba1bd452a88a9114e08c44c08a5314b226e4016405f8eda1b6c40e81c512e6017c217810080bf043c52984c114aa296416d85831372280c30584b3008e0a743f782bf037e0284051805f070a0e54000835b144202bc0ec8543022a0a043ea405f835a0284485839500be2162016c4c10b06043c16d84b30aba040411f819707060acc153825b0c6a01bc0c38465027a0744016818f03f101fe5268a5514ba20443ba8a591372280c052810f14a6130452a85db00f612c44088a5905b626e42ee8981114e162410282310a6e070c4ae807e814b1a743d7895d021e294c2608a5514b20b6c2c18a030c161f742598931008e03ac14e82bf02fa028c1ad800d04e501fe52c85831406182c3ee84b3078a0564023870103aa0a741fc852f052606cc19b407594a629642c1895d149a007e1698934802f005c04f8a58802f005c52d841b14a60a6c0028a590b060b6c10e81210971005e00b8a53041a002c10d8a4c802f001400b8a5d126629345298a590b0608740d580e505b60fb44ae80a10c7a083452a89b9068e0f9c0ec855d05b21304087821b10b210c405e811301a6011c14e82950e4a25e44bb83bb0ed6096c28386f0802f204452e807b0eea294c16c85db14b208341f683470b060b6c52a83e7043a076410285dd137212c431e80a112ba1f6c09087c90b1a060c0ea82b70e8e1ad413a819f149a093440f84c10226)))) (q (q (ReplayFast.packedGroup 6 0x294c0088a5700760a6c26583ed00ae14ec074871b019a0d440ef805d0121004600e8c751cca33c45ee80f517e220d4121816918c604c42d08123000237540028a550f7a29340f18335198e177452989b9002638540ab82f10732110c52b89251b2a01b473d8d811b1200d46ee80111312010a008cea300220e1c0dc8aa6803b29340fb40118336057473d8387025200440d0400194a6000452d8a59006e2932000c63d0001006e3bf81070de500062668a4d14b2294c01b8e6519e200045ee80f517e220d412181e10246016463181311472006c0718a5d003a27f400288a10b52004c70a8cc700da39ec6c08d8902f2099401e820d14a500f66e9897b063e1adc361803d1d46012452c81f6809331d4024899f1bba1dc408889410372094c231844a80932f7441a8bf1026233c41218a39003603d40f08123063e36240bc805901c6099400285a90026297470a8a31145e331c0368e7b124a177401181111bba0c6c23187a30efe191201ec01314a62964036801f085e0402011c5dd124a3a3c74887ad00be17744928e8f1d220a3447387ad091e25a426b880508460d3448c8897041d0076529820d14ad005e0508a58800300bc31e8a59013e001401185a914a616b44898cb117ba03d40478cf118c6047c029879902461ef40ca8bf1149a20d40a68d9708721d9c52e801313fa2864450876d00da29640d287850f0e000400e8dd3066a1adc4bd8c7500923a8c40882d11c2a39ec200801713fa22844c3803d0461005e02585df06462ae44cf8753002d012e4bd87cd0e66131446c81590fde02344be88311096073a00bcddd04da1dc41e58016803b08345294001949a204411f82d109de00740818001056208e40e781630baa0a7c18e403d90621a7c46e87ee8047294c1068a56802f2194094401394b2004c00b800b03ee293200bc09f149a33c40098cb1002e00bc0028a5d11421a742278cc714a607dc63a8023084e0124631803d041a294a01ec03d006e294a01ec0050b522f7407a8cb1011e00bc52e88a10d3a00f4091844f198e090c65c8ccf144e362c0bc80e105e2038c1328dd303ba3a8c73d8e651b020c6c6ee8e150ee21adc2278cc7005e32c41c78175037202e4432404985a2160c260895d1031004e0098a4c8083260c2f9403b85ba26ea009c01314b6294c01b4013949a001452e80171142012c1be86db1206010404f8a53000a297400b88a100961b6c2d68903142228543be837d1c2a331c30585a919e22f7407a8bf1106a090c6c081e100b2048c0bb80491b2e28cc3b3806307ae3a8c0288dd3108e1adc63181e3133e37743b889410626004c347826d0076238463a849d08c6246448d805480c7294c2d68cf117ba03d40028a5d002e228402588350486016450186db1b020784091817706fa1df448180491b2e28cc3b38e150b5239ec73280631d46318c0f18d891b3e01946e9897b03ce1eb426a80668083027c3be8a550702073c2588a11142a24cc29b85d700de24944508a031266158c0d2825501ce040c020863303f61ca4126806b0cf2052c34187fb108217f2037c0b313f21924402884111e2052a033c8ef11ea238420c87ef106214da032c20d14a5018e52982d10b0613044ae88188093294c1688933096201242c184c112ba2062024c9d30091017e4b4838a802f005c52c405187da0b4420f80a10dd603a2025ca5d14321dd40fa401794a6005c52a820d14ad010e16d810112ba0d44058404194a60b6c260811a802f294c52b8017149a07dc104800a802f2974002841314ae294c00b82090081005e00b8a4c808326e452e876f12661dec258809d0c9223cc041400594b20014526401794b6028400b4005800a294c52d8036800b296404f8004800f1bdc11884b10d3d00165268007000a01e452a4017899621f41ca400594ba005c00386f5000a27f44998a350aba202c31d86fb14a620dc4dc85dd047e217442d83cd0756248c19f85c11152162401f8071032e010c11a822b00820134005806b01960ce403b404397ba03d45f88835048605a452e8017000e1bd4658879902ae24cc6c086a11972294c51a86fb000a20dc42e89fd10b6248c454803f012605dc2278c63029e331c0a085b91b1205e41d483ab1c2a26e41e6823f10163a8c73d805f1b2a0134005806300ca21fc08180db0196374c0398e650289010615a840110e61caa003ca97000d00fe4088933137217742cb87850d8204cc063874b02f62af201accf103ca367c01a85f08043095429a8067107500467478e910f5a0632003c0210082293400b8005004229540038cf1106a2fc473d8a5317ba03d401f81f718ea090c021808702d6016400d809301c6086401b8bdd048620d45f8804319e231d4043801b02d6024c6638ea3089e00446314041801607dc526403f878637a45ee81f70486001c63a816b106a2fc4021808701260084678801b01ea016407182190d66365421c8cc7002e39ec529803718ea295470a8d9519e23a8c7328c631b0236246cf803f045e00d4226403f906a2fc45298bdd02520ddc7478e9103721eb424d84630ad206d407d403595e200d45534021949a00846cb8a530b5a001c6638cf1106a2fc400b8ea31cf62f7407a81f718ea090c021808702d6016400d80930d5610e40288e15041a00dc6f48dd3066a0ae441a8bf117ba) (q (ReplayFast.packedGroup 6 0x1bcc52c857f198e39ec2c8825b0142028c3748c6303c61eec564877112821c8c367801b10ca1e9c03680391d2e269c381401b80362952018c011002a295c526860b14b227fc31e800114ae00940d78a5305a20c340f886130cfe23fc3f6841913520a742078641101e1c0448583210a1e00c201aca4d14b200cc52a8011002a295c000802513fe25ec379837f1cf638545298a550b5a2f7407a830d106a2fc41218169000e210c00886f519e2048c6cb80151b0228cc52b85a900b206546e9884700aa399436186cb000229642bf8cc70142028c3748c6303c61eec564877112821c8c03380391d2e1e9c00d88648067294c52a8001009604d2018c109017d006e347826d0b7a31d4231401594b208245294011800200442bf8a58802300040ce80ed000229642bf803100020c34003802f14b2005470a8bdd01ea20d45f8824302d2210c0ab8cc719621cec22788e305e233c451380e30056295c2d48dd314a627f4012897b149a07dc00585ad028e109c031884706ae02a473286c318ea24942ee801b0ae239ec6318d8100de0b1c11b868f0ee2218c39186cf002100ae0008016802b2964000819d002a14a413340159b2e001c2278cc717ba0c3441a8bf1048632c439d8cf1144e051c2138ad514a629542d680f502d2210c4718439064e055c17880e30002296400b8a570b52014c6e98ac90ee238544a08313004a39ec73287230d9e29342b8826d0023294c000800705a2005c52b85a91ba6385400a802f1cf61a3c43287a700da00e474b8e8f1d2214c41ae8401092e1c0453f83f9049e269c00840178aa20cec00b892e8053000412a857f149a040c2c04007800e296200ec06500da0174161805f1d2e071c1b040078002001c21a84331215001e00080070afe02da006ca551372177430c88d4800f29640038001036e296a003ca5914a6001c0008949085a003400f8a4c801b295c0038a5500e201ec006800b0bb612c437a800106ba153c52982db129210b40d182450a4214940e981d7149a020c08782bb09a61374469808514fd00360008a53085a13840828a4c800f29640008007086610d4485400794b2001c31e830d00e2295c4fe87bd000200942bf8a53001a0b441ae840101021c042ef83f900662364223829d0fad001e00081a3003a15fc529800d05a20c3452b8071004a153c15a863d06ba100408e851f075a033c035870107d60fe4003803509b213ac11d80010a9e003415a835d08020eb4035811d0afe18f400e8a5305a20c344088a5700e227f4012870107f2001c01a808109e200ac2ef829d060219ec3f786810cda244401484d50dfe056201ec07514ad001e408893314ae27f403d871514e617744dc86810d0a1a0c1d3892910f2001c4ca815900ee210201cc05d00be0b0a00eca530002003452b807100e6007401e400d8002296400684350866242a006c0010346000452a854f00e2295c52c857f06ba147c03d803f0bb612c4529804903ae016c16b863d149a08fc000830d14aa26e42ee881100e224cc03d802514a6184400686ff0462234c01c86de801b29540b880eb001a242a02dc63d00e20c3452b8a550f7a296403d803f0092176c258860b0eea00041ae857f1372177440889fd004a294c041802b053a21ac0d882bf123624641f381d90fb604fc3c98885030a135c0b686830cb21afc35a805b02c21792041ca5500020c340388205149a08fc2a789b90bba2044499807b004a294c04186ff000e08c446982b70e3e20fc23e40838a9e29540b880eb0142028c3c8800d039100fe0008a550a9e01c4526857f14a6002c079803f0f72057c0b28791121500fe5268a350df600fa040c2d108020f9c1b682f70fad01fe5678a5680ef2a44064407386ba01ca03ac83312221fba039c4ef08020ad42a7859d119e13bc168811d11f20222038ca590002068c2a7835d0afe144c0978435121501be05a82ab1b160a1200ac4eb04b20892006c01502120032036ce9d0769019e74d83b480cb39c474140639b1605e202fcea315c10176751866a80af110c15c40558ece1ada029c1a90d6d01460ce80d8804715f4011404b83562c32004c927001101260008a530087068c1ae857f0a9e09ac52680f30f7215c4128825f01ae147c050890b0a42075c41d8469157a030c53f403d94b229340fb403b8afe2962007c1c9001e0b5201ac94d07b9008e216801e803b009449989fd146a22d2009c10f03b5004638180f9095100166448c8b03160642000c00100620012000c0f70002293452c8011001607da008c011149a296401b8a52802333c45ee80f517e220d4121816918c604c42d081230002365452e8013000a0044526891303c610e40ab82f10732086452a89b9198e280c2098a59163a28c45178e7b14b639941c082311b02362401a8193003a008c00e801314ba00140088a4d00022c7452a8a5b07022964209823113721774501892512e6262408785470bd2121c12d838280473a8c01d803d1bbe297470a85a914aa28c4517806d022218f4011403d98c6365452a8a5d18ea1774492883517e233c45ee801b08c619cc6d58dad022e0c2444d848701be20140aa815b08460e442cc403b94aa26e42ee89250a8e20f44b787d4803b293452c81f680232934000801300da0044005823f032e1fe2008ca5914ae29345298081149a) (ReplayFast.packedGroup 5 0x4418685dd000229641ae8a4d000e06bc529823f002a00bc52c8933001200444dc802b14ae27f40008025149a08fc18685dd06ba02540d7855114a60b4431e8401056a047447c807906ca0eb41f3803d03ee028c03583f90dd2052c03f871712160524152829d04f21fbc25b891503a2000c0ea815902ce205c4028840802b002c026825503ee213c079802100d60e9401380a30292220c0ec81cb041500460008a5514b2294c52681af0aa208fc0088a571ba6385403c8c63001237a40038cc717ba0c3441a8bf1048632c439d80f502d2210c22788e302ae0bc40ca8a5314aa16b46c08d971466211c02b81ff0b721eec5648df104ba25041898e7b19e21fe415e8c7504da197c1c683170d9e007436a8069049100464628359086a242a004ca59000215fc526800114b200240548a5a80132964003830d0002006c2ee89250012005452b8381002208c430b81af0afe00a41d3401180020c3400d803b0022001c0d78009137224942ee8a590aa200a41d3806b0c26185c020871d096207b41b385130866242a014c25b0142028c374837500c20e8c0c04011861a006c2ee892514a600040038a59149a0024008801500520e9c309806b035e295c50689b900820564018863d0b2100c652b81d512f6102c21a8433121500a612d880b006100560048a59000200ec1a981af0aa2144c21a84331215002600d89b9061a24942ee80110002001c2a8841313fe06bc00a8033007e00d452b860b004a0e044bd8049003600d452b838100020094008860b0826005401f893300121bd44dc85dd14b21ad432a80ef0c72217424f8597081a28bc4ed8029133a05640ad880504ea108c32e849c80930754024825b04aa0e9c08c853d025a01ac3bd86af0bd6025c46d835f0c9e1272024c681035e26e42a8863d083201ac2a08041050e12c409b4041835e0954472403f8dee05fc118403594b200042bf80a101460142019c0ff020d005631e830d0022104c00d801514ae0e0411889ff000200944bd81af124a17742a880350022104c00d801514ae0e041188001004a182c5298a5905a224cc4ff80090dea29344dc85dd0caa03bc42e861f0b2e10345178029133a27140ac8033008100d632284c509aa096c20c8541050e12c41034033900a108a018c57f035e0b442a880a101461ba4030837501ca042405f885907be013c4268321027604e4183401b800206bc00d8a590afe03b200dca59149a006c0198e64803718f470a8a5314aa16b45ee80f5061a20d45f8824302d2001c42180110dea33c40918d97002a36045198a570b5201640ca8dd3108e01543618031006a27fc000802512f6))) (q (ReplayFast.packedGroup 4 0x452980030046001c216801309e229541ae802c800b070402240038002000c2bf8a588007000c00080b701ae2962001c001035e15440018a5906ba15fc06b85128007002452c80111b02000c5268a5714061bf437b8589001e3654002401194b606dc000400994b2000400186fb035e293437f80090aa2294c1ae857f01ae15c40fb838307b608f438b800b04b2148405080a305a2100442b8a7f03de136414540058002035c00186fb000215fc52b81af19e2293452980050e2e028441d40038002000c2bf8a58800700040d780ed0002296400181b714b5000e0008a5914a6000c16e80a10dd229340018a5314b20b5c38b890a8007000452c8003086a10cc4854003802a000c37a8cf11b022934008800f1b2a000452c802513fe06bc002c00100120d7400385510a3e0c3441a8c6303c61eec5ee80f517e2090c0b48843024628cc6e982c5003238546f48e7b14a6025402185710e2e14847328c750036090c07a805902d2210c091817700ae1b0c663840307f6001423182371be209744a087230d9e01f4339801680371c041fc87f50291005e32f838d0f4e007403686d506aa00e2007c001004a182c0048a5906ba294c15a82d108021c041b280a307f21ba438b800e802b000452c80168023000452b8a59002d000e00081af01da) (q (ReplayFast.packedGroup 2 0x29640028001000610b42a8833a800b29640008003085a06bc0538a4d14b200040018949085a294c1968005003e002a002ca5700020094186800314a610b40098047053a21ac48c891b1406182c15f87ef004629542ee86f505b60d740ec863d006e296c499800712f226340b380af09c600340dd8004800f) (ReplayFast.packedGroup 0 0x101322962000c001000600142bd8a58800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400100000009000a0000000000000800080000008a0000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400100000009000a0000000000000800080000008a0000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400100000009000a0000000000000800080000008a0000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 55, 59, 87, 103, 157, 159, 172, 175, 204, 218, 230, 235] 0x8400400100000009000a0000000000000800080000008a0000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
