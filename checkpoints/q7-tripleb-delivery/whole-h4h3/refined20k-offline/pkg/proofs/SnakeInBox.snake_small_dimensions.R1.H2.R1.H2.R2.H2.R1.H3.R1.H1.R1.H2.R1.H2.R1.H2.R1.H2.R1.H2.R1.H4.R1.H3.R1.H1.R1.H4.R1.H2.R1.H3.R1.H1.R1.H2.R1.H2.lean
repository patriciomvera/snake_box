import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x145e84286)) (leaf 0x15629c51883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xda19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c8e8)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742d855) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1546a128e)) (leaf 0x1722c454889)) (.fork (leaf 0xf21642b855) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 46 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c691520)) (leaf 0x10f1a5)) (.fork (leaf 0xae14c23817) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x16c6d129c)) (leaf 0x1762d459833)) (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15deb4294)) (leaf 0x1622b45588d)) (.fork (leaf 0x1b61742d84b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b869) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x148e8a512)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1686c929a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1498e2)) (leaf 0x1d62b45588b)) (.fork (leaf 0xc21642a849) (leaf 0x5a034))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d639471863)) (.fork (leaf 0x15626c45883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14fe9828c)) (leaf 0x1111a7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1181df)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32462845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1578fe)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a472865)) (.fork (leaf 0x10e18d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x144858)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1181d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1111c7)) (.fork (leaf 0x1d61b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x156ea6290)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc21642b819) (leaf 0x87))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x118a2f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce39471863)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14d693524)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xee15c23817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16f6d729e)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1101df)) (.fork (leaf 0x2022043e841) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15eeb6294)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d2394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x149e8c516)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb594)) (leaf 0x16e2d459833)) (.fork (leaf 0x10315d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15b6af292)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1b21642a849) (leaf 0x79072))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619431823) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1478de)) (leaf 0x1d22a453889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1a433827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc576)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2b3)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x146685286)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1e61d439833) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2bf)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1488e0)) (leaf 0x1d22e454889)) (.fork (leaf 0x1b21642b855) (leaf 0x85))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e195) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1021842c851) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14ce92522)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14f86e)) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15e6b5294)) (leaf 0x1da2b4558a5)) (.fork (leaf 0x1b61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x185703604)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14968b514)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xee1642b847) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43685d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d895) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x15a6ad292)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21842c855) (leaf 0x72064))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 48 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150e9a28c)) (leaf 0x1622a453889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c2781f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2844f88f) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb574)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b616c2581b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x18c7112ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x103163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148689288)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xb215c29817) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11718f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x165ec4586)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43d85d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x157ea8290)) (leaf 0x1762b45588b)) (.fork (leaf 0xf21642b819) (leaf 0x5602c))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33857) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1468dc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1141df)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14b866)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1ca2d452825)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x14e8ec)) (leaf 0x1762d459893)) (.fork (leaf 0x10815d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14a8e4)) (leaf 0x1121ab)) (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xe619431843) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15369f28e)) (leaf 0x1722a452889)) (.fork (leaf 0xc21642b855) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846c8d1)) (.fork (leaf 0x15224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346284d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd578)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2b7)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x145e84506)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2bd)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x148860)) (leaf 0x1d22c454889)) (.fork (leaf 0xb215c2a819) (leaf 0x5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a473869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14ce9228a)) (leaf 0x1111a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x109145) (leaf 0x1ee3bc73867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x16ced229c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f879) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10d1ef)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15deb4566)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b288)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x168eca29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfa1742a81d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x159eac292)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x6704e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1c619c32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15069928c)) (leaf 0x15229c52889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846f8dd)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0x122894))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1616bb296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda13425845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10f18d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 45 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1448d8)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c718a7)) (.fork (leaf 0x11518f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x165ec4298)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xc21742a84d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0xf61b43584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1576a7290)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xf21642b849) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619c32863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14685c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x110a1f))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16fed829e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15eeb656a)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1887092ac)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14585a)) (leaf 0x16a2b452825)) (.fork (leaf 0xee1642b817) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14e86c)) (leaf 0x1762d4598a3)) (.fork (leaf 0x10615d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14a864)) (leaf 0x10f1ab)) (.fork (leaf 0xf21642a819) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3b47586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x152e9e28e)) (leaf 0x1622a452889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1518f2)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1626bd296)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21742d855) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2b5)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10e1a1) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x146685508)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1111d3)) (.fork (leaf 0xf61dc39863) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x63e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea19431825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1566a5290)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xc21642b849) (leaf 0x7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a473869)) (.fork (leaf 0x117195) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10218428821) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ce394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(finish h)⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 47 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d69328a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14f8ee)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043f841) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15e6b5568)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434859) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x15687c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c288)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1696cb29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120890))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d88d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15aeae292)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xf21642a849) (leaf 0x73066))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619431843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 48 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14785e)) (leaf 0x1722a453889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a25449815) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x17a2d459895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846f8d1)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x161ebc296)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18ff1862e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10c163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d2394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a288)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d86a)) (leaf 0x10e1b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d83d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x149862)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1b21642b819) (leaf 0x5702e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xce19431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f897) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14b8e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c69128a)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x16bed029c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15d6b3294)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x106a0b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x111197) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x153ea028e)) (leaf 0x1d22a452889)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x10aa13) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a3144684d)) (.fork (leaf 0x10a16d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c868)) (leaf 0x1622b454831)) (.fork (leaf 0xba16c2a84d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2b9)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 46 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114e1d383ad05f1113687b910686fb0df47ac444986fa3d5a215c37d1ea9109e1be8f5288470df47a84335866a39b2209c3351cd5104619a8e6887fb0cd473343fb866a39921a1c3431cbd0fe61a18e5c87ef0d0c72d43f5868639621f9c3431cad0d1e1a38e4087e30d1c71f43ef868e38f21f6c3471c750fa61a38e3887cf002c71843e186ba376a1edc35d1bb10f661ae8dd6879f0d746ea43bb868a36e21a5c34b1b510ec61a58da6869b0d346cd4361869a36621a0cd8b06c20d046be43ab86c235e21d4cc45103d0e966248700872b312437d432198860c820cccc4303310276621809c80a3310c028439381720e3e25a814487170f6417a438998a617341c2c33707310e0e3f287e718c90e0617f873513de1caa1bfcf6b1eda0ce619c8c5286fb3d340008f4e86f7390c40d8e4486f323d447b88f911f60bec4ec89dd18c90dde1188c4e835f311c0d681ae86eb313c0368c5286e70254047437195c62b9417b436f989a21d4677887286b336c46d983498e8231421a3ce35060238da1a1ce531caa06b662781ad105a315a19fce431942391219ece6f1ce20cee0f18c4e866b39841828e628277388470f8df5193504ce0998e0a8017002c70d8e0b036e002c1ad835d1c3604ec6e58ddb1bda002c1ae83451c3604ec70e8e031c0a37d46f48dd906de37220dbcddf192e378209dce0b1b82322c6e1400b86e204ec1ae8ddd06b6373c1ac8dbf069636bc0db833b067a0cfc1a18335001644148818d3e8017002c6a64335866a356a1a1c3471ac90cfe1a18d72867b0cfc6c1433b8676364a0dbc3491b4104ee1ae835b068a0d2c1a68df11be6377c6f08ddb1b9637346e08dbb1b52366c09d8341067a35ec6be8d771ad606dc6b4413b9b1604ec6c2437186ba0d6c1a28e071c1237d41b68ded1bb637341b7cdb91b6232146d9436d9bea377c6498de086c30d846b382fd1ad10d8619e8d6a86bb37441818dd286b70d141ac8dbc868b0d6c1ae834506820cf46c68d8f1b0e35ec6be8d771ad6067c6b4435d869a36721adc34b1b550d661ac834d0692367a1acc34b1b590d366ca80031b2d0d2e6d182ff1b490d2619d83451b210cee19f833b1b010cfe1a1833f1ae10d0e1a383431ac50d1e1a383492206440469e43498016352a1a3c3351ab10d1619d83411afd0cee19f833b1add0cfe1a1833f1ac10d0e1a18345220243fc69d4345801635221a1c3351aad0d0619d833d1ad90cee19f833b1abd0cfe19f834121fe43f469c43418016351a19fc3351aa90cf619d8d5d067a0cfc87d90f91a690cfe0058d42867b0cd46a8433b86760cf487e90fb1a6d0cf60058d448677354c19acc471a9d002e6218d4080130024676800a86530024675800a86330024674800a86130024673800a860f002466d800a800f002465f800a800b001463a8006860b0014639800686070014638800680070014637800680030004636800286030004635800285ff0004634800285fb0004633800285f731246228c6085f3311c6218c5e85ef31146248c5c85eb310c6238c5a85e7002c620800885cf002c61f800885c3002c61e800885a730dc00542cd9862002a151cc1d00150a7e55c800a853b2adc00542979566002a149c999000d0a464ca8006851726440034287931e001a141c98d000d09e64c5800684ef2574001427392b6000a137c959000509b64ab800284b72554001425992a6000a116c94f001508ae42280068453210c00342279082001a112c83f000d087e41e8006843b20ec003421b9072001a10cc837000d085e41a8006841720cc00342099006000a102c7fd000508063b5800683ff1d9c00341fd8e4e000a0fac725000507ce390800683df1c7c00341ed8e3a001a0f5c71b000d076638b800683a71c5400341c38e22001a0e0c70f000d06fe3688002837b1b3c00141bb8d9a000a0dcc6cb000506de3648002833f1b1c0014193800e1b140024191800e1b0c002418b800e1b040024187800e1afc0024185800e1af40024183800e1aec002418180061ae4000417f80061adc000417d80061ad4000417b80061acc000417980061ac4000415d80061abc000413f80121ab4005413d80121aac005413980121aa4005413580121a9c005412f80121a94005412d80121a8c005412b80121a8400541298d2e0022093c6930011049634680088247199400441218cc2002208fc4c300110476260800882330d34002411186960012080c349000903f61a2800481f70d0c00240f98682001207bc33f0009039619e8004819b0cec00240cb85fe0002064c2f70011031e0e18004818b070400240c3837a0012060c1bb000902fe0dc8004817b06dc00240a9830e0002052c1810001025e0bd8000811b05e4000408b81960012044c0c90009021e06280048107030c0024081817e001203fc0bd000901f6045800080f7021c00040798106001203bc081000901d603f800480e701f4002407180f60012032c079000900ce03b8004806301d4002402f80e60012016c031000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4ce7df83bf1f8104c65388d2314d9002e19f869d066a0d0c1a58e51068e0f6c1dd800b068a0d6c1ae8e311c3e38cc6ef836d026237847108db30f2904c66dc8dcd0266377c70f81311b8104ce6ed8dc91bb237bc70181331c2d0eee1dd8de907ce04ec6ff43db87ce04ec1ed8e031c32002c719469d867a39ea19fce8f1d1a1a7473e833f1cfd1a761a58e4d07f2104c1f8c33d1cf10d2e1f8869d07b238641a583db1c091a7671783d91c26382c7168e21193a387a1ecc34b1c0237fc1b6834d868237921a5c341077637aa1a0c3d90d3a1a841a5834d0d360d02350c3591b6d1a7633b8dc68d37314c6278d8700de361234bcf3f000e3d0234acf79000a3dea349cf8713523e22348d037096e40e2347d09b171e427228fc51f18a91a36873832921d10f86877800921e10f6e1dd8def07c219dc1ad8dca87770f6c346835907751a3633b8dc88d03068c11f82388cf3313c121805f092919de6e080bb1b8519be70f8e210fe619b63f682fa846b268454486dd138d08c66278231017e08d2335c30305f119a61988365061518de31b8bb90c51199e4688c508af741fc2bd90808ccb1dd436d86d28cc727d4399872a8cc31dcc3ba82f68cbb2324628465781620be21c5c3d5071518de31b8c548ca310bc07b84348c8f0dd41c78c528c730cdc2a94619989a075c2d8820e8c2b21c4626460580d20e62301c7d905f517fe2b2856705f117f606d80df05e917e64eb89e105f517de15882bb197a24522f9c63509aa18aa269cc550be6134c5b745f396de2b7462b45f1832a140a2f7c2e30392127a2eecc57065e15942cec55d194a155a2a3c3c50a8d166e3fa87f718c9161e39987a08adf22144408c648a73313c62985990baa148c1cc823101ca143605f82f889cf280c273427993360bda01eca01007901962ec803d933629ba01dc77914f100e63be8a0314dd00de5278a4b05f500ae4ce8ae316e100a66518236804f2d045a28c64804b00ac01285dd00e613946278027005600dc01e803b007231340128065005217740a685390a1a2e34039800305fa315c62983a1073a178c19c82790b3a15bc56c82f70e62314213ccc57151209e4684882b0bde2a2462b8ad9166a161c2cd82fa8bdf0bdc39682fb133e272414589c684f309e43988c5084f3315c544859b05f609e42f6cadb15b20bda2f5c39d18a517a67558ec08b37141c2cd45e78f5e1efc3d3458b899a162a2eec4b518a5176612d8273138d17464c285a68b97160463145c7989e08ec6528494844f089c62645bb85c6053a2d7cc4d0416089c47745a798ae302423b8b2e8b2f42bc18490b08b1b32d4158457f89aa18a2222d009088a402a2bcd07f21022d245a582fa8a2f0ba40a74509878a189220bcc87029109d67f18ff484d7410c183904483eb43442cb4029991200e4626803b00ca01cc01e802b004a009c17e8c4f0b4e2e34014826b0d0e1084544899f0ef2271c5378c5303ea096c1ce85e305ee212c5b9426b807231346278c89006e019401e8025004e10845448507125a3142014cc4f05c6009c01280651912313c20b84210eb200a401b8039189a14340388275000600f401d850915122e3411d82af035a314439c899f0ef227244e387a30f76345413582fa88430b8c0a44417989e0b8c01e8039006e313401d8b8d0aee000c0138025005600a40328c89189e01cc1d085090a2e2a240a4857f03fe108420b82fb0af21632284cc4d05c614222d3cc4f191201cc01580250b31167e26a86208b3b14f410585888b3707fc2ca4275989e0b7411d8275055d166662985d5073909e613c85870b11147628e90da8b2f147486c44b7896e314a2cac7790f4516466018bf918c916364cf89c68b1718d431445899662315a2c3c291052627122bfc9230eee1e8a13cc27905062712135c26b0afa31422bbcc4d124615da18fc31f18a915f647b88f08af325c44b68c550c6a100a2bbc84f043915d66018945187108766268871043a21ba29ec53d189915be626884b100e21ba113c227043e21b2105c20b189915663b9872a8a8f18d4311453d8452089443645399512143428341b38bca06ca29ac78314e5144e627823b092a148c2f18ca518ae2e344cf85128a67101466284068a47313c2ea84948a4341fc2b490808a3f431431f90c68a3b435418c90d6842f266c500896112bd082e105821710d9146e5448779154614664cf8a708a2327fc2884517806e0d2401c8065007a00a401280271912313c1718c4d02922a2427f87790f4224e424f45158efa1e82289cad716f1142654485091246131a288c9fd05ed08ee11d8c4e8a1b24b462842018402087c17d45098566052449c85078f4233f43cf45038a56331429644ff9246131a27ec5591996156a278c8ab1816239a273ca0105ed139662983a119920e72271c99f16e50e861d08c5289c30c6433644db85c60ae2262cc4d1246213c26244d192ce271a263ca890f061e82262cc4d0dce2e3443744c386ae0d4417a44c1981a239a25cc1ab0aa512ae180880d1096201224fc2b919720aca24cc443087e0be224ac235189d12265ee8b99185d1216480888312a111de56f8ae105ed11c6266862a87cb290423843e387c60f9417a4471948a0bea237c15302aa0be2236c6530c3d11a64f289e905ed116e1ef83dd05e90f4e1e983d105e9) (ReplayFast.packedGroup 6 0xbfc45287530ab11a364978329151e2e645f78c2e8d172e94384465f9836208a2f2cc1b0ebd165e6158704897f30a45fb42f198521fea0cdc2f103350c8e25f832280af12fc02b40558bca0152050c65f014106c634581b082ef1a2c0bb434186821d721b0c3411c1e0d843478e2687d30d041f4868d1c21147e2cb851e8d371a6c28f47598b2e1d623f3c69b0eb11f9683e908c8fab41ec84647cfa0fa422a3e0d07b21151efe82c906a8f634164834479da04e11223cdd00720311e6680390168f2f401480b47959fc63fda3b9cfbb1fa11dc67de8fd28edf10447d2437d9e3a0df23b6cf1f06f91dae77a8f088ed33bcc78447679dea3c2a3b2cec91dbd1d8e7658ee08017002c75c476180163ada3aece0f07d10d063ae83411bcd1d766f18dfc87c3437c1f04413a1ba0f821fcd0df21c50fc686e90e281b3036475043ab81b23a7a005c0d900163a8a1a5c3ab1d0d03663ae83f108260fe406c834b1c9d1d761d58e8a8eb70eac74443e1a1c20f8228ed0d30a39147e861851e8eb3430428f46c3a17e1b0a3a4d0bd0d85165e84c85968d37425c2cb4691a1261a6a33bd0910ced112681a8448885740cc215426ba06209ac348903c84d709ac82447479fb21d167e186ad9f5a1a561bf8f9688233da420843fd9ece0ff21fbcf6507ed1a4e7b083f486ff108c34986951ebe0dfc7b746958d2a3df2349c6931f150df6797837c87db3cb41f643cf9e560f3a34bcf270761108e3a184230d2e3c943568f348d2f1a5c7a147439e1e1d0677d87379dca1cb6768872b9d7e1ca675483fb9d2a0fce19e8e8087d338941b0433d8d1e0cf41fd83f31c8e388c1f4433d867a39ca347ce0d0d1b378c6fc43599aee0d62226cd7506b10f8622683e10d1a43b21f0c3e121e91136226868f0d1a43aa347c3e121e5165e2cb90ad0d1e428a2cbc597216d1a6e34d90ab0d1e428234dc597216919de33b90a90d1e427a33bc59721651126224869120811126135904c885710ac348903e885709ac8254427884e1a4481d442784d6411a208c411084e0dfc7bb44278d2a3e12208c6931f250ff61fe841106fe3dd2208c6951f050ff63498f9087ef0fdc1fe837f1ee50ff634a8f8087ef1a4c7c743f587ea0fdc1bf8f7087ef1a547bf43f58d263e321bec37d07ea1ab479e43f58d2e3d2a1f6c44907da1ab479d43ed8d2e3d221e7c42b079e1ab479c43cf8d2e3d1a1d8c42707621ab479b43b18d2e3d121d5c3ab0822036472583f687570cf473b436186c20ff41fa83ed1c910d8619e8e7486b30f3c33b835907620d841d5869a8d53315c32686a88cd30004334466385fe198a2bfc6350afd19961e286350a8e32e431445f585fa19922f8c2ff016e023a2e2cc550ace17c22c3c2ff012a0f1c04741898602076c0d481888013002461c45758ef6161a10bc001042d15ae17f8558876700242ba43098b8a0c242b583b30be91c9e21a8ccb086d1c963c8889d07011c8e21c8c8908651c865378d0114ed1c7e1588cad05691c7662888d319ee2342295cc5501f6044429541c5860a159c0d1823f032a071238dc6291972188a20bc4170299140e2818c54819f0c0c06745538aa6315a38cc8cf18a11c5e4668c508e2b234c6284713800e2542388c00112bd1c3e5968c568e1b2cd462b470b965e315a18cc319184d1c1e5958c568e032ccc62b469986521a6237fc3030ee10c2e000830a8dfb02ec624875a8df7000c39146f9860e2afa293c52718a91bde180818889930c1c26446f385fe023a378c2fd006908de11b8c4e869f00141a7452f8a5e3152292c52518a91bbe2958c548a5314a462a452d8a5a31522aac55518ad15762ae8c568ab7156c62b46ed860a0712370c3090be908ce1198c4e842b0854626420f841e3132042c003010908461088c4c8427084c62646d5860220121cdc39b18a51b064378c4c8d3f0ca461743a38746314a1ccc39918a515c60048c3887df232c62843d985fe1caa1a6c0090d3d06de2b5857118c5013602686ed189903661f780d91c5204ec70f8e211c561f7c7058e0f1bf60d346ef80f11bc1036636083d91c1606dc36080d9069a37f46f183cf0cee0d641d883610d360eac6ba8c791aed06de6fa8dfb036e0d3206ccddf01b2378201bd009006e402a106c20d18991b4e1b2836b05e91b4607680e905e91b3e48e873f0f491b365368d1f14e51b2e62781a1047e08ea364c4d905e90e766298399073a0cac363c07705f11b165bb8d2116dd1a6e34d8d8887b30f64709451f8a3e432a361c51f21911b061ec8e1486b30d646da46778cee371235fcc5111f2233a35ec5d70b8a318a35dd0a5173e429a1d7cfbf075e3f0235cc3030e7a295c3b846b79dee23f477c46b598a223dc40988d28d674024523900a89770bbc25d87d3028d1ac6544803d14de268417b46af93520d9c53746ad9e660bbc79846ab9e0a3bdc65d8ef88d530cdc2ae4097812e02341bb46a781de1a1c15d42398472313a352cbdd17b23192351ca43147e3192350cc55063a1a7631a852689831d5c26045578baa07342d143e793461b7c4e343db9096214417b42ef85de313a1ddc26904ce0bd21cfc39f18a50db6429885505ed0d762ab8c5686b7176c31c434785fa1b4a1a2c42d1ff10d0e41488f711d50cfe4f789eb05ed053e0a48c89029d0cd6220843d18c5))) (q (ReplayFast.packedGroup 6 0x79c0f482f4931f12dc54f8c53066e10ba4c6c4b50296052405a806905e9262e1198caf047526261e084990a65261e241853292fb38843ef8e1e91a33f9c22288d092f7078416e82b692f324b436043f386b20dec74983f292ef2a143c08a6e92eb2a0453746d78dea1b5c1a349739f56314c7e68fcf12e30ebc4b7cfb31f2a3e723f2c6bb12d6417462a8fab18a63e7c7d98fcf1fc23fc48009013204610ac82b90650fca418482a826b203e403c7fe8fed1fbe25b67e48fcb075e3e5439b47e5889a41e446d87e50eb21a444b4c51d0e9207d44b4496591d234344734341928222a41a0489991323142446cb8d11191d8647c874d11d5002e1bd876112da3a4443e8965001525b61d5800a90fb091c73e46bba09e13b4828437b98aa390c72286bb06f6314235dc1971899113635d8c5710fa313a1acc3590dd611324b5d02d20562a5a4b4d0e507c125961a580d892c71e243a883d8916f035417188b6926f03540ea893685171b7c1f3828b1391075e0eb85cd8b9a168a272c5f909c9257e5e38bc50e0d017602e80250de10d6e1ad8c5692bb19342c545df8bbe173c5b9495b891a124c631495983c2078c5b84817847e205a4abca8b09061c8243bc0d510ed2556465883d05f1254e6058ad717ad254625b8a9f0871253e197843f0e4525364b089810e21042e25b894b05c61bc4210810b05650a1e1438700929701ac6294949890611e24a2c337095210e23c6c7890f1a0bda49ec2f70bda20ac255493780d224c601f86f0925f0d2439f840692571f643718857124b33d43d148698e9a21a2490c7db0fba319248cc3490e7e14ca02dc02500b61bc2488c5cf0b4515ae3a8856a920f24b43738506920731343738b8d07b60872480c31503dd23fe4e4828b138d23ce37586e70de2075462646fb926a24b415981c91899087e1f7821f0e3107be199830a83d707bc0f5879e815715bc37d409181560242143c2870e0d1f8e321862d0c551f863f187e118c9239606382f891133f7c7f990011111210e42189ce876b0ed417c48e38c9e18aa470c5a518c5228616e88a091bf41e43f2887b11b7421c844852120da41ca46bc9630e21095675282551d4d13f662b81a30ace13f246ac63b09c1234e62888f90e7a0d82468cfed0e2f3ff4807436198a21c5c681871886831d44473413b868204ec1b048cf9f3a3eca43fcea510fe3a9a466cc4d0392156a465c099088614ca123cea5048e3a9a227d009089e402a2adcc4d05f22014022883e86bb315c1ae8cc90ab523268309072918f02e40a248c39d9e3b5a45fc2e3056522f65c68b709177259c388425f86d20d8c17a425d84ba097c17a48b985ae0aca45bc2c103920aca163cc5111ee0b1a43ccf5b063e3d722b1c56310f1130616282bf18c5086660687570982086447648898f361d7c3ce90230f6210ac44448b391ea22ca421ccf31399199e47b8842858f314416382c10cce204c62646e184a61b8245ac2e3028922ce47d8c6491633fc4456d0012025024604886f2914b0bfc17a48a385c622860f082ae911f01ac40c488d87b62dc2445c1ad11cd22263e0905710f622168328881a0ee421a22cc45905f121f685285df214d21ee3f386910a3a1d241f881f5082521e62b08c6290ef0b042f7487591f20bea439c2e518c521c61b48363077521be3728b8d1392345c4e5486d8e6a0f62435cb8d189921a647c88ec90bf23e43a788ec90b71cc41ec42b5855e32ac15a41f38dca27240f986148db3259c42d422b8db20d1a10dc22b043623ba42dc9c703d6273a42bc6e30fb21e9a426c5ad0aad17062e085a2908f2a44373884484031f6410048458e7e24b43d040e1857e0b5424f40dd81ba038417a4843905223ba3fec2610ff921065bf8b7885470a8c632483f989a083c64f8214907b0c6c21f840890771b741a34839895a035c23c4837909a212417b48358dbe0d1a276c4ed15ba315a2bec8290af920ce48d8831909e2452417c74d11f220b64788d0911d91ff607187fc904b092412784988053313c01484948d93135c36448239816315a40fc80f100a0264299481d86220c2a40cc03f01c2072c3784817832a084a40ac6530c3e0996132826305e9204618a830a901f08fc121849890170bd40c784df04c6201e0d386f689d713ac27482f4900b08fc12182f8900703bc25684789003137c3ffc6350c551ff616e82c103920aea2cec59d18ad18fe31f8c548ff71e1c1ec475f888a404a244cc570ac619142ae4329950e0ca449784888ebb417c83a4753a0be41c2213d053205e109a3a3d00d20390fd61fa8ffe8e8b3fa47ff47439fd23fea3a0cfc51fb50dfe1bf8fae8e6f3e647d746979f323ed2349c6970d251cb677e8f108e573bf478b43fb87f63b9a394ced31dcd1c267698eec87e70fcc760433d867a3a72356ce831d391a5619e8e9688473a0c74b43f587ea1d1c7f543f587621d147ee43b187621ab47e343b186fe1a547d8437f86fe0ec41fa84231ec50dfe1bf8f9a87631c141d887431e511c1638287411e251c1634787371dfd1a3e1fd872d1dd10fee1fd872b1da90fee1f987291d850fce1f983fb1d590fce19e83f31d310dce17f801307a60dca19ec3e9067a3a1201ac00f001a0bf403484c30069121625b8aa6811f0bfc06d809504be023a003c927000e12122acc9ff0e62) (q (ReplayFast.packedGroup 6 0x1e2c17b4b1b848a09046314b198e660f6258bcc6511f62c565f4871896272de46858b6e8aab315c1ad85db066e33742aa4b0f87762b1437b4b0d9fe2421c800907720262ba45234b099cfe1ab46268eaf1d62091c74884228b1b16341594a4b867e292a583cc110ae12c164b3833f0e212c0e00083ba96030bbc16e88ec906325043bb883095ff0db44a08ad58eee24524efc37506ed17d60bd85f48ed707fc56a42538496094c24c45f587b617d215bc2b1192a0ada3b3c76b0ece3bdc77c8eef19763b8a4cbcac50c6a1c6a43cc2af0f090b364d38b7083ff1e8c0ff87a085470b3415147bf8022005c1c58331095210ba3d8cfbf13be3f02224c4490f7d0fde22487b0879f0f3c1fb43ab87563aca06cc0d91d691efe4cb87be8823265c83343fd87fa21e42088fa695bb0ff47d14a1587fa3e82215d025085524d60798adc8bc7178c627490198a224d229cca150a7119760be865c8d931b4c17a86c914b50f2e1b183cb12012b465688c5095fb03d43c24817902e313257dc4cf12011bee48e86fa8ffb1a1c3fe47fb913a1cd43fd4373801a0dca57cc63f17e924c60c0893081a7019c06941ef89d207ba2b4c5850ad1262e26b83c3062a19a23a5c98b189d1cbe44a872f0e960f62487c8990676243c157409d86920272356c75b0d592bde1778941093d2bd6542877914e525161e0894494cf22545334af3934e269417b4af1829a32540a34aa785c62a9a577cb8d11fd2bb6342862095d71b8c4e64ae9a04610aa573c4ed15ae1882572c1df15c301ac3784adf971a1b9c4e3481190220bd2566c9e715992b7607a82f495ab23fc17d4ad38d0e189234fcbef0d3d2b0660a8ac118ad2b361b88acc95a3202447b8714959f14a42978197171e1b02471c26111c52b365f18acb912e28a2564c68714f52b1e49882f6958b137426f82f495871ffc40084dd05e905ce628817307dd2b0660c8c0d0e361332533c73514cd24f62578478926305f40bc889312791e7607380eb05e9052e0a58c7d02991d1e3ce87b081a7034c0e58930877b1d1c1de8c6280df01bc6274321863e0c824ccd00f04d7266480f826a8d5f2a0435742579d4a095c7534abf80da108255ec4251ff12aee3d28cef0f4d2ae64a08914914f22a445382f6956f38840b08e1e956b14842bc8c56877b3efc1de8fc08e8f3f047df83b918a50ef61de8c52884f1d1c2134ab3896a01b40a64ab198c617241228494955f26941b64aa993c209e64d08278954f01b40a34aa580da313a313c62119ae189a551cc4f03c2290a54ac7930f2217b2549c85315b62dba547ca8514f1069662b8567034a0d72546c8950eaa216a436c77d0e62225453341d183a2075417a465d88d221b20b9cd0d0cb905be2b1816f02e617fa541cbc70e4124e662686e712721b0253fc10105f1277677186b71dd63c024bccc4d0dce25e2442c691132e2212340c681189d1e163c289dc94f729dc67f8a6c94d7314449686b493f727dc4fd82f694d326944fb8a6e94cf27ec3aa83d883df0f44188835103dd06de0ab8159036e11ba470c5a911c11aae78386ab1dc63baa531c3c50ca617ca530c2b719220aba52fcc53073e331c2f54a5b86620f0c4084a59925a293a52bc0eb0de125d64f6897494ab1b6c1a34a4f95121b9c3d14a4d93da292e5428a6e9037039c52545cba0fe42042bd85ca841f3134160820e832f065c40d8c4c949702d437949fd81a2034c17a45698ad2160c62b82f9169227f2524d087204641dc2158a47932e4192522c3370e45290e2ea8376948302ec2194a3f863e289251dc4b7087128e66608404946f1e4c3c882f694630c6c5124a2f828a323c0a34a2d95162a042024a29981a2f5a513c3390e4510ce21a8cc7086528962048c830805288e18d82f8944325044734a1f896a314a50cc0b90869276662789d9142b314c62780630baa17ac03c85229423247439f87a09413227c5f18bd6940f22ac6058bd6940b06a42a949fd80060bea4fac9850e2127ce4a682fa93d3313c11b8c7d047127863c189dd951229ba4ecc06d0a7127465458a810801270617b8477130a266c38849bf85de23ba4dcc2e906ed13fe37384fe936731340cb8210936305240408144832f065c62a409b942a026c20245c182a602bc0a545a58b4a17024d7c26108d926ae1e080e309522522301c7d70c0525ae5448a7091bf055c0ac8c629113046417c459f8c6a167a037c06f18a50ffe1ff8cd308011aee62781a3047e08da226cc55089a237a1bdc44d12d61aec7e78fe11f9222221a5c37b1d26313c6268e7f048e0d2c74d8eae90f7113443d469b889a1a6a3cec96b0f39109e35d896b084d19de226867684d725ac135475b86f61d6a349c8790d250fde43c83f687fb21e41fe476f90f21dba1d5c37b07550d661bd834a867b0d641bd833c81b30dec06c437f86b20dec43c837e87f70dec1ac83fa8d1f0dec1ac868e87630d641bd887907623f6a34ac35906f61a52382c37b06b21c121f4c37b06b20fa209dc37b06b204ea3b2c00b0ec91d8e005876287eb0dec43c835907e91f9e22687e68a3f113428f4759889a1d62348c44d0d211efe35d87be8f631aec3d8442b92d610aa224c96b205211224ccc6bb20a9265e35d9056932b2a5434f4071841a01c4109499383b6077c17a4991863a11fc1e0840083cf) (ReplayFast.packedGroup 6 0x31be174839298db108c2f44c6b8efa292a634c89512c50e0644a8380874f0e9c1a74c67816a10ba630c8392101317e07c880498bb1d1c5748c0498b717a476c4c59900a08ea625cb79171e149a624c5e90e51311e1e089db8932195a3d8cfbf1f821ec44ed8c64988b19dc621c6c303e931067cf8fb2987f3f245fa8fec987b25b45fa45918b222f5a61dcc5306560e9c1d04c39811610da61bca6f186b03c42f74c33800a19ba615ca47217630aa616cff91fe630b232bc439086a0cac32b4c319e2a0f3a444c43916c62222617c331085d30b6800879b0ebe1d1c57487c1148e30ae83b90870d221952614c16b18c52c66198830a914f2154453836d05fe2c642b582f5017603b40a24c27971e2de2382c7050d25309607480b5028930163e08a471103220443d48398b06161417c45c18dc62722193cfef1ffa111480742c998aa0f5c41c848708fa12b406b8c4d01a604846028b1b11be0b6c16482130296170440b855b031e02d419382f4984702bc0a5482785b60522404c809104e1b52131c263100d308662b882916961c3a60fc8130e3930765f18952983702e45174c199502267c53c4bef97de2fa4632437f86fe0ec43a08c13875e3e52604cc63090e1a62504cad718122822607c7370e81301e4b389f4980b0f5c25681210f15294e52983189807224c44a82f691af260446b4831915620c2600cc4d0dce2e3410e4bf981de228a236c3d708d922a64548bf897fb313c2ea8c5283b307643d24bfb950a1e825fcc755163125b67d58c531f3e3ecc4b6456b8e6615aa3a5c1ad0e952fde18182fa97cf2aec3d38b478dd6083202cc02500b1042e085894b11e61e825a1cb43168e31925e0cc5717ce0bda5d4c7810dba1e825a6c77d15192ca644a856a85670af416a82b291730af445c462d8c5a19043144b27a0da41cc5a647498e9207d257ac62d0c62318a53ac779153e29d2412c9e3153e2bd2226c82508990dee593882506f51f964128b270fc90fce5e08ba907e521ee412887a8e832c9c3a04795964e1e5213acb2704e90cf65d4833c86ff2ea45e0837e87f72ea45e083fa8d1f2ea45e0868e8d2b2ea434a470597522f04382413b975204ea2f4cbc10bd11d965e0876480172f040058ec91dc10fd65938bc117522ca41fa451d904a14720fac82503e92fd65938fde97e72f047634bf197823b125f6cb271fc12fae54886eb0f412f9e2f6882b0e0d2f9662b86e30dba0bec2f6828697c318b4321862880b301643784bdf8c5232dc3104bdb8eee2f5630187aa97a71fcc3cf487591ee21d25e8c78314dd00d60218034815b02b40a346f7831e1bda5a0c7190e3a18fc5a04bcf80862daa4b4c7831229048e29381230ddd048662a862d0c52048429743b197822c9c5d48fab07611956412875912d119163228655163508ae37a822a979b1ca4395c72b079d2f2e626818f0b6e0832419c941112220ca017c02f00ea171a259c4b30699085605e8214979331341608b8f18aa205c4664825904a315c8668c17219d2096866865b219d1d8e5e08ec70ec51aae77886aa84a7209412983348f531e9467887a89787073c6274807831e201a5e0cebb11323af25dec635079a18825ddc3d70ca62e525dcc683079a167a4ebcfbf13ae3f025cacb950c3d2ede0b38146976b01d417c4ba1a0262e825d9ca4720ed1ba63298546878f1cb4349404f8dd2013c626408f816e0f1c0474bb18e86109a5d7c2df01de0ad25d6c19504212eae17b89fb0e210fa61f48ba99bbe03c46f04b4f9db23bac5a745098ca614225d3ca81174b0cfc3904ba3942a3eda5d0cae911092e7e4ce89a305ed2e6617a8b97816e10ba5cacce10c4925f644d889d05ed0fa61f4813b12fa382a502c6dd13422a244e644eb98ae13ac19b8a048dab214c36a4b938f0220ea511ca2309322e4c17c4727888602bc3934b938bfe0d3a5c8c3cf1e023c525c5c3c5170910c62178cd308612e1e468826a970b12644a78435015e0be25c1c18f0a4d2e06200808908110f3e59483ce8d272ca434943ed96520fb23b6cb290ed90df6594837c86ff2ca41bf43b196520ec25becc550c6a13342974b758ef22a2453c4327864e0c2a226c411089a418482e4b6d85ba0aba5b5c0ed00ce1bc25b4c62f0c662c6a2a9cc57066e1aa40618552966f2a2401c8b3714dd2d9e319869891431a144504a2993f228a25b1c439010610ba5b0c47f078211e25afc06b11e52d5e27383010d912d5654886e70f412d4e03688b4937f1ddc48e891491873c1435586b7118525ee036814e8b1b0acc2c689be914325ec64888a096a33a944438ea6969f3c0c7668728969b421482e87528ad341fc8408b4b0ad104ce7df8fc102660ed25a2c78d05ee268453a4b418a4e065e0cb8c50967f1a8c37c40c5818a14ba59ec99f15021c8259dcfbf0bf23f0259ccc530bb601b41cc4b378f020dc259ac82b0da925d64cf897496672e3c4cf8b7096631e441b64953912e254a25ccc570bb612e2597c0b9095a10ba596c6350c4d1fbe3f886e30f3d1fa63f487ef0af12cae5ff88fb11d52ca679189011e41036606c8e931d352c9e7eb83c91fa915a683f85692101178e2f18c5296471dfc41d4b1f8efa0e020f6c1ed05f50406629832b087204041d04b1d863614923c5c479090e11f463144b998ae193c25c47878f0e)))) (q (q (ReplayFast.packedGroup 6 0x13ee2f187bf0d890b2658c881481bb314462683cf02161fec62b83d718aa0b2c60e8c4f01ba0b2427684ad17c2314c243c0d70bc2172464088df08410b2e2da863105950b2606e8c4f18a6178c3fd810b079e0f5c4cf87f516f22e3c3628c4d1786035c62b8c51183a31542f085c919020b2406b84ad07ae33841a382ff016a06fc0a5833918ce190c16588de85932f84164836906c6121c6268c5118aa0bfc17a818f189618c446f8ab301761c92243c36d05822c0c1a7c2e305750b2e24382cb0d310d1e26f881881bb313c62b8c51183a1fec08583cf07ae267c2f187f51526224462a8c4d1282216406e84ed15b217b45f0878706da07241608b7301ae314c5c782fd07ae267c62684a90bc2172464087ef0bce0aec11082d5041e084c3c5804d031e0d8c1a382f50dea02443968005179103763fa8c57189e178c3fd810b079e267c62a86c516f22e3c5c48b7f18a621746278c570fea314442c85e30d8a314c64083cf095206fc19c8c1d0ff6042c1eb8c55189a137c453810b079e1fd462888590bc61b141b680010ff60f5c4cf8c5509be338462981bf06722de462786430c1603742e485e109522e3c6268bc30582324415d803f04420b5417a82130f16024427d838d17920d3c2238c08914f0ac4217807d1031217664085c90bc231345e18c51183a22441eb899f01c60b043f78913120a0aec310822105aa084c57a8197060e1c744598a81154229e240ccac504be2062403c1c7100d098e254865307220da41b18b971732071c131480b91be05223fdc3cf0d0d1efe5e1885d05fe1fec13180bb01a61efc405485d89522f0c1b681bf00020ce45cb826301a6202a131c36904c6097a42cc7510ff51fd6626810b079e1a1c45b8c4e8fdf21c440c8c8518a9088e70f816982d230a20dfc85306da2e7c45d417390ea237446c82868217042c62b85e302e61dfc489877b107505ce628810b123a1cfc54883cf18ae2fac3d086dd18aa05cc2768ad715b217b44be83d90d0e02ec5de82a1052a0a24152883f165212b40a28223189d05ce628810b1522247439f87a118aa0f3c2f183d70d0e12b44cf8b79137605cc130865301722eec3fa843482e73144085891d0e7e2a443d085e3079e05cc07786cf0dc631543f78c4f037e314a3f7cc5118ae1fbc2f1868718aa0ac45de8c17112203bc4cf84ad18aa1b14627890b05c6199c42c894d18a60bec3f6897a90b3137c26e836d114e0bfc4a58ac4907717b436247f597c6336450e417398a22a4436787db0fba3144448891d0e7e267c5ba8b79154205ca3f7cbe3140d05ce5c48b7f02e51cb6417866705f51be667c83428cbf41741bd45e7982e302c158457198a21cfc3fa87f702e506fe4388b5f190905ce58b8c508217313c4cf83cf18ae178c2b88c4f079e315c628810b02e606fc64341738d0e1cfc5488c19096e05cc60c873f15221cd42f686dd0f7a1e9a0b9c0ef05c61bec5d485ed070202ec5a98c528217178c4cf8c5718aa31346278c510e7e2a441e78b79171e2e245bf810b01e229940df877d0ef212b41718687056a1bec487826104d21be4210820517fe30442cd879f136a05cc459865f0e5905ce628873f16822b14479836918a5042e4cf85e316f2315c62a8c4d189e0724628873f15220f3c60c810b18322dfc5c48c510e7e2a445508a9b18a61a1c0b9889910e224a464288b318ca03d45af8bff0a0e179c3f7417398a21a1c60e8c1915422dfc5c48b8f189a0724628873f02e6267c57e80f3158a2cb2085c0ef05c61a1c15a86fb18a621c40858c848ae32dbc644868718a21cfc5488c19096e21644cf873f15221cd42f6883b0dba15c242cc0ef05c61bec5d485ed070202ec5a98c528ae31ed43d34205916a02ec2108c510e7e2a4462b88590ae20d0c10288f911b20a1c5f28bd310e92166628873f1522108445a80bb0686081447d88b30e5a166c4e9865e8df33204629465f94a21be2102cc4d03921c740cb82050752216432f885c8fdf2c0437d42b187ae2e520b9c2b5056208844808beb0f5226cc4908be902e51d8e18281328e5b21d43f788b28d2724843d443cf98ae178c1e78c7d152a244c362466b99161a4a2e5d07f210215e42c285830cd50f3e1e78c5318fa03c4540899f0e4202e453b84b705be05146408c4e879f3c3473f835901b22fcc7668edb1502267c3908e0b02762c245f88ed70d563c641f68c5113ba3c541e78add18ae307485d86b71dc61d8c3b3837d07fa417462a8a77096e31f4078901b20da31348478c531f563edc3b8897317da1e546278c6d0bc232045a98c3708421ca405782c3057a1cb4349896d17ea30b483f90810b96160c2c2816505f1098e56282629937071c1314c9985d2051264bc2610d0e2e5264ac29f05a61ee42424c938b0614ba648cc4d1786313c41f822105750e9603783a4991f0af415d4c8d958a2ef2645cc490e5932263be87810bd93216134826707762b146424c878efa17b2377c6ef19c21492642c45b1631320e83b842b148d07660ec87a092531cfc3ed89290f5131b673f8c4d189e3a4c1238c6c98ff201441f4c7d9502267c5374c67895a319a63dc3c1066a10e263cc17102dd24de1b4893698eb3c641f64a7f96c601e453f4c739d5e2fc25ccc38b173131a65798976972f0f7c5cb47358e6a31a2638cfc917e9) (q (ReplayFast.packedGroup 6 0x12d40f088b5157e04dc0a98538818b0314293447788ee2cd2630c78f109e314448d890481cb17ac072839898970ce41cc4bed85de2fb2482c94112092c263c7883287ab0f545844c37815e051a616c2750f2d30a6176834c9837068417c4c1790fe2d4417d4c0985d62f3a439c2d510e52d0e4d48a8114ed1cee5aa86e7149e1cec10e861503db23fc0f640ad815a2d0a335c66b0de92b564918ad497fb078434485a2849b093417c48318492318a0c6c18d033a20c25fac5212105299e3c88a6697e71cfc27f497f92fe1c425f8c0c3018e27a25f6c1ad06ed2fa617786668aa7315c3268552974301b41748ba091d323a468888ea947b1d5c1f28983182a28f21cfcaf314f103ee06680fb073d2f9636b82f697a7192c6314bcf8c9612ca2d8c5b10aad2486118892089d7315c32684ea975f2ebc62b4bc9819a03ec1cd4baf8346159c1ae4ba1896a306a5cbc063075a297a5c9c6e7171a2e7c4e34631895211e213bcecd1dae18c4628427384ee09cc5bc4b4f98da2d3a5a6cf0107d920ee1b6883a8e1b071417c45898e1a34242c4496d982a25b23f7ca471f6e1fba510c6e30fb21e8a3bfc77f14412d0e0b382f896831b8c3d14b2f8036006400e855a965b3f343ca4b29878e1adc62840dd97fa037258bc4cd0c9a188a1fdcc5107f61adc1e34b0f81de17ba467c8cf06f52c3648082c10e7e2ea2584c36316312c1613480e70569277603e842e87f304cc1818b3a850f3b5c4ee421b8e020a1c10d82fa87c30fe41f04b03923a25a257ec78f114d0536057814c90f70fdc7fe87c110f5088e1118e2095a3403c215434f81aa0d3a567cadd1f6d1fbe7e687ee9567404421547638ec62cea53fccfb11e12866710859b1c3d24463298a188c631c24318441381a224421f8c3f1082529464ee8c308dab065c36a4a2195221b745084a1d8e7a1d3c37f49c599c6188249ec353127926ee01a81ef07750d3e16081c9069d26d609d842293433f343ba487b90f6403c4cdcc83210d25f644889be92ef3e5437a4973878a0cd421a4911816a053244ed00320251bd634b86f51f561cda0fad08303e921768018ba089d7004c00784ea9063005c0098b0e904f266c0c08b049013248c418426382ba098a3b6cadb113620221fec76d07f90df61be83fc8edf1db43b7451d86fa1dba1fcc51d07f10fc628e83f08f2b2fb43ca480b97da3fca3bacbed1fe10eae1d58bf281b303645f943ed9e360fb239aceb117e1196e32d8c1718ad1bbe0858ace8ce3314c25b806d0bd517d60ae85f48997132c0e685ad12210b3e48082ce89e713b427944cf93de1cd2243c4df19350b2e33882ca87971cc459443a993422e4a1cac4cf079508160cb83a88333065c0cc41d580de0e52090c07f00f6027201ac1d50069037606e85e318ae081424381208cbb17b442e4487933e2a543c9879115262172110c6ef18a9048e46f882718c504866288c53189e17242f08c8118ae227456b8c5515b22b6c276820518fa1dd406e8c4d0bc622444bb82cb114e035c25789730cba0db42f682c116e60bf45c7812107c6071c0c78213024608844054121895e048424349778d0e31f232ec15d0cb925ce4d1865d173d25b641588a8913b178c06e8c57040a1b144b68973113a31424b9c5e301ba315c10286c510aa25b4628865d8eaa19724b6c85310aa21723bac2050f061dd24a5cb43210122a63ab8a208eeb081462b80dd0bc6267c6288a91123a1cfc50886dd0eea2a4c454885c86170c94185492188de05221afc35f124124ce48790869253072c0e382f49243072c5e7490f98c241fa056c1610159241644889148e573c0439548598f823f3443d8bed16190816626820510ee313a3e1ca9f14e50816627820505ba31340e480dd04c21f0c07882af0d0e20946298c8118dd1f0e62682050fea31f2102cc5701ba2a4462788590d0e0814628873f05c603bc37d87c291bb273469089c48f872d345d485ec8eeb2a343d086dd0bd9081642c8c4f01ba178c0778c4d03921a1c17182af18a21bec44c88dd18ae1dd4532873f182a2a444cf8b4d1752314c64084af0d8a2de434f8b7f04091dd639f8c150eae2ca43e1877512ca20ac42e48dd98a21cfc62b8c1515222a343d487a10dba21744158ad1050e2f9462986030fda25ea449c82b112623aa46ccac50c41216662b899f10b203744cf85e318a231f453d8c57133e301c60a8b4d0f0228cc5e0485995b621644bb8c6a91771df445bc78105ed22c631a8626914f2a7c60c48818f82220242ecb9f180e0bda34fca9117121a7a2f4c5e90e11216656d8c690bd91a7e499869e90332a044cf8a768077267c54f803a8feb1a1c3fa4815953e1e3453947fb8d2207d23fac261175d1fbe5f688b115d11c5e38b842a8be30d242f847bf842631dc108478b920220fa1a5c34b17e11e1e5848bf08deb3f2c5fa46c3900a0842318c6b71e01179e6278e93048e0ec2297ca7f087113ee5c4893313290f3e1f488b71be90e5e71081671c3d037606e8c5283eb147c33b851d0d860fe40fa83e081bb03742ed8c4e85932b5c5b7410b82163152131c17d18d5042e2978c9f0a5100d6075803481bb0f3c06e82630216314c1eb8653165e035c1cb8c6f189d098e06e8c570fea1fec08583cf18a2313462983d7189e194c62a826301a613ec2768ad70591) (ReplayFast.packedGroup 6 0x2712659c5c30ba6318a2abc6d30aad326662984b5066e2ce2625cbc30bc6187a0d2cc570c9e13340d245498a920dda10ec90105820872603c1ad15452f763e488ea97a709ac222900e883f107c51749c5938a18925e8cc55099a2e6662a82f90bfe32aa473c1ad0356239a5cbcc4d178620fc4078c4e8ca3194c05c82e90ca2051c04082f897071fa44a546c1989a20dc3604b7386e222f2292c0fd023214924e7c7310f511afe35f89ce9687190c5e94b0d989a065411f87be95ff016c17a4a7f88122a2c23f8bd08be71a142f943ab87563a9406c83591cfe39f46598ea6892f2a5c24b45bd971e16f2028c6eb00a1116622c8c5494132dcc627483584f220d2056c7df0159279e4558afe8023004464c447782f211da0c3c185030d07ce0f98c4c93cb2a0458648a793c6229a4bcc18112f116660ae859892fb27e41e48c388c3f187c627418d86ce2d0a007c00f031916c61aa85b092a32e5c629488f928225f2435c9e5180d0f7e4f38a08819f0264067409187be09a406d80908ff7280c3fd484194fe23ba045c3dd01151f2617787c8904f12dc62544fb86d2223a239cbdd09f511ae0bd8826889f113c8044467803a0064126425d8046007c12642139406216a009cc4f08ce11d400980b905d205140368c52802709742398841197a0974627847308ea26a456b886b18a6084c65e836306d2004c17a846a90d72db44ac81c910d521065dd8c5488d7313c4d48ad7117a31342438c5487672a845ce83b287232e6c4204013997e084c4d48cbd15ae22f46268c4f08ce11ac5c1825d08ea02dc23586f300260da41b18cbf042626a465e8ad7117a3134627846710a6215427380930ca62dd401d895117320b741c84b8396de178c16e861f170600ec32989da872320141c88b7297cf1e944808be6997f084c4d48cbd15ae22f462681c9189d32f66278c570356196462a855518a5097612e836918a5097612e836318a532ee5c78816996f20143df421386ce314a038c52d00e2084a2c8c6a50b210e8e1d18033073118de32d8636996b0c1401b43a198a60e8464083a299630c7c0854caf89aa21322bbcc4d171a1b9c2bb4979989a0f6c5c68978910f221c30a4cad890211ec58d4cab8636042a22cc839163a0be2227d00b089e1162472c1cd189901c603888e48cc30bdc5cf86610dba23fc30187a28b8317046284c7980c612520b7cc4f05c619e20b6c16f18f205b42ff4979901a25e260dc4af00da26c24d1c483012a100235fccf11395170639c86be8b33268c1b68b228a530c54294428385060a444e74539989e166429c830305f617e42e04afd93c62bf2196c32d18ad2dce014823900c6306a018c23900620dda277c4ef16e5329e5f68ca3995208ca650c443080919a662985db00da19a459c4c9f896a051a621c3d7192d0cb619684b897eb22cc448882c917b213c45e49638172191a457c44520250dbe00b801108b6194c2174229896e12b45384225845208941b747fb915e258a3aeca891255157623781b70ab91cee62b873b05f119de62187fb0eba2fd433b4c9d93fa0bd4033814e9907267c4f0450d80f214324a8c43f065625424f4cc4f100a0be40d189e8938327e44e04b83847e068411c4b27970631520a6c15302990cbe62b823f048620141978c8293ab313c0e685d50c3d1fee836906320e62c9c84487fa93a7314c2f18375073219a6666839a89c7138c277cd3116e10c4618884ee85070a0c149870a86f327544e9837889df130c58c408b89de19a2044c08900fe10d2040c08b010210d25d2caf31749326e17a84c31933264c5704a399472100a461ced71de2230a4b5c99f12d530e600f8019015e126421a4af1815e30e45784c9199162bc404580870805322e03f80830805322639f8a850f491f0e3bc87c2906b0bdc3c68834819f110c0578153019d321e18e840a990b2e3c5c6821296c70cdc5b14c839112167263bd0870cab1a4432a4bdb895e03bc5a94219928208623f7d087142a1fbc83b4187830e1b8c5ed4b4f969e0fb2611c1531845252e4a5907e98d702cc64c47bf8f7e31325f9c10f022608325d6c0bb028d2bb618d880493e3314c1cd8cd1074120ce1e289ed0c9a18a212ac83303923132126cea51d4e313c12a824c8f9302ec3e4814490df2474628486585160bea01dca8913f200ea431c06d05c612d40a448438932289230fc24300c600a2293cc4d0932203c5d642c78bfe158c02f82db02c605220ebc5ad03ad04de09b84d518a904de293835518a20d9c5f989a915020b1c3908a6f168603c46358967108601b425b85d5157e078445a8153026e08c449083b50c3d1a364328863138d187e195839a858f149c1b389ef13d620dc4f689f106aa31443468bf312360d941b589a90baa224463581e10262241448a84b70d0a0eec5768ba105de0b4c30f863f00da035451782bb0cb6234c4908bed01760b1c00288eb05f60de44374c6b896a1e3c03680f1146e22d41808c6693ab22cc4ea837898d31e3c48240f981f20e6a633c0b50da52d561da832d07351cee2ff855d865a1572399ca910dce1e7a1c5c4a900c601ac1c588888cbb09e45ba43bf8e662d521dac3bf076911a6234865c8a4f315429389230f0607844278a8509aa1754342884d0b462e3c2d5899f0e75318606180bd0441149e06a8c6100da))) (q (q (ReplayFast.packedGroup 6 0x2f42387c67b1811165630185948e17315c3858d310e1d24163738aee89d7315c2ed84ea9157193426686649113267c6268b8d0ed520de7778f04872b0f3431a839513890e8e1d18888904f03c410d8d2712d5208e4cf8502903b0f144ae476b95121b9c60081f30ed515160b789e88a8315042a28376902f24ec48a481396a22db20cec19d0475202654288078e7e1eaa3eec9a919311f6e48e89e70e621fea2a4c6030551150e2a185488f73287c4e946fd82622a144d3833f14e51bde40282388113126417c808914710d0607780f112d509fe32d81ad04fe0d0236ac33110391b060d0823f047115ae4f7856a847b018c121823c85532474154469d98a60ccc59c430d861a313a2fdc9230bf518ae37a8fec8c2b2a94603438981de0e222fdc84f12d11796436836d16050186030839a8b63313c0368c4f03520c362ed837686170c341854389933e0e222d0cb9f16e100c62f180308b1f06b411c457398a63eac09987728adb01bc2f183768a732dbc2f183768a0729c46938a6e89a3178c4ef44c58952311a004c0eb0012039c5624475909e2b52016cc4d0b6e00b462643a9893228e2016c817101e1264024883e8013002423a802c87332a44268402d805a314a154c7390f510a7e39c82fa8533017c5db402d805a00244d482ad054a278442a885309ce22c2146c1f305f508b61e28cc2805b13141cc8299001200b415682a9054a03c4146850301aa039c4d489e1151222c401c8c5111622b5c544889f123a2c0c239822d113e2c0c48e8a8916ae1b741d487a303863254556868b03a908b6277843716de0e445c785e306ea2fb411686eb0dba083436a84e6845b0b4c3d181ff192a0a7c1168aab18ca179437e80c71655140e628888e898b00244d480f114e22a2221bcb8d19010e6600489a907132a24078821b1a4e29c2187c4e713c10a66004847518ae0ab4152821b079218d423842838c6a11c2004c0090c69086e4cf878480e32adc43f8c3304990026629800901de0ab415482a5053203c4146896b1512267c25b8785078a188401e803901162f1c5e28a5b08e20db436288bd16e21e7462b85e306ea31345c78301104e0ddc1cc80970bd62c9c27381ad019a1a840388503063e28143858303169617e20ebc24f18c5002615682a5001218d4313400998a60024628418984a62822063c635078a031a071c5ab0baa168a004c1d7086e313c15284c5061e313c15282a9098a063c0c48c5715ae2474078800901c61ea4398880713ce20244a086f7035a0c045cf87390712227c5448667043628842db82fb0506260438541d7933e075a262c80918990e2648e8009171e2e3469081d70437038c62682a901e20a341128a89126a1e8c0c78b4683af24743c28a031402279a063c6530c55030e06380c304710026004880918990026628853915ae13140eb87d70fb20aa415280f1113e247462780090712086c49a831507ba2c6210dc6f7100e06b44a08ab916b2086a1c4c89f12d62a243dc8389137d14e662b8009898a075c3ee87db055a0a945bf8c51113e223c4858b590a721a9455080088a732d7431a8bd7079211c229acc4f048631e2262c2a5189e0c3c21b80f11156314448e890515120e2221bc22512690c3e0c781891045075e07781d6844b0c541ea41d7844a0ab407881d7061e315a1c4c85510a6139c29a87210f5e216c557430f9512267c01e803906da313c42684ee83af25ac544899f0f6a00f401c859906da0dc40eb8b70844b202462641ed95123134373891b149e13fc0ff873100ca2a2462686e712361b0441b8813101a185413c81ec83732014187830a836f2a1448e8a11120a133c0dc8853174904460db856d0ae6237a045ca0114061a140888c4d07b6267c5448b8d0dce10dc4e3831f011608942c785a106d60eec2d884c512720ada112cbc71402280c0888c4d07b610dc25a8bc506ea3134373899f171a2a2447f8b7b0bc60e241cc8339189e0b8c0f083770a7206b4112870a8b630c7c0cb869d18a914c62f18a5e886f0d543428c4f0baa07842d185ab18a904460888c4e846b315431a88391926140c0ca82f8822307342ea816f198a01b44fc84b505c6125460385fb00da17540e682e3092a2d6c62a89ed13f2203c17186850b6201b425a83c90c6a21342d6836b022212d44f683c9192226c418f80e7046a2d5a088c80506360cac201843713e201ec08885310aad17ee4078bc7178a0f244af87010672289c62a8af10bf620e465588048a63063c2984c9398aa0c6c6494cc5839a17544fc84b5079219344a7872702de27a2661c63512a9328604c8ca098ef41dc3e78c7688770f1424c843a943b2b1417a845b06270c4c58c44718c9a11c2296cc55099a158c2964733908e24b439f8cfd0e650f9643a83e5143a0bea37fc73d0dfd27664ec8c5290d72b644354c81933e330a020c0c71769004606f8041002108e66278239190208ea661c84f09dd2fde66083db17ee269c2774cc195b226945bc4bf787b617b45bb4b6d90fe2fdc1264ab991562ae2166ca011406139c1ed82cc8d7b19f45e74135909e0cec5b68c4e825f04d409786bd179d16262c48c56850f09846288ecd050d32fe16286989033278c40c4bcd84ce1bda379cee30d6e2f32053c3bb0b3d024e04980a70de517162e28b98997b017c0a749c58776) (ReplayFast.packedGroup 6 0x110c21f81889313312443e86ac898b090c11f84c48897314c3698c98888f2014223844b16351bce62782e30de5181662986d30c0a0bd23b2c14318910e3e036838e88fb1b9c54489c8824711f409146238782262441e808705f11036206841b0c4515562aa8c56827704ec39a8e931369105e2f28c5b082e39f2307c7650c1d0df638487290ece20341be44f589ea313a2aec55d18ad1dae3b58c4c867b2a9419e47759f9e1dd2405cfcf10151e567e78794942b3f3440541b595ba06d2434cadd1f711d6e50a81b487570eac76e400b8756002a06cc0d91db51ca606c8edc8e13036400543f387e61c22356c3f30e5117961f98ed887d30fa4356438587d21d6a09dc13b0d590d5644885e48623213c5cb41a9994a314c1c281a904bd04be3438868802b005418840e386aa038a095c12b025d28762618a1c95e316b459946398c72315a344c3670d112bbe4f68c1c8b27164c62748a99152313a387c5e10e1d0c4e1a8831285070f141414ad58f0625aa1abc4df179900461ab80108643123c190486b933a21aa2ccc17b0b3125e60be8978801f076c0074ad3953e27ec53c48e5866a10ca28cca7d0a3121261a58e93075621244728c6c8dab3a4c1d5834b1dba1b54771880d11ca2d3c1fe430f933e0c3a546c99f1512139c39049ff93fe2a32307c7670c1d0df663a837c8c1f183c1be4ab9971a2aae4cf8b70954b04ec3ad48e58276382c44748499dba3b64355455583561552406cee30d6e20da23bc89102fa212440684768dab002c76e876687870f0c36a4741826e2392040c0af0102051a019c03305f11cde3a083fb0e6d1a3e3478b2895472a243c18502951f12bc3df4a6381260be2527c3750bc6313c1198ca909a1290e62782ef035a329a50fc48704bd149618d8525080522f64d488bc8f7f01b463541c7989a31540c781c7164e2bb43df467798aa417483088db0d22147c33b83e094232c342374a0598aa18d449c8c930b11280e4a688748ba710fc51842db85b60bb44e2443b887611ba1a6c5d3069914a62948c54937301b4637446d89da2b5c2364713924e1c4a065cc4f0bb606ac06582e900da328a421c3c51085245e7fc88d08c73193431c48179122245c40b49a78dce07fa4c2c891128220ba20bc247189d01de3428a62806700cc03b841692bb02bc040814a926f03c43c182ae8baf0f5c56944bd897a175c1a640cb989e01b42ed80ca8973176c1c2433398ae0ccc25c404385ea010c64d492588ae114458d4631884618c2466c35503c2038a454c06d0a4521be3c18a108d131a244d547a7924a1e9a434c4af01de0f3423c478797362dfc5bd477189320be44ae84388de7313c0368aa28d83328c1bb469d9f56314c0da87731826285221dc01d065610ea31bca4718ed18662f18494870b314c25483848c2f0c7c4e3460f918631d2300cc4f03921b022e0c78317f516e63128ce50c45164e0e68a4285af0b5c6474039951200e227bcecd0d1d13d6360845b8ca6116a279c5e1179d116e1e289da885f1b046274423801231521e7c98517550dbe65a844e864716dc4278c4c86430b0c33985b916cd09de2678a85174906d63b88fab1f6d06663268b8a815302a4705813b0f0e31b413b41878f96050654d8bf48153314c0548c50819f0c6c62a40a9869609dc63683e91bea066c4a08777189e050462b80a9189a226448e8cb9078a0c840e7885310aa09841448295036a06644a08c4f039e00041b687db0ea215f441688fd019e061a0ccc3bb126e00fc0cc8a4b12d61f2c41688fd019e315441f8b970c6a28c4402432191322c0a0c3c731123a313c544818705f60014402823904fe199462a428785ea116c6174215896a02e4198836e82870fa42114141828231340e48c4e8283314c10a83e91bea31340a084af126e21c41dd869d189d05060a084b518a5050610a89a70276382c0a08a9f12d5050662982150276382c626864d066e0c840a08143189e171c1e285db047e0a1a190cc53066e19341e2842e850f14bc1cd42158f0e31b413b420d822a053a0e5c06d095e28ba0dacc510b8218dc43440d382a602bc0a840cb989e06ac4dc40a98c2e180405480cb0696066c13b8c6d0276382c1f48df51132314c6268c4f01a626a43bb82fd09f625ac3e982c1036a292c429886f12d106d66268c4f007e072c512880f107e3152065c3bb09ba3152054cc4d019602a41dd81990f0e31b413b419b9e1a0a1c618419993520fa46fa80d3189d02a605484cd18a902a606583bb189a0d2c13b8c6d07d237d462780d3007e019c0e5860f079e04ec70586f30c16185c0da8023019a313c62b80cb015213b444c826105c60a2460a88a9035a0ddc2f1859316f22e3c106850b09e606640cd84f6836b31341a5827718da0fa46fa803f189e019c0e580cb015227f430783cf0de6098417182891406313c1718c4d01a600fc03381cb140a02bc4028215189a201406581af036a06c419184f5119a13cc30c8320940b13b41bb85e30b262de45c7820d0a163152501c15102a611bc4028215047503f64f18a8e819b033407e84388de71bcc09d8e0b095a146a4f7ce9b18e51bce3c38c6d04ed0fb614383ec84ef3144766827704c21bca4efd07f09f231524e2c335144902261e28088934f04ec705877892bb0cac62949398042008c00e8c550c6a)) (q (ReplayFast.packedGroup 6 0x201418d8ca9047e090c5c281730bfe1504093810a817b315c60580bd0bc62cca090c6dd03fd03364078241048a2d0c4be8435069a20145b480cd0241087e3c18a710f9a12dc177806f118e002462a420d82ce0904122823f048601fc54b878305de01bc245848f16862504281822901021dc2102c783123a01bc0cf82ad0f4630cc33f814f0c7605a20b9c23f048619145c2416780fe2a5c3c182ef123a01bc0b381c9133e12542e3823b0bc6315c0d68a9318aa081422f84610906118c23284810236083462b82ef00de2b5c5b781bd09ce29e43e688c70f92302c0b988ea841b18d410682ef00de231c5ef8bbb0f661374132821f0f4508364a08971184a053c5958c530b92178410684ed15ce296c5f080a505ea05a45b386f0841b250c62b891d07222de40b98b8911d2166c32d87a30c521bac5b58ac4840b059c03782ef0392171c62b843718aa267c03f8a970f0624744b585030f9a040c08d820503aa1a2c5568c950f461bac147883e840b24743c18a9700de0bbc4b587cd0206046c6fa8e930b8e315c21b834b0756091c73f8e0b136a316c35584950bc6267c05e90bb0a063fe416984b72036002c3b3905d18aa41b484784451fce0814177806f0012231a102cee30d6e24ec7758b4d07fa3eac34e8275040a3e545d181d50d162ab464a84851c420aa417082e709ee2ad43d8820c843f1bac378420d8e56233a081c1030419081682e8ff91d260d2c1d58e7f0f9a382c4da8c5b0d563bac5a6800b0ece0ff434e82750f2e1d1c7d58a97092237d408d8ecd03aa3124345872b155a2b3c64a87e51c421c120b3c06f05de1544629411b83862d0207fc4df164d02f656b8a6f16de2a4c0de84e680ff24743c1807f047e129462a407f80fe18d462a407f80de0bbc0e485c718ae08ec20385e301fe1b9c0e086eb033e1e0c48e807f09ae267c62a8a93107a20fc4a0893b074a1c0c25f82f107de0d2408d82050f5202f45c7890b09dd02f662b80bd043e0be447c88fb02e6059c3fc8ad705c22be21f7c4d700de242c50a421f93661c52102c3490236087c1f787a9040a1ecc282882089af0bbc037855118a501fe221807f0809101e0e4878305de247403784950462129462a40fb98a62f2407d84b7179901fe1a482ef00de328403f80870f521ecc20344a5901e090c177806f0a66246431a8cc3107a1ea440287b302c201fc203cc9f18a5057e057815f094a051a0e7c31d0c6a102207fc783123a03fc0e7880f09b2101a0e7c5970e96267c48e80ff1512135c177806f142a073c2e384950bc6315431a8401063e23744e381d316ba05ca50ac99f05de07242e3849518ae178c36284d318aa2b5c29980090cca103c20d8941028926be6298337096a19a24c6c4a309911d2e48e8c5501fe24ba2cbc783123a03fc2cb880f09b2101a31fca890f060bbc03784c70f561ecc0ad80d5029d165e177806f18a615460e6852289af242c26b40ff95121e0c177806f0692131c3d580ff02121ecc0a745058b2e0e9226bc78305de247403781c909ae315c38c85c70c7e136654480cf18aa207c48c87a089af07243c182ef123a01bc2a884ed151214142a88c5515121e0c03784d909ae314c00481c905de2474291880f123214cc4a087a102122632282c6c518a631542f18231092a14d4407863f123214144aa87a08aa315440e4878305de247403789af0aa20724177891d00de2b5c629874b0d8926be21b8a89133e315427780090cca18d45c7883d1282053c5088229098e22d420d8918925f0c7431a84008e9731542f186350462125429a8955101e2464263455180de1e0c4cf8551133e1e0c544874b18a91546544822918aa1a144d7894105de00243328635107a1f244d8865b0aa11d2e1778b47001218d441e8941181608a43e489b10aa323ac402874a8a9b15342a886c08e33313c0e4880f0b8d18fe48e8c33125e18fc38c4971817622d24a5c005035a316249ecc5304be0e72191c5ab171e0c8c5b84809879a11fc49e4033936200ca3f8c15b10111fa63f48ab50fe2252a3bac9a112e21dd231bd06f142a4004222879920261d1c5748636988f19243208c6298671024512840306922a5c48e87a08243289409084029863315c26685dc985f2d0c3914c13956e0932604c85316e1273e48e89ce980f090c031808497fb190c317871a97f7203476788c293b3314c1b389d897eb108c55f4bd180122afa403c91d100d038e26a80e296530bdc1b68b348f3f0b8c4bd45f3878a17ca108c687165102fe3f687390f3d02f605f80bd04212f364d4836714e12ede2ed89c8960f2e7458348bf81aa22fa100c71907de08043d44a4391da290c47543279ff20c9a5b1c64d16c504ce0998c528f2b03443ca4bab9372313a5cbc9b518912e2e4098c488a2f1dd4068cfab1f6502ce059806d08de034428b4b6d80220bd25b3c6eb15121e9a1c9c069072527c619589f084f309e446b82f696b70d9c2ea8bfc96b309e41cc82f696a3194c62141e983d201725a7c779151229c25a3c26100ed2ce625b84a914ed168e34284d50b452cce4768bed11d11cd60aa8cbc873b178c118839c87d30fa439a8e9302852ca607782e3055d1b063608c4e9633314435b8b90924b249440248878dca221a56ec4af18a6313c60d89d88313062462749c9989e01b417182308313) (ReplayFast.packedGroup 6 0x1b02153c1f108b10a7e1e6863511c50a76638880a85332ba4132d0bb18aa4174523888120da176c2c5854f0d81087e54481fe841b2a3c50f420582360bea0ffc99f15a504966388c3d13ae04920d0cc5306ce2b72019c5e3149e03942f581a1006507ce4cf8aa2815b02b45d641d7975e1cea0eac649096230a20e3c70b035a293a0e1c7c91485070618e8635170106a65b6819d892202544974199959e1dd2043cf9d010d05ce62d80710bc905a62a5854f06ed059e53582fa82c34024805836f08ba11540eb410998b617a2081c1030226043c0848311080901fe1e0883d095a19e4118807f05f1057e62b86590aa902de05b8972828f17fc0b282c682532adc099412781721b2c14c8650824b19bc1fd412189ba089208ec5c70486066207dc9ed1839022e0578161028d021e4348516810308fc0ce407f8c4630da020c99f0081013e7668c48808301fc0278c4d00de02040438685055a19f41538673055631544a082ef029e1e0c427831d01160c7431a83c51156171c129804114fe2f1c191408b98ae13bc5c7808b18a612d41c789b1016a03ec26f84d309860e7207dcc53096a0c7431a83c517fa1994062840d0852114c0e78a39144a0e6c54b80fa810f013c040807f05de01bc0438c5503c2038c629408798aa2504004808703be076c3238c53016a2872043cc4d109e053c04384ef171e0c740458c53096a0e3c4d8811d09da134c45e839c823b02d462984b513620c7431a80c50cca22c4229842904ce130c1d08c4e81f70d242e481691575022e42784ef171e053c56b8c53162614e425a85e30f7231844d8849506562ed2020c31d0c6a0f145be85c7005e159402040878c6a0f1462b864d099a11c461882a10b8e00bc020859d066e314a020c5670082021c1d44081989a213c48e8a890aee1b9c5c689050c7e07cc14f407f9282013c62682ef00de3154004814f0dce0402027c99f078a250462a807f150a1e0c114806f05de02046128125017a1cfc09083a50d162ab40e4891d023a0b4c0458c53009e314c612830104be2f4464c812718ad013e0948c57086e057c629804f0b6e0d7c1a98c3b01f628720afc16705de0e0453380bb192a057a0b3c2f708d200044b38485192a18d414e86cf068e1afc27d8b8f038e0bd20afca2f0d9d04a662981a9061904765428783045230940e48a7913c60cfc1808341029e26c408e8127927a2a4a08ecc570b8e1934266832e810301fc092869f0f062a1405e873f02420e943458aad0452072448e806f203631f41318a71149a140c4f5836d023a0b4c04590bb0c7e1bac62a905d024e270c277808118ad049e7ca81270cfa0a3c339883f088e0914120880518a612141958307185d049e03782ef0452002446386d50d6e21241238e931c162a9474d8c731cfe26d462d8ee31dd62d343ad814f12763fe4169908f1d9a31243958f9d10d21e546298fab090a32542798fb3060e0b9c36787b105821cd40ab8c71107e243c122837b0c6e2bd483685431065049662a812500fe2a143c1822900de0bbc39f812103922474093808b13b1049e2d684d50d062a143c18229184a29e419f83010aae314a092c07f0f062a1439f812104520bbc0378a4b06021a1462a84d50b5a00240a280b50aae314a090c91d0dba18fa08ec91d0dce18fa080ca850f0624743f8886e81f7063c36140bd83860704403408b85de02bc51784bb02c23222027c04b009e170203fc07f07920f044cf89e08103314c19b866880ff24743c1807f152e0204241811b08ca118422f816700de02f464c8c571282022a05ec07f0102059c037894108be0904122848108f62d0c232846105de26c4080880481170bbc4d888c7029e1f244028005182a0d0c06682fa8103267c80d8167047e090c03f8a97048e1e0c177891d00de083404580bd12d6140c25b87cd0ca2040c0cc811b01f6049462a84b70f9a0b4c4078241048a0bbc037863503aa1a2c5568c95090a1ea418383491686100c0408aec81f7315c21b906d18aa3f9c7ca8ee31d26002c35b87690f9a382c5528e9b18e60eac41b876f1cfe26d462d8eeb169a1d6c13a893b1bea3fe4169908f2176172c7d581d517461a2c5568c95090a388417082e709ee1ec43958f9d1f66197a066c7ed055102f60b3807f152e1e0c177806f14e21f3405e811d02be20140908c52817b01fc03782ef152e059c3c1850314e21f3408184b7019a049c48e811b101e02f462985d501f6201421189b0824312dc03789f0819b12dc4078241048a2d0c0408439100a0cac62940bd8f9a24742018c330692067c3d483a50d162ab464a408b82ce32a403f8a970f060bbc48e806f0a0629c425b87cd0206046c10f80bd00fe2a5c0b38783123a01bc1778a710f9a040c08d821f096e140c4f0823f0486022c08f815f028e201405d800510ea03342e78b850cb6290a066cc5718160d0c44982fb0242139a045c07f152e059c3c1803900de0bbc53887cd0206087c28189e1041a32a4045806f05de01fc3e684b702ce04940b98c55019a0c6c40280091361033662a807f00de0bbc3e68103024a125c24e81b302ce203c122823f152e08142738c53060206bc2c9408b819a04a43c1891d007a0db4629808b0846186c2fb40cd896e125c24d80a1019902f662a80091362053c3e48805023e001443a80bd18aa))))) (q (q (q (ReplayFast.packedGroup 6 0x8601180210265060e0c18185167506460c881931675006e00c801b02650aee2f18c2680bb315c2668c3100b908b662b84cd0aa608b2158cf9512ee1a5c40542a387421f241a1426b864e09aa14fcc4d04f23154638804b12dd0a667f384451761017627e846f00b909fe55b876284f342ec48b826b0899012e1e28491009616dc0e78b2f0a4d08066298c570c9a0f5c10084a909d60cdc4ee825e84e72ba485d8c0484df02ec52141bd91221d3c47c8b3282fb27ec0be41bb837a06ec48a411b8236005c07d8c550c9a133433242018972314a0dfcc4d1cfa21fc5cb411b9122046c00b82e700de1e0c17885fb160631340de8a89133e31541e2864d0b160a0c273829514f21c642a68a3a82371e0c0f9889105ce0f3400b82f10bf62c0c43683551512267c62681bd03c62b641e781ff18a6315449c831f0bb62f6c31a82e30cf2322c4f440bd899a0a7a00bc783002d01761718009029d005e62b8017017a314c448805d05ce06fc62a899f1612046c1708c4c82371a7c448856b05e22c0c0de85ed04020e4408d40bd98a609cc00b889100ba2a4405e8c5705ce2f6c05d882d04de21d2139c89100ba0b9c0df426f8e4a0bc458181bd0bda099619f8278837f267c1a04017837e314c343801684030cfc60c401780ba0b9c137801717421dfa0dfc1bf168e31520dfc2e700ba314c0df8ba1002e315c21b87fd189906fe1738c5700ba2a4436782650f5a31540df401785e2005a0dfc77f04de1cfc48e865304c20ac4236889f17c6198c4f68915037e0db44c0820084df267c197400b80161da43b7877304ea1e5c3a38df51442050c2bc8c5b0f823bac32a8b4d0fdd099662984231371096e178830e83fb01bc0d6823682fb1cbc17b40a78bd22c6202ec89100ba1a1405341419392298a08dcaa10281029e629805d05ce2c0c2fd82f1037a313462a83c513161354170884d061e0dac053405d80ba1a1c02e8c5318ae0b9c48e81f315aa1e0c544899f160629bc0f1842305360a3c33e8673023610dc62684b715121e0c037836709ea1ed4121817c8237315417382f1160606f4273891d0f06108c0f18c57086e313425b8a89078a18d412d873103fa20b42be88fd11f2046c3da89cf0f56174c375883f06220914120881f144a12344ad8b4304c9096e31a82e705e22c0c0de84e7123a1e0c21181e318ae10dc626899f15120f14037836d0bda0e4412d87b50f8a2a840a0882d1712265447e8cc1118a178c2b687a90462125429a81ad1986203c1228241108625944ad865b04c9046e0f18c4d00de10844d8810302361e8417d86eb000a31fa132cbfd09f2138212dc26f123a0b9c0f18c4d096e315c037842112e226c4081882d023621d40028805092a20fc2f186eb04e616243d18b8911ea1fdc3f982a310ea252c4b2417d98aa2cbc41f86eb0f4501766298c5705ce01bc02e817d040a31520bec05d02ba05f41878ad503e63fe480d8298840b0f1448e877b08460bfc39882050242264c13285fb189a096c1ab80a504fe2002132c2ff0242264c31a84a908461dec48e8971086e313412d84df06ae02940d684f10c4d096e17f82f5001a097c27d8ae10e621bac54487a0840b2474130865318aa12a421183c510022b0c12f894911e6131a02ec78300b9074e8368c57167615a442c40b79d9a312202ec2e718ae2c0c1b68c53133e06f42f6839100de0e941028c55086e31340e4801300ba02dc4c28e7f06b21c241a587290ece2034178834d1f2a1dbc35b8ee31d26091c544905d1ff2423c7d583c5088a3f9c3e882e30f8e3b341cf857d1dae096c59d8eeb03a61dcc5a68ab504ea2e8c3cb89a12002404c1fb82650856245c6388fb31f3a02a4395834f064502de1788473076628040a0865c80bb315c21b8e7f06b21c241738b0306961ca43b3806f123a314c62a8c4d0392004c406834d1f2a1dbc35b8ee31d26091c544863520ba3fe421184a9211e3eac1e284451fce382c210835f05c626d4416857d1d9a040c62d88f9167617a4624811b156a1dcc183872b10ea09d45d187751f3a26043cb90011f66085c8098c7107ee245c21582648027108c25483c504c2194c174870f0026131427a82bb092a017415e82c30b9202dc561420598aa267c25483c50c6a2474173842318ae01bc5448b0305e206f41b685ed13f607fc1cf894d1372108451a82e30742217c0818204874b0b9c80d81f315aa2c0c1788ff9037a0c3c14c41418f8a050214ccc57086e39fc173834b189a108c25b8fe700de315431a83a50fa21adc1ac8729101a3b8c82e8c550e121d9c7498247211e3eac62983c5088a382c45a897105c626d4057882d18b623e47668eeb0ad23124183872b07fa1a74567877504ea40043cc90130e8e0a621d2c2610a1100ce62984af05d200ca106c3c70c5500ce1068032874330543334381832215221bdcfe7010e4004457879b18b90dbe459884083a7074c575436785d2231a1afc0ef12e10d36343847f079a0d4c3184341960606f4197c78305e2292a191cdf50ec90c1e35b8b4c833f313419081cf087a1104016828f057a13cc55840178f061bf454287b50f8a201c392819f174900561e2801709ba0052178c89b10a62c0a173c89100810b861b38683195d0b4e4488040858f1b4454782f48233046408542ab924a1022154c54f0a96) (q (ReplayFast.packedGroup 6 0x294a00ac00b18a6108c0098687189a13ec1eb81c90c6a120c09083bb0bae189c6468091012a161c20d840b019e061a005c6b71dc631341238e7f1bea0fa4749814318b63bac6298101023a005400990bb078a22ac836802d001601ec39583af20360d64394880d0e121da45a683fd088a3f9c3c78985211e3fe43ae8ab51f561a7413a8797159e2684800901315d211244408a4720b901ee62682471d9a3122016c6b71dc631341238e7f1bea0fa4749814318b63bac03d872b005a417203dce7f1bea050c6268247016d00b6080811d088a3fe47f38e7f06b237d41f48729101a1c2435b8ee30ed231341238e930286316c7758b4d07fa314c211801502463e543ad82750f2e22444a0898500260f143c7875d03262ad4455906d2176423c7ce8087200204cc6388fab1f6500560098101023a22ac8368635078a1e3c62681c918a6108c1238e7f21761a1c339828f0016005418e802d081230cc51c848b0dd62f2c41f8043048a090403d810e8017406c1ac8df507d21ca440686b71dc63a4c08e84451fce24743c78985128222448478ff91f2a2a243ae8fab0326002c82e419383222cec3b1872d0afa110c32d8a40830f142c2808cb6824712a41a98b60823b223c42a894105e224743c78891099e322419f8a85155e0db42f687d914f2235c43a87af105903463af80d1200104567fc84450f2d0346068880a821f2d0c2194081933e12d40368c4d01a620142ad883f092a065404080c3007e178c6428b7909da17b429488a482033134087810118a9043e62b8c5305c6072425a811c821b315c2ed84b5028e0102080cc53096a01b421188b5016a31340098115020200d400a8ac5077622c2080c101088a3fe47f38e7f06b2382c09d8729101a1c2435b8ee30ed2004c62681c918a6108c17181151d9a3b5c7758b4d07fa3e543ad82750f2e18d41e284b500da26c45fa8247211e1e0c74989b518921cac7ce80872002404c087811500261e0c6268c5308460b8c7668101115641b425a806d13622fd470582471cfe42ec08680cd20ba11147fc8f951fce0d6409d8729101a1adc7718ed71dd62d3474989b518921cac043900120263e74384876907fa1d6c13a8797211e0fdc0c38fab1f65043e80d8ae9089209e409180cd0582043a091c76318e23eac7d9411598a612d4211806d05c622d405a8101051e0f1462681c9022a00d450e819f070e2f2a08ac28f020218d41e28c53096a31340e48bf50f06043c82e8101088a3fe47f38e7f06b21c2435b8ee30ed2382c09d8729101a3e543b78c4d048e3a4c4da8c5b1dd60c1c3ad82750f2e004c343901b0e8e22ac8368c53084612d403682e313622fd485d908f019a15a43e08655210e41dc5238ae920264004043872b1d9a3122087c115021e174c0c9410198aa0402086cc4d069e0b8c2798159096a01b445a80b503920f5c1a382cb10e22f844018123163604342d9820e820331346298423042612d403688b50176224458f8bf502021e0c4cf86e30dba0f142f6825b02b60a14102834f022a21c43184205800a0cac5258875040a1db435c82fa84b7267c4488b1f02021b742f683910dc61a7c3c1891d191203342b88b9d18222a4c1a1826505f5084e62984b517ea0404375878300da108c45a80bb05c626c462681c90cfa1a1c339828f107e111c4028005065608164cf86e30dba0f1443a8a4b0e46196c44941d9969616145a4866f07f21cda092cee3187a31c409283fb031609fa0c3cff90ad21d8c3e08c710caa23444cd41339ff23fb43af887a8047017c2e3401380263134011884f18a6108c44789b8816302c42218432817b004424883c5143a003c66140138392004c01182e9017a0f0462984a9085e276c32940138046314c05e806318aa1a1c00941038c3e178c36240bd8046314c05e8423111e26e205ec85310aa0c3a03fc6870179008e03f843700fe2c2462a807f18a6008c25a806d18ae227c3c180090fba25c4109859916e501fe62a807f1282314c036825b113e0aec56b891d0d0e267c102839113ce11cc4a08a010766061c5ba407f98aa1e0c15d8c4d18a6096c0118bdb01760b8c254842300da26c45fa81c90b32267c54480fb15ae18d4081890b00fe1b12081c89f0426302c07d8ad70c6a0d0c1e2891d160604cc416810306da281c47c88c503b227ca03fc5e3073a118403f411d80da176c340811c85531fcc3d3425b84b625043ed82f102fe2804554425b98aa0aec6298423096a01b44b8879f004631340e4878318162b5c626889f08e616644cf8a8907220c3c12d885310562cd4449894315e22cac0cb88c117e6166c5f3407380da0b8c154807285cf097c57f42bb98ae314c62681c90bb601b425a86bb05c60472039c5db129e01ca142cc4d03921e7c03684b505c6284415d892080e712d439385448083315c26686a88047008c44f8041137e11d46268c5300de005c17383370952176c1cd81e30d76315432683c1066e12a462689450a5e126438c8073050a20fa173c91d113e01040dd825a8327313440f883e830b2a6c28c413385e2139a08dc0411605008e01181330d0e046a011c89f0046246c427804112d104ce44f8041123a06ec12d402398aa31340e48c57099a19342ee8023189a315c32680ef095a0f044ae880500de0b8c2e34023923a227c02081bb04b5) (ReplayFast.packedGroup 6 0x6da03ecb0900f9001e17987e1000d07761dc84c8833f3a9c409886111fd01f6171807d18a6315400480d080fb0f14171807d18aa002402f407d833e314c03685d518aa18d41548c550c6a067c629806d061e002c188819f055a07740f28c5518a61b2403e838e86230c1c2dc42a98462174c17c429fa0da0aa213cc27911b61a44114829f07c10c3e0058c5300da067c62a857f060f12d42168a2e860321f44f7428f84520f820b0c16100060a3a176c491125d067e5848437033d0bae00485ba833f315462b884f171a267c629806d0bbe017209dc13b10fa067a16cc79713421d1c45687c115d230aa02ecc570c9a0172151d061054509ce3cb88ad0e8e09ca169c31514490b1e11b8ae905520fc215dc27b18550aa644282288547417462a827911b61a4411483f1053f147c14dc7d504f614848364297a0c209e2147d0092016113c22e845510610a163a9908484ff10443e7427b948e1f3a13cca4720f10996384876884b71c243b34237a1761f9a115d0bb0eb108a685d8748843f29b414b8a6e84270d241ec414181ce0502107cab1189d009642880248207275408140d381a6313a102c779043d08061e782f6824717b459440298052048a0f6c52518a905ce09d817283ab19ec0ea41e9878a2ff2096cbb7189d04ae096812a81370f2404d40738cea01ca0ebc36b03d1074e0e983f280230d441e1400d801a00420ccc19918a5074e1f485e483770e0c389405f82aa017c0a741b798ae176c0eb4187982a0a8a08cc31b030d026608c8a308107035c0a980990296020c4c3419f867a31ca088cc570222176c2ae81a306b9064e13a87988317315c2748332830722441b7413398ae01b427584b50c9a112c20980b50875049e32482ed0979048e11b8495035a0bbc4b2411d80be08ea07fc0ff18a9046e48e859905a606ea080c36306d20b1a069c5db0392187a067ca8510dd02de0658c56814b2e0c3f587e8811b207462a40678dc60aa2005c0670016135462a406798aa002c0338b4680e716a431e8493197d019e0398b0900ce31540058c57001207841718c53193216c4633838e80cf01cc5848c5305c601cc033800b18aa033c05b8c0b123600240f085d5131625ec4e484b5071e01b430a86f3115211bc05d80b5000a0cac27888e9121621d4302839b011a0294295834f171e221a067c00b0d0902de039806708ee31540058783133e033c05b8c5500e618d4080891b09fe0d244c8810e819f033c0698c52821f1e0c42788888203002c62a85ad00e6019c23b899f18a6034e033889f00162d6c427830f02362c8a068c4b500da034a062c0950a6501ce062800b189a07840398c570b9e267c0b7800b0f0631542d68a89190608a41e487270b8a18d2039c0c5001631340f083c5021e03440398c5281a30344080410f80ce25043ed82f102fe2804554410185c6005c03380c50016313462a85ad00121664187830118a6155c07dc0b5071d03460058684818b002c62a8c4d0b5a2d6c62940b780160314005806713da1e0c05b86af18a50316626813718a502de00580670d0a315426580fb18ad019e0688b09016e002c3428c550012078417181010cca22c431a83c50c86192c144826704d2174c087815702b211bc47080c5062a0eec03382310b8632cc4ad8698821f327418a8a25081e106c0a5410181a2002c09b8c5281a3002c62a8c4d0d0a314c426836506d60eec45840b7933e02dc62a800b0d0a22c4134826701a2002c3698c5281a3314c3c1891d00162334426884f171a1daa067c5ab171e16b40f640b78016315434288b1189a16b413382690aae314a054d0870306172a048c63512ae2552013caf50a59004e48790828017004c0058c551156315a012cb8d0dae219200fc0111439002e21b800b003e3152005c91d0016314c16e8c4d0c02108c4dc81c9002609841e28653016231546218b950a3619f4339828f09ea009c41f86eb004a131c2f8899681032a6c53e8a70803f314c0058ba1189a007c3c783c50c6a174c32980b104aa0b042ad8b0d085e16cc2da82d905d609ec472404b8eee062c1c0402d9ff20342013c243088e195a00fc01f001631340098c53005a1e3c160825505ba267c0138c550c022cbc22d402d8f1e194c0db8c4318a9009e25b84a90261007e629800b174224744dc80f119120ba425a806d189a07241e28126801731340e4800b18ae193462983370bb60f143918443087e151200ac38b0401002e62a905d002a406c01684451ff23f9c6298891020225044c2800b189a004c1e2807b03920b040258f951f563b8c35b8027069639fc1ac8729101a02045d189a12002404c57487090ed21dbc3b982750f2e22ac8368635165e42ec8478747012202a45ca88b10cb6199c52381d31102007c4ef884281233eac8368fe721763fe4043837b200215e4457818315d20a7a040cc4d07da0d3a016c0150202133c3c789411122267c63e813113d6282c5098aa115360db4634881709de247c5bf88b318ca2ffc18c88ef16162c443624027989a072400582c118a6108c14d8027078a18d42e9802c80f7060c0c9402d933e18d4597806d096a0204069885505f232ec2714027802a0404267878f128222444cf8a8118fa04c44f58aa115360db4634881709c6247c5bf88b317de31945ff88ef10562e94115872d004e))) (q (q (ReplayFast.packedGroup 6 0x267c134826702b22cda02dcc551972207462b401581ae016c2678c5718aa133413388990c9a314c2ed833706b6154c02081ad09562bcc540807913da2f8c56580150e4101e662b8c551972207200fc26904ce007a02dcc5718aa13340048cb901ae056c02d833b10a2212c2738c530bb60cdc4cf80410912255c2b0822d00c622fc65c82c5057e0a04095802f0b8e130419a80791319016e62b8c55099a18d413482671972314c2ed8553133e01045c68aab12b21b4c4c586c90b9a17f402d850f108505fe3c4817f13f620541098a2c831b0d6443b8e7c83171f143e688f083070c041f4415b98ae32e440e8c5482b3097c4d54157a11e1a42088c93115e60f6c08841558e3e188406f80db1589054e4028028829b1b3407c885113f5052e31a88d8826f07840f184ee82671de44b54123927e251c632411b8da6213208ccc4918262622089ca8914e904463c68be481af002462980d505c6035c24f897b0225035e0048877189a035c4cf8b8d03c2078c27740f9971a267c27140d798a60b8c06a87350352315205bca170dfd02ce5678f9d022a3ecc3a38c710f8200b4163409991ee307a02fc3a708a2115c6314045933e31344bc8a8910da2e4c281826d116d007682e82a28013315400e800918a604dc62685ad0016011454f89e3031a17543a085a280bb417413c8c54808b007462a800b008a135400489e31122017402f8c4d039a16b45868c530baa01b4435881918fa28dc59884b701e22a5459a8197010611bc55f4083979214ac07c822080bf04dc629405d803a315402e8c4d05c2314a02ec01d001204dc6294045808a315400e8c4d0b5a07345868c53003a04ca022c01d001204dc629401d8012002c57e8c53003a054c62a806d015e0baa01fd05d18aa315c83785210575007600e8ba118a5007600e800b001200fc629806d008a3054533889113c6267c435881918fa0db425b8a99153a03c454a8a3709de2dbc3c3882b1712178c45981c30305011600e803f18a6002c60a800914ce22444cf886b06da13bc5c48b7f008a2a6454e8a6511660b8c40b81cb17de1a8c63280bb06322cac5858b1116dd01164cf80090016299c435836d09de2dfc5c48c1513c630643c9883b0bc62e741718009150212bc06b806d1122002c0e581490176056c52188f506f22cfc459403f803a315462b84cd007e0ba40d5864f18a6176c0c581a5065a1cec0598929047900fe0048c550016278c62b84cd1122314c03685db007e206463e84b701e201140aa814902960bbc05d8a3511ce18e2022c00b007e00244f18c7d01e2314c0d48c54807f315c629889118aa133400e80d705c6315c2ed81d5095e01b416581cb029202ec0aa815702b2044432d8641188e290c58d85b311fa0c24386401d989a10dc6298c570bb63154036805c8013315400e84d500122a244a088910eee002c178811b03fd002662a801d0012314c26e84df13fa01b40a684b518a500260048ba118a500261e28c550c6a174c05b800b00be00246268c55003a314c2768099010600fc3c9899f00da30544488635008a214c4848b3113f60e8442f894d05f6000c17c8b0d171e16cc5bc85e30b6a0b6c11840458f221e4c04c8009189a315405b801d0016314c4cf806d182a137426f89fd09da2bc43628b0d008a178c0de403f98aa002c31a8a2500120074626899f0a06274404a8ac5007e0b04407883e813300240e48c4c80bf007462a8635001231341e6805f0106268c56284fb18a5020e08c8c4c80bf00240e48c4c803b002c02f8a9f0f1e25ac0048c4d0ffa007202fc01d1742314a00ec891003a02dc005896d0016046c102401d98aa00246268c53003a0b844cf800b1545011605b800b182a22440048c4d05f2201400180451366048c4fb894d00be2fa417d401d98aa18d400480b70016267c04c80830f2207140db801d0636210a0dbc00b001202dc62a863518a6267c04c80830f22071423780f1096a2afa0cac31f0401020e04c808303ca020c0058009189a3154629899f0a06026431a806d016e30544488195047e2c345c784ef10a621544fd8a6d096e07143aa8213005206dc47e83c515161004516850f0dda08bc20f41e5878a002c4cf85030012313462a8a8b0c6a0b045978954838b31545868b8f09de21542f681c4836f23a441681ad05de08e204cc00903923132041c009189a3154629899f0c6a224405b800b095e0f340418099023621b40e485ed036e07166268c55161a2e3c5bc8c090bc608045f88cb0836f0b042ad409998aa0c6c04c40b7816e002462a8c53133e002c0e289f912ae315c2ed81b7045907160048c4d18ae3154629899f00162a8c27d8687072906de3c78c4d18aa0b0412a8b2e816f315c62a84cd1122002c05b81f28353315c2ed8041096a308c2ff40b798a6315c2ed8009189a31541e682cb01ae12bc0ea80b7010606a40aa8abe835301b462b85db1272315431a81b70b8a0be432d86410b66071446f88fd04de052a004cb09001101f600683d30351002603e8c55055207940f082e30012002c4cf8b8d0652227c4fc884f15ae1e1c5bd878303422e7440b821f0b210aa66298c5500120b8c06882e318aa002439a81e500163154629806d05c6135418381b683cb213c55c82e309da10dc62a80090016314c0368863096a05540a98a2f085a) (ReplayFast.packedGroup 6 0x1a240398b65001e0024039898b0bc6267c09b8635112e0f1406b826704d218341dd85fd0da601e417e806b03ae1bc407085a50a62139c042400f8fc61ffc530864b05de003c04d8a01129a2f5c390872d17b229f41c1856f18ca22cc389409b802a225c6058667171a267c09b832901ae02a4498878d030a22cc41688ef0ea20bdc41a802503fa1f14545825314da026c5df8360808f0054498805b15ae314c5c6899f173604dc19480d70152225c6058ab9059a21445eb8bd9008e002411289ab06d20eec10840478e4229f435288b3024620b44778751164a0bdc10b872d0706011a048cb7b16f2214434284e70122002434288cd0baa01cc4c581370c6a225c1e280d704ce09a430683bb0bfa1b4c03c806b03ae1bc407085a5010a297a048c2e314c10216048804d138a0c14118831f05de272c41785f8808f15bc3894003802a04dc44b8c0b078a035c00f82ed033a02f4082834900061ffc2f987fb0cfa19cc166888d008e253467c872c80b7016c62a407b84a628fa02dc085001207a402d867d00620f1431a88ab20da1994343901b0d0a423c3398c53031a3b8c35b8265002a24c42228fe701ae3c342f18d311f563a4c0828f950a3a27bc5c6899f01f21ca409b885120ba203463a869d174609d403d88951806041c7fc87970e8e02cc06b8779125a2a243738116816702cc2b4857911961b9454585d912ad02ce3e0823707c208a4348908717662ba445689a1077a03540704085801207a402d867d0062199432d88ab20da1a1c80d8685211e19cc6298015126211147f3818d01ae3c345c6899f01f204dc5fb8cc116f2214482e82ff0f121d4444a8e9313de1ca41be880d18ea02140048f0d031a07a40188e9313de1ca44068c7506fa199432d88ab20da18d41e284451fce035c18188f90ec205f40598b01035a3fe411c8253144a0c747ca875b04ea1e5c3a387c1046e0f841148691210e2ecc57488ad010e29447668ed6810b011c7ca875b04ea021406287990e8e1f0411b83e104521a448438bb315d222b47fc8a9f0299031631a83c5018902167ca808714a23b3476b40478c6a0f1405e8491063a018c1d68047039e094c01480850b9205c44e241178e721f5c3d54107883a05b203dcfe70012063477186b704ca3c342f18015020a3e5428e8e93006227bc394880d18ea1a7413a8fab1746267c5c681371a62196c455906d0c6a406c49883c5088a035c0ca800f1ff21e5c3a3807b134222b45748bb30faa08dc1f082290d22421c062d07f210215a42bc85850032232c37288431516185a03dcb3b0df201ea018cea51d4e09440cb400f8bc60f1431a85d301ae0c0c3a688f90ec220bc58081ad17da08e4018806b04a60be4512800f0496092418a82f512b60312082c3c5033a02f424881cf00c60eb420784150735016e02d8c548153251c5508b068043021c4d0819b0042204c4f7405b81aa417400488b104ce314c134815920363f9c0c68ecd01b2203477186b704ca3c3463a83fd003e3e543ad8275088a035c00a89310cca067c7fc87970e8e02a44cf8b8d0c962074836863503d20f1402d8009003e2e34133826902b2406c7ca83c50c6a174c32d8899103a41b42228fe7002a063406b81e103c6264c8478b77062a289420e84431ff209343cb874701661f0411b83f104521a448438bb315d222b4043819b1d2627ba02dc0e1020a0024070864b0cb6226431a83c501ae23e44178af700b60b142e48b43138a0cd44ad84a3062a14cc1dd8117020e2b941c684c8820b06940cb87c103521b4c03986c90b4a2b945a189c5066a256c02684a3063e14cc4e5810503b906a62228fe7211e08dc1f882290d22421c5d98ae9115a021c0cd8e9313dd067e44c8635078a1d5c20e8a25062a0eec17e819502fe17b20cbc3c508ce097412b895b198506564cf8757083a05fc0b6c195144902ce840856916161d82054c0d500120054786818d1d9a03644068c7511621994629801f1f2a099c134815920363f9c77186b704ca0ff43ad82751f563a4c054905d133e2e34325863503d20f1407080b30da601cc36485a500d62b945a189c50a62013418f83b9139502ce00480e1003e3e5400a8fab17463a4c5ce899f171a099c134815920360f1431a85d30c96196c40e906d1262063406b908f02da23e447b8b3b032e2a1c277872110a2067c4fd89ef03360694059416d8bc6099c13481592036226440e906d078a11147f380d700b620b441788ef0eae01ec5888ff9134205b20d2c57b0ad2256c465419786f211f20b6d08104e502a682e83c50c6a174c134881d20da11147f3818d03c2264c8478315144a10742218ff9049a1e5c4f787470336021c7ce88ad1f662ba45d9801d0faa266411b8ffd07e23fb41148c710d22006c054405b913218d41e282ef19f22bdc47582c5035a2fb411c806b04a60b4c1dd401580b6035c0b689ed002a1a1c59e401598ae00541418c5482db315c4558c5480b7315c02d84cd18a9056e33986330c4904ae1298c79093101e617284b280b7005462b864d18aa0a0c2a38687133e016c5e38b3680b7315c326801518aa17cc629899f171a151c44b82830ce619f42ed804102da0d6c0d68553078a035c2558959059a255c661806300b60b5412785c680b715842b1833509460edc2644015802a314c02d8cb9178e)) (q (ReplayFast.packedGroup 6 0x1a079cb8d15ae0354108409b9f563e547ce8fb31d26314c6fa81250d96026a072cb8f03f218645bc403d951200f44cf80391119038e33880e50d8d038617c80750929037e50e80db85c6039c07d40d789aa233206ac99f12b10346451899f0f0903160758392817b036412d401ba0ba31540cc8f9d115a3ecc574805d176641843ea8999046e3ff41f08fed045231c4348801b126502de0bc815d0f021ac2059c31f0692286c20140ab88f611e204dc97718e204a434740998efa0efa04ac467072e0dfa048c0310c05023e0778808810b05946314061866e1c9c1da8061144501f67108e1f156e1fb43b1407b921e09ca03cc66f0d5901ce3eb87a880b703cc07a8c8c809b2f1c59b404785c6306a012c8730a45008e12182e30045008642582cc803f0b8c2d84015863a3152007c3030ec20036402858e8013068c2b3855e8007002400188771899001e5d990870d221e644cc874720c209fc83981f48007267c5c6801512620024003826111420b7400180d7026e2984343800c800f000c00a8c5515de000c629800703c21a1426a80e3133e2e34540800f0002259c4e3804d003e0eec458400f98a6001c06b801500061a140f080e30042135400788b0803f037c1b58ae4800f0054498800301ae001c34384cf15e6003607c8851174d001e00a89310006035c2678025000e2a044b38b92800f314c00f800d000e036c56288b0800f314c00f800d000d0096629801f002a000c06b84cf00120f6c56382fd171a1b7c012821d0e3e036c56288b0804b0054629801f0006035c2678ac705fa011c4988af315022e3414586df0f1a009402d80db158a22c202dc73d00122a0406b871f12022f52023cc53003e000c06b84cf002a2b1c17e804701b62b14458404798a6007c00180d7099e005456382fd000d00c654f89e31479007e001801501ae0024133801f0042003c01880010bf900c65408b8d04d2226449884cf15e6003c00089eb15b2259c235894d1326271c43a8031150220bc57b89010e3a1a345bb8b2516421d82018c2fb1052026448088670b1a2c845bb402195022e3449884cf15e61b64088400f95022e3413488991262133c57983db158e20d417e83e705160eec562831f10ea0f5400782fb1052062c5a28a0d141e0d82007c74d105e234c3d980b6800f0f140a58b95092218d41e2809506e6106c643400380120f14001800705ba0984329808f001e184453081df15863152007c0d700120054001800718aa0f1427682dd0ca60984450808f18a6056c31a84df09ba325c5ca85d3158a264c2fe867d00d6038415c80f9133e212c58985e3031212541bb8231144a0c7c27c8501008e02c4219850d05f209c4370807511aa13044ad898c800f002400a80070006184430d8b8d133e04dc1718a60800f31547d5800918a6063435b8ee304ca0054498800309da0f142228fe701ae3c3426684d50c6a137c26e906d211e174c2fe807d1f2a2e344cf851d1d26008482e80070d0e19f4339860701f204dc80d885101c2003c02d827500f21ca44068c7500e61e643a387c1046e0f841148691210e2ecc57488ad1ff227ec023803112ae0c7c03583ff012a265a018c00309aa267c2768b130bc600545c681370ce619f4343863512620f1406b8ac10eae011c03d8028800f00240c686b71dc6099478684df09ba01f47ca851d0bfa135484784cd20da18d41e284451fce2e540aa864b0c860b1415f8ecd00620ef406c89ef0ee6203476b827518ea29440cc8f9d0f323ecc6388fed113a001a03cc9ef049a0b8c06840738ba63f9c5d18199134229440c8881313de3b3476b405b9f561dcc34e819118ea204c40689ef0e51011e07c8851133e2a7c0a6878904010086001800918a6137c26e807d133e3a4c0c686b71dc609947868f950a3a2e342fe84d5211e133483686351f56005449884ed078a11147f380d7113232e413483bb1326056476682fd00d6038480d80d9101a31d434e8ba304ea417401087990e8e016c1778cf915ee13cc16280730b92271419a804680e7406c4cf84ed078a111467c807305de2bdc11882c5025501ce0238a2480b7406c2228009031a3f9c7868ecd01b2203463a8f95174600843cc87471972226400a80d7105e03143e0823707e208a4348908717662ba44568ff913f6044a023c31f13be1f0411b83f104521a448438bb315d222b47fc817f0401008601081911341001e1fb800717661f5411b83f104521a44843800f8af6277c4e24007888a2ba4568901b1ffa05641a2858680073154004800304c2228432980150cca2b5c00780030ca6199413080c70d0e19cc33e80150bc6002413088a118a60f1431a85d315ae0b7406b8b8d133e2ae409b88511096062427389570e42232c2998a7d14120d24425885109ce0ca44cf8b9b173a2b5c44b895311661fec2c88bd907b6249c49f80071106253435a81bb05f5003e4cf8b128007315402d800918a6005456b8931171a267c09b8091002a2e3402d8c53133e04dc19480d70152225c6058ad712620f142f18b9b00061a14343867d0ce6182407c82cd10a22f5c3908bd914fa22cc091882d11de02ec3a88757164a10cc17b8711042e094c4d689b70e5a07f41c180aa80070054498805b15ae314c0048b8d133e178c0018b9b026e0ca406b80a90c6a225c60583c5008e) (ReplayFast.packedGroup 6 0x18e4dc82150f3900f63ce89b88013267c80d8c550c6a313c0e482471d260f147fc8f0d211e0064004806d05c6011462b8ad700c639fc01e81011869018e0228c5720da313c7058ff91fce3c347ca8df5070a3a4c0c1872904b614745fd8c750eb609d4123814318b629440438007a0ba11143cb8747115a2ba45d987d51f2a3e747718c551fce37d47d58fb3024a3fb45c38ffd0cee001c213907f210207643a14045878a19340224009912e11cc4cf8a890a361c840998a83178a2a6c550809b18aa18d462783c51272193419b85db099a2d8c4c7880500122e6405d80630051026e62b83911166006e3e987cb105900667f38f951bea0e140c1872904b614745fd8c750eb609d44cf8a892036417462a8445211e22ac62b906d0036417480d8f951bea0e14394825b0a3a2fec63a875b04ea1e5c3a381330ef21d747d5801914a2316c0a18e7f0f7a296200dce0b096a01b400d8e7f15be0c7c648807d0ec615a40838fab174501f6373892d134e02fc078879e803741742228fe71f2a37d41c2872904b614745fd8c750eb609d43cb87471dc631540a18c5b14a23e740438869115a2ba402e9061170e1bd41fd8e211c3e2adc03e87ed0ad2041a00cd05d18aa021c00d88ad00322ba42e582ba8097003462781c904210116627806d05c61c64522402b801a314462a86350056044c4138a89133e140c3c0877d008a27e425a837101363134025892d0dce2e340ac8adf120a2234589833b189e09642f1806d05c62afc094823106ee12544d880bf0c2606b403a83b505f205341cd85a701ee14f405981eb05f5026e01588270226026c4dc8c4e813700347868f951dc637d41c28c510d6e099428e8045005627e4544899f0a061df43c0837115962f64606889714f62a7454c8113096a11cc70588272036417462a908f1fce313c74985ef00da0b8c12381c9157e2d4c0c182c31362040415a8ecd01761ca45fd81551cfe19f476b8c7518ae41b40428a510eb60e44043809b04ea22cc50c8fed11d6290c2f38171035a17243a28ae9047605840034045808a00ac08988271372313a022c02b1512267c281877d0f02044c4138c51008a05240068f0d1f2a3b8c6fa838518a21adc132851d0056044c70588272036315431a908f1fce313c74985ef05c6091c0e48183055e3b343948bfb0cfa3b5c63a8a510eb63e74043827501d2315c07c80ec808b31344bc804502b227ec0258b1314f60cec62785e3096e01b41718231092a2afc4d88075076a0be4195839a81d3313c0e482e300da171c0fc80e882932f0c0068f0d1f2a3b8c6fa838518a21adc132851d00562a244cf85030efa1e040898e0b104e406c62a8635211e3f9c6278e930bde01b4171824703063b343948bfb1dae31d4528875b1f3a021c13a8149189e0b8c0368bc3041217b44fd8c5714f6176c49c84b701a9052608080ed9cfe0f14076410183f6186458940ed9fce3e546fa8143030a312410640e9857a0b0c62782e300da315431a85db1272171c2a281f11362129c29640d593621512015c02b189d02b617d87390a0d01fe482866e805701fc62880ad005600340e482108057313449686e7171a300406a8c4d125a2e340158c0112f21564544866081ab0b8c25780ef133e01b40a48a89017e058a056c00d03c6084203fc00d0d0e315402d8bbd09da00cc627404b989a25e45c685a080671a1c1718211056a0354626400d98a200cc0068c4e8067002c627400d98a200340f9803318a2003444f81f3109e214c42a8c4d0a223154025848702fa040403682e90f0602b44dc404b98a200344278c4d178621544298511113e07cc606804b095e108c485891317b6011c1718bf51512267c4ff80bb02aa019c1b6837111da280c62b40338712315401d806d021e03a403f8c5715ae00cc36240e983922a243c18c0d071207cc01d84af00da22d405d82e313622afc0aa8c5715ae033436280050bc6054a056c84f189a2f0c36584af079a247407480ed0da22b14000830b06da1cc442d80ad0f5105f642a8853040905560368c550c6a176c49c84cd005e0552025c85510a6144444f891d0eee08642ac804b13ce2e7c1b88a8912560bec4b0897e801b313c08781f318aa2d440be8c550c6a07cc1e68c51182a05fc257806d031205fc03681f3095e05f460a8c511786108c4858bdb008e244c1718a89019a02ec002800d12c906261c482e3116a306c05d868703922a24573899f0d8a14e42f181ad139205bc4b282f9121a0014066418582da41740b883f718aa3f9c6fa8ae900ba41840bc83b1156e0e5c487827b046e0f8458b829e82ff31440be8891111e25b442a820482fb315431a81f3079a2c5c62b40cd912205240c380cd00ce0bea0bcc74517a505c6222889c82db11143cc4165946628ac5394163920a0a320aeca89133e271a0adc86b06da13ba03cce7d1bea06fc03c40ab894202aa08ec243023905664cf8b8d08f9053662989b1029905565cc880503460b8c119414d96aa0be2094cb3712b221e2087cc4d1246043a010cb8d00422ae2091c7790079045e3bc88a682272a7c0994111933a0e62024c085121e0eb40248c06820f3f9c22282d8810b41fc840857b121e16040b18084820b3f9c222801a81ab2e3406a40d78d0a035a07dc0db085a1094562871a81eb417462a890f089e)))) (q (q (ReplayFast.packedGroup 6 0x13542d286c90c6a0f145448899189e175401f899f00d605742d18159120a16a40128033016601f40f58166804b313c21e844104a6009204bc00704d2099c65c84d50236313a045cff9088a22b2041cff9053102060e3858880ef02943d386e30f4e1bac55a85cb0e72090c3c587a480e7313c03682e3096a0724096802302d22e1201ec7790eba2a244cf803c809f37d40a182471e1a013c1e34065989e2afc03682e30392176c2e381470a8a07c40fc8b1c80c731345c686e70416240c29e817b0ba10186171893680430fc46248229078e1a444bb90871fda00845d9405d8e7201ca01fc2e5179d00f6373892d120a02b201cca890f861de44fb805a80672b7c0598906800f001c629402b989a24b43738a89009a1cfc5d4802a8047072401140278f3a0b8c15a40199ff2111438b400798a2001c5488027123a1dfc01c802718a200cc0038019007a0f7c0658c56807331343738575007100f60058c4e807331343738979171a044417b403398a2009c0198c5500321a1c5dd403383e6002c6274027800e2a44628873f004e31344968099175200aa013c007004e006401c8687003231541eb86530242200449a8032807325d401c8c4e80670ad416e8c4e804f00640138c550066314400386e9133e313c243815f0d0a13b426e83910f3a00e463e89eb05ba07244cf869f0e7e26e415c8081015224044f286931166300c58a403981e21de44dc40338ca60f145ca40278fea00660038c51003231344968a910e7e02645d4802a8033001c00c89ed18a22f8c4a98c5718aa009c6288019000e2f8c4f6895318ae12d462a84cd0c9a006a013c9750d0e0a0a00dc77901e2315c62781c90bb60b8c2ee806d01a9006662a801909aa1a144584019800e2a44628869f133e006c48e87831122043c6448c4f001621b408b850301fa12bc54e80270d0e0062013cc5702b62dfc013401b9dc637d41c28c510d6e09947ca8f0d0a3a001c01c88471cfe0fa43948bfb18ea1d6c4cf80330d0e2a442818a6f13d604c46268263203619f4339869f211e41746278e93048e050c62d8a511f3a21a43ca81150e8e00fc00d88ab18a9006e836805d133e02a404087bd0f4e1b7460185ed007a006a02ece0b00ba1bd41e38ecd18910176627905d1bea0e144238e7f07d21ca45fd8c75189a091c749814318b629447ca8ee30d6e099428e875b1f3a21a43ca81150e8e423c62a802d15d201745d990610faa09ac11b83e104521a44843907f210215ec2c082231d9a179a01fcf95007e2ba4766866b005900e6003899f00661a1c1318c510d3e03c43bc8781005600e440c84b715322a746278b5300da0b8c2f780bb1362018462781c905c601b462a84cd0bb6171c2a281f903e2020a030cc57182a17b4234803d112500e66288007133e00cc34382630f0200e4015403d872222ca01ccee31bea0e1462886b704ca3e54786851d189e3a4c0c1872917f631d43ad8007133e00cc34382630f0203c43bc867d0ce6315425a8b53015e2afc08685ed010a0b8c036901b211e41740e482470bde04047668e7f1dae050c5288c491f3a0f1c434879512ee0454016874715d209ec11b83e104521a448438bb3008a41b2019c007006631541e28c51108e313462781c905c60abc58280eb029500ce0038c510f021df401580f1056a0b8c627402b989a25e43738b8d16b1009e2b88bf48033313c09385db00da12bc62a81c908462fd4171849505ae05ac35381f903e209141618026800f001c00c807718a90066003802b0d0a00645448c51189e17540f0803318aa18d44cf803900c200640198007133e314444b8a89169e1c845e2803c80c301b445182e3056e034425a849501e203ac0738901079228045ab86dd17521b243d38349012e022c02d81f903da201202dcc4d07b6222201ec6f30f961f4c4454033989e001c0158685003231542cf83c901a100ae6288019189e07cc005402182e22ba200cc0070032313c0f08c4f01de0b8c0d0401998a2001c62780190d0600ec0058bf88033001c5dc8c54801b0db4447400798a200f4626892d0dce001c0068653189a2e341e2868718aa048440080c7126a13b44cf813516e10036544804d18aa003402580210246086c5d5400d933e2a245c686e70dd213b44468c4f00ca0b74078877912c5001e0068f0d1f2a37d41c2803d1cfa0fa4394825b0a3a31345c6802b078a3fe48478fe718a22fec63a875b04ea00640038019007a3134006868718aa0a0c62b80f3189d001e80d804b1512267c0ac802115723154091890516f22ce419d8c4f1d26382c03e85e3028605cc60b89c900c2294462b906d000d006601e8c4d0dce3144496802b078a3fe40068f0d189e3a4c00c8c4f001a1a1c62a8bbd00b613b401940199512267c4828c550c6a006460b887f0b2a01f2026c7310a29001e04380068097267c026403d805600346288c4f18aa012c0048487007a018c627815f133e2b5c16e81c90ca62a2428d872109ea090c08180d3189608e40d6895f067209f4218403d989e3154628800d0056012c00484871e1a1ba427684dd007a3154455906d078a194c0588c4f05ba0724217899f203641747ca8df5070a3a4c0c1872904b6147412384451ff2423c7f3851b09ea3eac2b98103189609d458987971cfe1d1c0a18ecd18b6230c0538c750209) (q (ReplayFast.packedGroup 6 0x99c49a8b5f0775005e60a8c510e7e2a4400388990eae1de41a18857012200c41f2400f800e31440048c55115621c4627860d0c3a2bbc007886d159a2794587400f989e13345d785db008212a419b83a2801b313c2ea81c9000e09a413386d318aa16b42d140098012001c65c4009801200946288c4f001607cc08783cd000e07244cf878315120a94144829504c221c44368c550c6a2b04006804700da12bc0078c57002e033421b8599000a260c2f68805010220fc14982910dd62732006c86d001a06044368783001a05ec569400f98aa133431a826900fa0eec0e8806900b223cc62a85c50bfe2e3c30b810a80133f9c7868f951bea0e140038ecd017a1474628826101b2203463a875b04ea1adc771826704d200948478899189e3a4c0c1819b1f3a021c0b6800905c601b4544899f10da00dc80d802f0042382c6278039000e3144012800904ce09a401b826118aa00fc62b803b0c6a2a2407880eb0f3a0f4c56283150216003c62781c905c6030c4cb8c57182a01b462884b501f6059420e8c91154e1024201809d00ce047c051809f014206cc0bb849b035e125c11c8a4f0272090c4028c2102ea001433640398bde0b0c0038c51004a002401b908f1fce3c347ca8df5070a3b3405e851d04c203644068c750eb609d474981830336021c62a803f18ae00ec836901b02da41743a38247133e2a2403682e31f3a1adc771889909e612d44bd89b1030e021403f87c1189208dc1e383f112ee00f2017cc4d1cfa016c373892d02b2241482e800100721d1c3ce89931c1601e41e389771fda05c45748045189e0b8c0968c4f0bb601b40a784b5005e0532022cc57029e02fc60b8045189a2a244cf890518a21b9c49680bf182e41b462b80391c162b7c02d826d1cfa406c627806d05c63a4c8478f951bea018c28984b516263eac3378b3b00ea26c42f183f5139203d2022c01d02f212d41d881870cdd00f61148fed0d2205c452440218ef2003e0038c51004a002401b908f1fce3c347ca8df5070a3b3405e851d04c203644068c750eb609d46278e930306066c0438c55007e315c01d8c1520da406c0b6905d0e8e091c0e482e31f3a1adc77188990eae1d741a1800f007a1f0473f82370286008201dc261182a313c0e4886d133e01b417188990c3611cc01d89f900961e1405b8a7b096a0e442f78a9d153205144d888b301ca02ec4498a4311d6270417b85e3035a096450286f6807f313c093881d133e313c01d89f90f0a03a42f7403780123144003826104d221b44cf8a89189e01b41718899079a21c425780ef0df600fc0038871025e120407783cd015612bc0048c5110da313c03682e3039217bc45c8c550c6a2b04028905d00120f34003826118aa18d45608c4f048e314417180ef0df600947f38f0d1f2a37d41c28ecd017a147406c880d18ea1d6c13a8e930306066c043816d1f3a1adc771908f11321d5c01d87790eba017455a803710e204bc6278127008900de62b906d068600f401b8b3b1cfe050c62483c712ee3fb40b883f70f8208dc1f882290d22421c5d98ad10e8a3eac6074051983622d405d80510c6a313c093806480a30484014403f989a016c02986e7171a056456f8c5500022afc05f831f0c6a264c560849f012e1394028402998ae18d462780ef0bde0724438812f090201b4171826104ce09a444c83bb05ce0bf401f8b6b0bda080c0fb80290472178c2f081ad041e1c044758581046a23f4110860b07d61382029cc4d171a314449686e7000e09843ab8899007a315410582270c6a2b04475404590e20f3462781c9099a176c57d862d077632b4035802880133c34628800704c237d41c28ecd01b2203463a8f951fce313c74981830336021c7ce80bd0a3a1d6c13a86b71dc6099c1348025211e3fe422282e31512267c004805300120094003899f15120f142228f0d18a209846fa83851d9a03644068c751f2a3f9c6278e930306066c0438ff9017a14743ad82751f3a1adc771908f048e01140398c570136406c04c86f5078e31240a18e7f20ba09cc83f9081169600f40524053989a39f4373892d15be24140a1804d063e016c0008c5520ba1e744c988ab093e41b4028901b013209cc37a907f21020f1c2c18b8a80a3313c00382691326099c3ce83bb00da0b8c130802510e204bc1738b6b09020144029805500ae06c416885bf059e04fc06485bd047631840d740a59c1601fa04dcc4f03920b8c27984b500da0f14133826910e203bc09780ab11721204107813d0c5e190c2208c7b18720cac198880505ce08ec17c80c301821382004c025000e099c134899f096a2a24627806d05c60f14628860d1872026c012800704c23144004804518ae302c56b8c4f03920f1425a860d1872099c134861b05c613cc4cf806d10e203bc09780ab0bde22e424080e5041e04f42208c7b144e0cc404082e70469026e62689790dce24b4026805b02f60004571879d13262c4c28985e313921dc403a82e7151a2afa04cc08b02da3f9c7f6801908923fe45c3801c812f082c1138bdd0b5d003e83f9081001e2ad203fcdf502861a5403f8e7e801f160c0074073a0da01cc837405b98a225e4626892d1176016a03ec3d115f500fe52b80eb040e17ba019c0f10f0617ba012cc55012e31340038cb904ce09a4369898b03ce2e34628892d0dce) (ReplayFast.packedGroup 6 0x44626893115e6004c56c8b12802700144368021002231344988af3125a31542668635000e0c7462782e307b62b1c17e86db004a1bbc037853b0a7e14dc1bb81db07a60b2438d40118012314a007cac509860f4c408400d8bc6001c3dc83310656050417a4009989e01b4003803503920c841718021137607bc00f800d025a008c2a6830d0b8e009c3ce83d301260be429f8241048a19f400d40059d9a0084009905d000e314c017901b1ff23c3462a80551bea0e1474980470e52203463a837d0d6e0024705803109da004431a831d189e036c0168e7d0286003c5c881b5075e11147718005078e00fc01b874712622b6445d8ad71f56310414e808b003230fc4238fe68027314c01880091c161adc78680071bea004c5c88c4f1d26036c62a831d0c6a01340168e7d02863b34007cdf51d26011c00780710211004e62983c50012382c35b8f0d1d9a004c62a8c4f05c6036c00a80391d9a004c6298c5500124174003802f20363fe47868df5070a036474980470c1e230c63a81b5075e11147d58acf006e1d1c026803118820a740458019187e3f9c4cf884701e2014201cc3c7000a3b8c32980c5132d005600385b7006a2b1450e818f0d41004e766800718a600bc80d84b5078a008401889310012382c35b8f0d15de00547d58c5520ba18d4026801305fe039c5798050802700b462782e300da26bc4c98c9120da004c77180b90ca6031401d8911050e19f43398253034e08e2009cfe71bea0e1406c8e7d07d2230c63a819901162ba45d98e93088a3fe400383af0c1e1dcc6168747000a0f1c6208c3f1ffa266402188c9012a004c01c40059d2637d473e8143000a313a018c007189a0024629803518aa0c742db863501fe037c6274017878a00d45828040801301640108017133e015c00485ec802f01646298c55000e00bc00b8635009a008402f85e3189e00c40108c4f05c6001c3dc832b0bc612d4498877913522bcc4a882ff07961d44398899314ba13444e48abb035a116c04487bb0cb62592018c031171a04da018cc4f05c61af4003802f0ef2272401883491512017202fc059133e2c4a018c635078a24bc51c848f0061017655d87bd14e1015e3bc85f50db61edc02b405b960a00b2020c041029501660038c4d18a600d425a8c550b6e0c743bc83c50c6a013402080ff005a1e7440d80b50692313c171806d0bde054448087df0f51015e54487a6802f00844988779150a005c13b404b8986012a01dc2df018a015a00cd05d18aa11147fc80190075015e1308ac5018d01562768ad704c21ba2029c6871495014662782e3000e2c4c62985e30c8e0dd43dc80db12f602bc195899313920382026c4dd07ba0c4a022c02112622a1445d8017158d00ee7fe803a8083099c1348a1c8077266414b829b00760f841148041008a148483688c8808711144cc88c91ff23f9c04181990e860a140458ab3176600e63ea8045007100f614e8c3f009a05c40214039807a00e41f0404d888a064a021c74715d22ecc13d804300820a3a025c4b701c5007e62781db003d011e1c28183189d011684481568087421c1154041a10e055a01fcf9f10d100f68478c448077423c11b4039a11e1a6a01bcb2d0f2d00c60958c4e805f1a1c047400f801e3a4c34a8417189e17a443e81d2805b315401a85b701fe0bd2011c023189d00360f7800c8057315418e86350b6e03fc01a83d280532a2441140258f022952010cc57000e26bc627401d823a313a00dc31700bd005e36d8844801f04ec627400d989e072400f879d0085002649686e715120132003c00718a5001603c80050231001e003800900563142003cc55189e003400781f3000e21c4133826905420a241528c51123a002439f878309fe033c57e8beb16be0084023883f07c62b140dc400f98a200340058c4e801b00340038260801b003c80d800711323144004800d18aa006c82e86b31e1a313c6fa83851d26060c3948bfb18ea066c7ca8f9d10d2096c28e875b0f2a1adc7668ee3048e009462b80171cfe050c62483c705621e643a38977003a21b44128cb9211e209c17184f3096a315c60a906d00da1acc2f78b53084226c44f282c3017611a404288930f823eac47c82370ec60fc460782291fde2172012c00711323144004800f0036007465c808c803b2f8c0258a2880373154007901b1e1a313c6fa83851d26060c3948bfb18ea001c0cd8f951f3a21a412d851d0eb61e547668cb918a21adc771800d211e072412380091ff2045400e8c55001e314400488ab0c9a13345778975096a006a00ecc5720da2bbc82e8747003a41746288c5715de41b47fc869f0d6e091c5488df50e661de40548e7f00ee050c62483c705621114139401d9c16005c73f814318920f1c4bb82b1005a2ba400e826b07622adc1cb844500f5005e62886e7108e2e3449881111175003e00388711e1a313c6fa83851d26060c3948bfb18ea066c7ca8f9d10d2096c28e875b0f2a3b3465c8c5518a21adc771800d211e072412380090e7e2a4444c899f001e315c8368aef004a1acc4368c15002e41747058bdb05c603bc257806d030e02ec37d8c1b056601fc5d48c4908d20f1c449897705623eac47c87990ad21d8c6078fef113a0fdc3e0823707e208a4348908717662b447fe8abd015604840144025800e32e404d402190e2))) (q (q (ReplayFast.packedGroup 4 0x16dc1ba8a8513c620945378a7701e200cc25b81f113a626c462f8220802700841718a4f035a001c629802b18aa16dc01783750c6a0c7460a8aef13f212d453d89d3153e0ce4648870b100a08d4192861100b5003e0108005001e2b644fb89a513ea001c4de8cc0801f0014010800f189a24c445d886d15e6001c629802f0026011428183c51516008456b84ed000a315431a8007063a1c6c20e840880270084002800f189a21b44988af31625004613480e7055d003e0108005000e003c56d88bb18a600bc014400f800e0084002801110da305435b8c53005e267c0078005189e001c62a831d0b6e18d46298035133e00bc07f89f914f62a7c06f400f80262c4c00c8c55189e001c190831d0c6a16dc07f80350672003c13480e70056024c1718b050cfa012476681c909b601b4017905d1d260054630801b1f563c346fa8385008e1ca44618c75048e39fc0a1810917222b3c00383af0c1e1dcc18e8a2b1cfe406c00383af20da29ec06e84b7153e3f9c3df803d1dc6013c620401b82de0a9c24a40198e0220ac45d80288027313c0368007005600bc62a81c906420b8c0108c1517821e0431a8007063a140c5428a8b0382004a00acc55003a08ec41c81f10441004e6278bc10e0e1e040d6850306ee08ec54585e105550046010800510da) (ReplayFast.packedGroup 3 0x76c0ef80de8023001c4fb89a514f612dc4e98a9f18a60dd42f18c4f05c608c4008801501e201840a789b1002500564d2817b0302292c5348a8b08321022009c267009500260038c53005e0dd42f18c550c6a0c7462782e3039200240b7805b04621254564801505c6293c0d6800718aa0c7431a85b701fe314c0158375096e2a7c4e98c9106722014385832508b21e740f885ee801b0084002800f10da00344988af31a622232006c007000a003c62985e318aa18d418e8c4f189a07242db816f006a00ac07f801319720032009cc4f189a314c00485e3039205bc1718375092a267c0098007002e315200acc55000e)) (q (ReplayFast.packedGroup 2 0x140038c5300021e0c0178028800b00040058c4e80030f140028021182a003c00680110042001c4fb89a5159212dc4e98a9f000200246268d3118a600bc62a8635063a004c0788050802726940bd818100a629a4545841908110046002800f001a27dc4d2800718a600bc62a8635063a313c53d8a9f0022) (ReplayFast.packedGroup 0 0x18a200040018c4e8003000462a800718a6035c627400198a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800600000804000200000000008000000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800600000804000200000000008000000a000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800600000804000200000000008000000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 115, 157, 174, 183, 205, 206, 219, 228, 235, 250] 0x40008100800600000804000200000000008000000a000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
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
