import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x15222414809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11f88e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2ec4e89b)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe0dba372)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1161ed)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd4da2246)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x149862))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43582d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe65c5388)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca12422843) (leaf 0xea1cc32863)) (.fork (leaf 0x15229c52889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da39462865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f81f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120890)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe3dc024e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3ac738af)) (.fork (leaf 0x13a2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb956b236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf05d9256)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb155b2b4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1298a2)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdedb624c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11e88c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf8dea25a)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2444688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16625c49883) (leaf 0x141852))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xee5d53a8)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1941a825)) (.fork (leaf 0x16629c51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10d18f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcf597242)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d88d) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc31853) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb2362)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc05792f0)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d8aa)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x128820)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12581a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3d877) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5)) (.fork (leaf 0x14227c4b81f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x111197) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb836e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc3d802fe)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfadee25c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc6d8623e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12789e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x10e1a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd5da4246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x112a23)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xeddd4254)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b43284d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7a0d416825)) (.fork (leaf 0x14e29451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d432835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe6dc638a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61dc39863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239434865)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbf57723a)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5702e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xca58d240)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe45c124e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf15db256)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x105177) (leaf 0x138840))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb255d2b8)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe9dcc252)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x10d197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b736c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc357f23c)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4781f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12e82c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a473869)) (.fork (leaf 0x15a2744888d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x10a16f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8569236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12b826)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35462855)) (.fork (leaf 0xda1942682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11318f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x122894)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdd5b3364)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc157b2f4)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf7de825a)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xda1ac3282d) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d432835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac678cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd219c32863)) (.fork (leaf 0x10d1a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x7)) (.fork (leaf 0x14227c4781f) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x123896)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e638c59873)) (.fork (leaf 0x115197) (leaf 0x144858))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe05b9370)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc4d82302)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc658523e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2ec4f89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12781e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd55a3246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc6250)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da39452865)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d88a)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x5602c)) (.fork (leaf 0x1be2844f81f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf4de2258)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc9d8c240)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe3dc037e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c437831) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2644a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf0dda256)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe95cb252)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdf5b724c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf95eb25a)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de39c578a7)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10616f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xeedd63aa)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1b43282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c62cc51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11218f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x122814)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xda19431825) (leaf 0xe7dc8250)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x610a212422843084)) (.fork (leaf 0x13e26c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x20238440861)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12589a)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x85)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12c828)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x123816)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11a804)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c4f897)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x114197) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc4581300)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfb5ef25c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x109151) (leaf 0xc758723e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1de1bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625c49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xee5d5254)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe75c7250)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbfd782ee)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x79072)) (.fork (leaf 0x1be27c4d897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf5de4258)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcad8e240)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be35c678c7)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe45c1380)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3a472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x15a29451825) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224447889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x106a0b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x110197) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12e8ac)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120810)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12b8a6)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b43284d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11518f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x129822)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12681c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e80c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf85e925a)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac32863)) (.fork (leaf 0x1161a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e434839) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c4e89b)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e634c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe0dba24c)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11f80e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfbdf025c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f2282c87910ee27ca281c363069a14061898315065913fe16c883709fb217419c4295852a0cb227dc4ab09f3027410444f781fa03fc19b44f594821bda279c7f70ff60cca278c213145e083a16cc83305b220da184c30d06120cb2188c297088d0c3e188830f065913be17182e9066d13b67348e7887b30f6466744eb87b23332274c3d91995139e1ec8cc889cb0f64663439f873e2f9a271c39f17c9137e1cf8be289bb0e7c5f044db873e2f7a1d5c3ab17b113661d58bd689ab0eac5ea44d387562f4a264c3ab17a10eb61d68bba897f0eb45dc44bd875a2eda25dc3ad176912e61d68bb2896f002c5d544b587c22d52259c3e116a512c61f08b5088ef0f845a7446d876a2cca1e6c3cd164511761e68b2087af0f5c58a442787ae2c4a1d7cb05084e0ebc57b4457884e2bca22ac9db0ef5114e4ef857288a3277c293409193b20242227c9b508971e44478444786ba0d32222c9e50d4229d434f443f8c22184c4f9443381e627821f7cce10f26338a1ecccc3000233120d2c1a513c90f264f080ef005203d21e3c8cb119a0cca02cc2bf00b20b1a1d8cb2b0ac22cb21d6cbaf06b62ec21d5cbcd179e054e32c815313c90e7e5ed837317b903865cd8b9914422dba06dcb8301b62e12005c00b172a2e0c5c2839500160f7c1f08b9501c22d145aa8b6700160f841da8b9501c22e5c5bd8b7d16de2d8c5a9843316850e565ac8a1f16b503865c28b831676285c59e400b887e03841f08b5707be2d241ec8b39079a2ca41d5839f075a0ec41e38395001639dc73a8ab88017002c5634395872a2b521e3c3c715bd0ec61d88aec875b0eb457e439f873e2c321d5c3c9163503861f083df076a0f341eb8b6b16da2d645ad8b55168a2d1c59d8b3d166a2c8c58a80e1075e0eac57a8af715e22b940dd8ae281c32c1457f8b0101c20fba21fc3e107be0ed45bf8b8116de10ac5b38b55168e10ce5998b2b14222cb2215cb6f16b2286c5ad4427884e2b8419f8ae2884f0eac57243ef8bca27821f0cb4b06de2d321efc3b507b22cda1dac3df07c20ed41d783ab160e2c245808af515ee2bc457281b915c50f861eb8b1687bf0f3459243d987b20f5c1e48b1887b30f3459343d7961e000c58843cd963a0d0c58f43c9873e0ed4585439f875a0e7c57d43ad87620eb457543b1878e0ec456e43c7878e0f2473a8e73156d0f260058ac4878f0e5456943b5873e0ebc57c439f875a0e7c57443ad87620eb456d43b187620ed47398e7115690ed60058ac287630e5456843af873e0eac573439f875a0e7c56c43ad875a0ebc7388e6f15650ebe0058ac0875b0e5456743ab873e2b5c1d583ad1cda39ac55743ad80162af21d5c39515950e7e1cf83ab1cde39b455843ab80162afa1cfcacd072b2774564400b93b22aea004c00914da002a1c1c00914d6002a1c0c00914d2002a1bfc00914ce002a1bdc00914b6002a003c009148a002a002c0051406001a1b9c0051402001a1b7c00513fe001a001c00513fa001a000c00113f6000a1adc00113f2000a1a1c00113ee000a19fc00113ea000a19cc9df13b627ba19bc9dd13b227b2199c9db13be27aa196c9d913ba27a2195c9d500150c9e4e9800a863b273c005431b938e002a18cc96d00150c1e4b5800a860b25a400542f392ce002a178c8a700150bbe3d3800685db1e9400342df8f46001a16ec7a1000d0b663cf800685a71e7400342b38f36001a158c799000d0abe3cb8006855b1e5400342a78ee2000a150c76f00050a263b68002850f1d7c00542858cda001a141c669000d0a06332800684ff198c003427d8c56000a13dc629000509d6312800284bb161c003425b8b0a001a12cc583000d095e2c0800684a7153400142518a96000a127c549000509262a380028483150c00342378a82001a118c53f000d08be29e8006845b14ec003422b8a72001a114c537000d089e29a8006844314cc003420b8a62001a0f0c505000506fe2818002837b140400141bb89fe000a0dcc4fd000506b600384fb0009066e00384f90009062e00384f70009062600384f50009061e00384f30009061600384f10009060e00184ef0001060600184ed0001058e00184eb0001058600184e90001057e00184e70001057600184e50001056e00484e30015056625f800882af12ec004415589720022093c45100110496227800882470e04004412186fe002208dc289000904661438004822f0a0c00240e78502001206ec27f0009035613d800481a7096c00040d184a60022067c251001103360b180048193058400240c782be0012062c15d0009030e0ad8004815f056400240ad82ae0012055c155000902a60938000814f049400040a582460002051c12100010286057800480f702b400240798156001203bc0a9000901d6053800480e70294002407181460012037c0a1000901ae03d800080d301e4000406780ea0002032c0730001018e038800080c301bc000405f80d6001202ec0690009016e033800480b30194002404b80c6001201fc061000900ae02e80048053016c002402780b20012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2782240c48113cd17e62ff89e08a9f0d0c2a744e18c06278225ec5f913c112c630089e087af17f44f043958012138205cc4bd01722e8c0708b9917362e943078b8517122dcc1eb8b590b362d6a05cc73f09622e145c1839509622e0c39f80b907ae2dd45ae84770db60ec422e84270e02115c5778a0715e10e565b78b73072a0f5a05ccb5901722d6a0c7c18f13c51d864f389b70db21a3a3afc0c1017e0cb23aec7310abe1732295c7910a551d6e4f28145035e06aa048c56101211d5e20d842f12a224aa3a9c393065903d607a89e08e031c0458144b189622e3224cc4991c791d0624c8e3a8e7f12c45c743b187622cba36dc6db167d1cf601d805f0581105e10c8217066e09ac20b82c68e770a5c14d895912451cde70b89531c311cd609d80cd03d91cce69982eb1a691b0e1a1830d0d851c3e636870f18dd1cbe6be885f1afd037615f80dd05811cae35a81c906721c9e00283368e2732a41268ca68e2331ec63e8c6d18de31845218c588e0f0d2c50c83548e0b1d3c38d40a5858e281416140a3814a028c0d245238a02122a02bc0570a4627822eac351149e0d2a2c3c9590a1719a4491450784de128c1dc44b790b6215c4f944b38a16279a236c26b07ce0ef2215c26f092a0ee21f0c7f9130d0f7e10a8210876b110c0b58412849b0ed4126875313c90ed63ab89e0875b15bc2fc43ab8b0e279a1cfc9e50cae18da06dc38f08360ee206cc33f0a0d002e3828707073e0eac1e68bcb075a12cc236800b076a0f7c1f08bab17322eb45ac842b01b22d6c5cd85a7165903665998b4701b62d6c5ac8b9b17322cec59e80d90baa278206dcb5516862d4c5b48b7b01b62e42236c46d16c612dc0708b76896712dc07084b316f62e4c0058bac8e0f2fa45f94705980a2fda25fcbe917e10f3625f870509622e4c1e684b316f91c165d484b1171a2e0c5c28ba71736288c5cc44b1879a2de45bb842b07af0ebc5af43cd875e11b45b243af89621c1438383cd07ae1c041d7470787622cc2382c6db16811c0638089e115fe148c580470195fe015c58046fd996a001c65b46fb99de001467846ef99fa0a6c67f43798dde27846d483791b551bbe6d488a11b5518ce706842f1c1d12663198e39093238da319c63313cd1ba672c83831cb512d673080091cc512ce2368b69096a1b6c1ef8b4488db12cc37483b108d91ba636d8b428dbb0e1c29b46db9676027c59e46cb97322e6c30f861906711b166968d411a8634cc69a8d2714a6347a361c08700f91b0619c86bf86de0cda35dc00105261aea35ec2ed06711ade3f086b68d77099412f46b992562a74492455b8ab61bda1f8cded07e237ba35bc7e706711abe1b186a68d5b20142ab854e8d5727944ac85310d561e3435446ab8cd21f52354c53106651a9e3d787b5069909064f2869b04fe090419c46a590622a8c41c427f93ca18dc13f869a8d470c0c17c83368d4300ec18182c08d2f07240c6468f93ce260455189888d170d0c344808100f91a26037807303d11a1e050807903d1121624289e68d0b279c4da88bf13011a0e45b88b906651a064f085fd0cb219fe3048338882f085410b821b066e0bd420b89f08cfb07340e7832c8cf30b1c02c83c10772046433c467b932622bc4c54679818a0cda33bc23d13c5035606a83368ceb1e44429467386c60d942e74671942607b2337c217026e07ba336c0d7007a278a20bc41705ee0b1a335c1cf00f919a63d687b30665199e05b89e080af149402b89e48ccb10741c883b88cc70f9c1f483368cc30e941d1832c8cbf20dc54a88388cb327842fe82570bf1192e27782c08a8b214c2a288488c8f085c10840ab8412083c055864584320cda321c95f0c6d190630d861d13e518fe482890111fe240c19c86150c2f185c4f9463d9bda241c6f7463b83d2283c0f646378d32279231ac3e902720efa29fc8130a7d16362c688fa8c6738dc4cc8e388c5f242448789f28c57230c46083328c53308c61c462798da087463746258f1e184e4298a7b109903de07b89e08c230e3c2a141a993ca06ac51681a88c1b23d454c88f88bf7194c47845f79c420dfc711454584b615122f5cded1bde245448b833881f3278412380f88bd303e44f040f393c228540794571869e29541a5409f813e15c44f045e79aae35a22f2cdb506f636da2d4ce430b51174e24b84828b5f295c24345ad871e12022d5c807101e0d2a2b1c5631c9916a62b18e4a8b1f240447f89f28b1b26c44d489f28b130e242be4587891228f423f45858bfe29c43004573936a15ca2c1c58d0a9d1606367862c8aff126c242457d93ce12ac2a1457992b2249a2bacded07d637ba2b9c7911091158e72383811c91155652c83528aa315444f0454d93c214842a645538dc21b7c1994549901a15222a8c5f914fe17ea2a6c9e10e9e16442fc425184a20cca2a5c8bf089d15264058332835706ac4f24547877a292c1df454393ce07442a1454585de0ce22a1c497090d15063a7871e8a7f2044199453d8db2279a260c381098114ee24189e68a730a44145832c8a6f0ee41e080c507ce0cda29ac9e502a210f40d24295853a0a52299c145042514c64f286530d3114be4288a9b109d14ae4da87f9109106a60d489e48a5300244ad89b113ad149e46388c90665143e3da894f0fa914364da89e68a1712ac23f44fd90b2) (ReplayFast.packedGroup 6 0xafa477c20d1456083a476c0d906650bce1798307124d23ae4f180dd10c61da2474c9e3084604f4474816f031d23a64f18423027a09940c788e582da0cb246ec7d50fb20abc12048d9871a0e2c196414d826205343b848d78262059c3b848c792b2248a45ec2c114920b1245dc8b111660cca450c8b1114122ae06483be9153240c4828338914f05ac4f148a593c606cc01d819091431ddc34c475387221d4a44ac13d085a09bc2838a5d076d15de2bb8940911700c405e81690ed921fe0ed81d9065921e601a886090ef099c3bd4871849a1c6a435c265065a04cc1cc81d910d3052c3b8486793c610b409e8865831a28c40c74863835e06cc19b486184de10b415f484193c608e4098818e905f279c4c988b50bf900ce01981730ed91fce2ce854e85530aa4155832c854f1e2c3be428985120a9c47847a99b9e378a3cfcdcf1bbd137e6e28da109bd1e766c08d908f3735746b947999aba35ba3cbcd391a9d1e566878d228dfb343c69446ef8dfa1bba3c0cc73190d1dce6398c8c8e571b0462e471398923172380cc4918c5136e26d8c388df72fec60a402d805a303a374cbfb181d1396272879f1abd139625d879d1aa112ee22b87131a75115e1f786fb1a490fbe1f784570976139466c43ef87de344222bc6e908ae1e6c64f46e98dd21e6464446e98db61e5c63a46db8d821e5462f46c18d821dcc62546c189b61c0461d44db89721ba461244b9805a136c608402d899212e45fe400f801e003419f804f0a7200b2319c3030fca1fbc17c86c08bef1ac40e0872a8b0322cc1ad86530c7216022bbc8a50f0114b64b1852c89a327342bb437d93961fca04ac37d0129047e268811e875f0ebc3d443b1875e2e241d886db174113261d784c90c662e2a24cc5f709311e962fb87a48f431e843d2482d9bd637f2415cde91bf920a66f58dfa904f37a46fd48219b96376a40fcdcb1bb1206e6cc84e8903335ec6c648179af23632409cd7b1b1520466bc8d8a9017355c6b547eb9a5e35123f3cd311a891f866988d468fa7137468d43d999260f623e8cc9507b11f266358c7e8f8f31a463f47c598d632023e0cc4118a9002e0058c308f6b002c61747a9971213221d7c7a9075e2d823d4cb5d16e912d672884b489c7393c25a44d99ca2395225fce4f1ca902e605c8c18884f02e460b400b8172002c60d43cd884e2ffa05cc7a9097e138c26c80b9079a2f223d4c42718051e9e2138c00896b394c25a45639c8a158a24cce3509311e9671984988e8338c43a047a39c5e1d022fbce0b0bed1e8670485f68d5b381c35645e59c0a1ab2275ce0109d513a66d384e889cf369427343799b4617941bc8dae8bcb17946dd479f9a9a1e7669b87139a421bee1f78d0c89bb337c26e44d599ba1352269ccdb09a51bbe66b84ba87df139437786fb19aa0fbc67246fb8df633ca377c6ef1a010f6665283d888ef328c23b445d9942117237ecc9d08ad13963cd84e50dfa326c3898caa8dfb1bf465c479b990a1e66638879798b61e566238773986e1c0661086e9981a136e25c8bf889932e7c1d844b98db61ba426d84c917822e7425c46e997d22faa36dcb870c672d745b8425f95e2097a276caef04bd12d627684b50dd2397a25ac4b51ccd13b627686330dd23972319c4b51cc917de2fb8e1f0c6638522fbc5f71c511ab63568e1d0c66384a356c5f71c4d13ae2758e1b0c663842275c5f71c4913a627483791b6513a62f28dbe89cf139c1bc8db089cf17946de44df89be0de46d644df8bca36e226ec4dd09be0fbc67644df8df633ea26ec6ef1a11135626a84dd07de33aa26ec6fb19f113563778d0689a7134c26a83ef19d1135637d8cf689a71bbc68244bb8976134c1f78ce689a71bec67a44bb8dde340a1ecc3d909761c4c65944bb8dfa330223bc4eb08ee1c4c65844778dfa32fa22ec4e908ba1c4c657445d8dfa32f222bc4e708ae1c4c65644578dfa32ea213c42709be02e45e284d4884f2fa45f743b18762137426984bb17850ec65f48bec84bf11dc36d83b108ba109c22b870081ab0004163805901aa097a1f0c497094a0f8233ac4ad0ce919ae1a1809d0cd504a61ad8171029604a234cc0010f561e343b9407d8686021403e464386b60e34099812881670d0c059809d00f9149602689e50a4a190a34bc3430d5919c610b81370ce219ba33dc9e300761a5a323c3430cd5190633d89e68c7f0514323458391fe2404320863e890f0004132838b04bd120e447889d1136199c1a94051809a279402889590d31002600489d683270d0c2c141658b9629dc2e8414786e60fa40a381af027205920c8c9e3032228940c940f793ce121c52c848281e703cc07b40b186de02c234dc69b13c91dfe24389e688ff11fc4f344898912279a34ec69d13c91a7e34f89e48efb00043b9437f86fe25ba1c0c3811391135e00287a887070e0c26b458b86de162a294c8950a51114e04f84528cb7054c4ef865a8ef7000412f437b86f622aa3b8c35b02510e161bd83848edf0d0c03e476d867e00b23b5c37302c9069e0d389e4832f065c4f147698322278a036c00300d906360c689e28c5b064c4f14195832a278a12ac35b0c59001e00382548ecf0e0c4e84765930a279a3b1c98913cd1cfe00489d68c0726044f346019316279a2ffc98713cd17f64c189e681e303c44f040ef81de))) (q (ReplayFast.packedGroup 6 0xcb2559c7f913cd2ac631c8254955f22fc4f34aa382c21fdc3c78a52953b27641634a99917e253c22741938aae064a528c4810ede2a52366c9970d9a294254ac39707320cb2549c50901b10d5e1ba8356952313b440f49d19a16344a180c0b502d2274217ec2fd060227c2506c4b909b618a40db8c0880e7278407a8a0d0bd101be037807303d5282e6c183799416364c1bc4a8b80420064322809b11dd042e085860f13c12a2603c80a103d501ee03a807b03d52a1e36b86d506652a165cd8b990216277c4f04a7780ea29da53fc74b13c11d9e4d087668cef19dc53ec71f15221c72180cd33060234d2529c6830eee1df217ecd3505fa34ca3cecd3314a634d226fc79d09bd29e66e68dd094ef01ec0f44897912e21ec43a450f8f22143a0cbc9e3032e28240ca4a758e362a043914a7192a2230c495444b929e112a537c951124501de0f3807703d929b66308c7692c717945038962806f00dc0d981988c8b085c32249578616126c2454947928e255c25b46dd93ce12ac0e880f684db128c13686dc8b0b16144f04a6b936a1902523c2c3148e0b0250bc527142d00e620d803894d30fe419b8915145d299e06e873d066d298e6c38df71b2a37942738a5f940e375252dc55d0671295e2d285a30665295604f884894a326e44c64a4f8aae1ddc1994a4b91f62a2c47a4a45809203ca520c13113c528f6398855f0b9100e645e8039082d28de3698997131926de36c89b71319192e147864a946b09c406d4a2f80060ce2515c26f0cf1289e3c7877c942b084450a820c944722744294a218472079a50fc1350771286e4af844e943322bc50bc9b5131901c6219807101dd0a86267831084a3078415082509427347c69f8d0b0f291da64f080f501e6026c0248662886b26dc3014415882a10d20e0cc1d183e07040e483368cff181c33f40af831e02bc3b44a1193c20f5c53c84b084d309a416341038a420f5a080c101020627c22d6c9e7092a16b21f3c3e704d60eda04cc4970131276e12687490421269e1b98338928b272c41a47758b321c7239bc7370ee9206e2c88724879b269c60589e513c62fdc0db83cd1826309a3d3c737128913b64ed881a89bf13b44ed84de89d71cdc275437993b60de2377c9a70f4d0fbe4b886ee84bf269c4b8825f07de34a2269c97109a513564b884d48fa725c43e94a0f934e0f3205cc9a70171139612f8971134e13946b74457934e25c412f84568e57269c12f872a8db7269c12f86da8977097c4d389710976353a016c25f134e00b226dc9a704be136a25cc9a704be12e2264c9a704be1322070c9a704be0382360c9a704be1b0463147c180161f023d0c7370f41126639b84988f4b1cdc3d246ad8e6e1ab22f2c7370bc920862768820903f13b440f44e793b6139a274c9db1b3613a2505c4ed1b8d281e2768dc8940b16542cb8332895f12bc21c8377049613341ca4a038b2a165c1e34a01829e1dc2025c18f009606524ffc3370cc609ac1dd49fd8c4e31ea4fdc931126a27ca4fcc9e103121454340480593b20e144f848039006201419949f793c600f411c886693eb34cc3198d34939b21ec4e649ef8a42257c3ea423398da08cc63749ed85260a6419649eb93ce1b644dc860293d315a442649df9736183c5cc49d985ca0b9c4f849d7911e21d23dac27106461584419408f811a023c41941ef811208640f744278e6e379c1d8882d0f4a17941a8c5630f4616a44ec429f86aa0d4414f89108017269c3da8427181227744eb800a884f109c00549dd836e2fd2276cdc1118a370a12fc9e309da010412f49db9b3e22146ce49d99cae12d24ebc3cd0171275621d84128063278c018841d13a704f40c747838f061df208fc11f11f125964b289e493a300c43b641bb837606e425e49cf84e227362af8832939729dc41d49c985be0b4c41a49c793c20ce428b8680938b27944ac852111b917e64f086070aca17e2022c02f008a1db24dfc43d082526ee3c888fc9367256429087d4936300d43b64967846e08bc2e3455193c215bc2a8411f856623c2064c0c9066d024e08f8092813312ac245407f813201fa004c9b30011096e424896710a6096c19c47759bce20b44a283b19bee37e42ba8ddd1bc10ebe3ba877c86070c0c15e40e1875e03841d849af9a26349a0dbcc1d036e307a4d4c4fd0c2614bc3c485670671269e5df813f17791a7e4f2864d11f20a1434f499990ba159c42749899ba237821cfc4bf09c5089e4f2839f0cae089a4c3cc1d0d6a307a4c2cc451899260e09e81e69303125c2454955827a0efa004c95500111f6e152829f06591f663ec8a970fb525d660e86b1183d25c6668827119a525061f2894092df214c12d8848844f089c34f496d84aa0cca3c2c33909fa1e1442a496b9aea361a03fc07f0edd09060c48185045209024b4c37513c1014e029888a84f309e43bd49678f0a214c16f87dc92cb25441cf49639baa256e6f28df692a70dd4383494b8f22253c3ee49458f4217942b187a3097e16a4271494187c627c2386c70d06710d461a88a51069924f66268c60927324e454b893b8a3225643ed49398a3225643ec493789fa0ce43c288529267138453d83d6923b278430385670bf1246e24d8480923310741da4435886a104a3f6c237045e172a3f4c7ed0fd227ca488c0bb017a0cb2485c423007a) (q (ReplayFast.packedGroup 6 0x1b960de81b9159610b416144d1826621a2159cc3303a630d2158cc5918ca27f2129c9e7092a0c2c240411f85661b944f384d10f560abc129811f12a228a414682b1062e074c3c48890954300ec16045b787ae16dc06c4a2982be147c59d489182be279c24b848107320e5c28f866916521f7c4f0889d0ebe2cda158c2b116562512436c35506ca2c923d5c11f02be1b944f38253099e19a4537411f9656134412982b10f560ccc13d8951023d1eae3fb89448f07279c591847e8ddb0f0451483bc8dcf0d8c59e46e589a20ac459587f9128913462688951023e09ec129858689a31e24525841b09a22d222a0c54113c1192e01d82e9148d13460cd818916950e0601d864a84a70ac412942b38562094c1588b2b033606240d684d107020acc3fa883b10da29a2371ca5f1bc914163d587b106650ace5a682b313ce1b8c3c48a4a89a309ec4a8811e87032d3459582b313ce0ac437282b3169a254408f86570562134437687f50dce0e044f3838f08360ac4595819b031206b43c18a5714d21e244488a4b11522454484871f16a61d1428246e595421b8c3c48a4a8dc7066c0c488a9122a106c5a345058a0a20ea268c1d30dc61b94268819b0f121fd459c4b4d85622d541298b4c96ab254449148e582de2392159c2b3083610bc4a8892a84a71e2412948878f020fba317c2b10f12292c42988870c5d0ace159878914950ace40386010562066c0c488a9056624545aa8b53071e2544491825316992d5640382b1165625125a9c26f16a5010602089e296a712541e04b51808217225a7c79909bd2d364a88ac904f6047a5a5c8a9122a09bc25183b6969304f44f142af855e0bb45254b47892a09bc1c783c0844b31b41128c6e968b31143138c4d14d92d0e24b81ec83df04f40f742ef871e125c4aa42b185620bbc52541ef847207ba5a0c78914960bbc3094b3f86ea02dc1a74b3d86ea02dc1a94b3b8cd21f6259cc61308a6213259bc31706952cd609a812896672cbc4f08b8313be12e2598c645042513262648b2f96b2166c5ad4b2d989e318457a4b2b855a0b745254b298a42226c3ef4b27946a34aa592c55f106116b624a838f0b5a28fc2444963957e258a4aac41d12a9094e129824f10992c8e530848496431b3c3688332954320c455088348993132407089df1709243e24b89548703243c52582b10701293e4a28a4f0cbd2c7e4a888ad12512a6e47b8a9b11f12c760b881730a012c6e0b7816d0a012c664f3839b0db92c5e01f805d05852c56135846d14520f02528c35914a12c4e398871c962334cc3518d34961f117463b8c8a961b34cc4d38d349617016c01580f096130e24215499d8dfa267244bc65711f90b6e02b82db0fa9190e09983b8829f053c321445d92e211721f7c97107dd11de4b884768fa325c43e843d992e20f6222bc97108ad12ee4b884ba8b27164c44b4b078e9e1a6a39bcddd09ba379439b882d1ba21e9c6e6863d1bed1a9e185835d0d4d2c16060804d0ed92c0e256844a8ecb279c4cb87f90ec92c064f285210c6d2bfe45c8ab0930b04ec1f483be82af31ec388870f130905560ab8155077d2bf625181e6919f10bc46788c507712bee4e0856d10952be64f285210e9e09fa57bcd330fde34d257ac62718ed124e2498382954f23c455388f295e737cc6fa863d1b9a1e7a570cded1bde245c57049999326286249bc999126d2bc604480d695df085c0f64aed83da07a411e85610b912bae06283c095d315ac25e4a5b94b613fa56dc6d915b52a8e42c8aa295cf22a43c488fa95cb086c10a89f095c7005c00885008293085c0a48a148e531ca43a287228483090449c461b8caa095230ac6150c3617aa4b8cc99047a325a05cc971017228e460940b9817230aa51ccc1d183e302c51c8c0895c337b44508dee95bf08c419c4add83ce033c0f4439d839a0e745004a3b947607924b0c961087623e256dc7490e35184630889e695b327940b581a495af16742cf833295ab06d40d889f095a722d42a9898c8a9f155c2a7484b90922a7c4254a89913a223c1aa407b866e1914045806f80f62a2403780b095a30d741378058959f2fdc37d89e3184e30a40db8c090dd120de1b288368fb70dd43ed857094870a345214acd8cae25444784acb80820362551c779128929a627e83390f12214a528c36113e1290e1ae8354940f200c4fc455193c2226c2a8499d9a7a1ccc50947c9933a0e023e2c7c90f8a31b46378c651486316212ec5cb04ba1722410c59b0e39207e52889e689db13b441044e989d22082269c4e9103d117622e84d292e302e46164821940e208226eca071bad135626a897109ba3472529c4d51a3128d626a8d1689cf365c273423d847a278a4fcc18114a51df60c188cb0cd209c43be49cb83022a8a366c7f90d9927263bb8a3490371d3c40d4747830e27e2305c5910e8e182c1eb47f3883610bc35c45598da215643f9414d82ce0532455c12f115500ce14e80328603013418049a78fca1a8c3f789a691430fec53440099132002216fc2d305be272c4e447ff8ffe228222ac27108a91bee37786fa95931ee43db8332885326d43004425885210944f84ac7932e17fa562c6610ef52b0e0f28ac1827a278a55fcd9509cd2af629086369577231445f8480957327944a8827e956f1fec2b5852e956b10c41c1487790ee) (ReplayFast.packedGroup 6 0x8fc1b684929347125c50f499f9346267c4f94ba395ae2ba25d0c3330ab315ac2ac4ae98e9e1c14547871e91e327844f288f10a42226c574436786ce0e0a5cfc8bf136a28da247c4a7091e1dfa5cec7950f2d0ab616e82ad11ed2e5e1b182be96d319a45b44b9593ce0c2c2d64b898f122e225c9c7510e7d171e11885c69723026c19b47e99a661fa469a4b8f8c1205925c6c21b042a294450c414f829e278a5c5c0030c8924de44d8936971324544794b878f0e1f943eb4b8189fa14ba309c7890c252dfe5908b1293d321744f4454f8dae153a5bec9ad13e52dee326891715352de60e9871c96ef245426b4ac98aae2b22115c22b0b992dd61b88359069d2dce4688944959b221443d834c8adb1e44566405180a20cca2a7c56d0a9d2dc627e855d0cbd2d9e2c8859916cd2db628f80d89657221443d834e854f1ddc15348a38d5a0d42446c8a3111a163a1cfc4990e820e7a580c1d516a126663fc899893af2fdc159489f913e1cfa0a1c7f513ad04ae0a1812a94e72a8c52d4a078eee20ca35ac6df0dc219a42a9878d140d1ac635886b5067112f64f084bd04f62c021cec131073918064da84ab0c011d1e4f0874f138d17e611e8b2a89c3066c0c5867f09c229cc2fc45158cfe1d1c28a8b6b94f6138246ec9e50a421d3c44d863711ba09ec3344a938a262a4c199464f915223ec30687870c9e0ce25acc09f042512f64f0889b13ca148425e824f11e319a44784b5182621dc2597c9c108952bce11085cf041608b434d4221844208c434d4a0d8c9e183248dc9e70616246a4e2c36f067125c609e88688b271ebc2c948f193ca148444d86591389010e5ac85cc805f00bc02147a38442171a2bec90d122627ca248c8f10665123654f883089171f9419c44398f2210e21cfc5630b520e7a21cc89b0ade27044254409846e24ea203c51f159510166ee8de115e5049e3d185a88243049c0904403824e100a090ca5113e204841aa440394a227c4090834e87fb279c24684a70efd0c46246849113e1056625289a50771053e1fe84030afa04f443484390ff216542cb814f0da6285a0a7c3fd080615f409e886908721fe42ca8597142e053c2b0857d07fa100c09e87f90916100c1fe8407129e2dac0928158829f15f41fe8403027a1fe424583fd080615f409e8869062210e42cb8553080e10143fc85990812253c24b8b6b061627240928833110a0b1c02c82bf023200d40a743118afa10e42cb8553080e166c20287f90b3204f420183fd069a0c4444288330eee2d2c2454869894a264c1dc443988721cc42be86d30e391eae11e871c887315f43fc84388e6f21a439b42b385662cbc506442790d2109a3d3c8690f4d1e5e3d5879684bf0acc597897104bd202e3d5880a8bcf1eac2f344e58f562cbc159897109c9115e59782b308ad1cae59782b30e551b6e59782b30db500b6597802c89b72cbc15984da89732cbc25c40e1965e0382314c2b30c511b061598b2f0d811f0615987c080170acc0058c4118ad158e43485628b5321a42d44add8f56354a4fcc2b3187d1b961598c3c8c831eac6aa44398afa100c1fe84070872049c21b812516da27945b5882f0dbe1b8433489f90dc910e656e84390afa04f411e81d30dbe1b84320849707fa100c2454add8afa04f41fe8403117e2b724fcc1610f1a27e256eca650772264c4da898c8c83100c1fe8407129e0ee41e181ed03ce28642b08321110a19a43204a65894a125c2fe4a19858e016408c8644836308d40d88194887328642b0857d0e3a04f420183fd080e253c245815983a6125c5a58b6b12f625f40f48add14ca056410c86510872198c5288058943315f409e840307fa122c20383fd16a2242c2be813d08061024202894f16962dac4c9811913ae2dc44428059057e00d40a78a1896e3264c45a83fd080e253c2e48041057e0d7441988e116e22862320c8b5132624bc4708832891722fc4da86010c8212941dc414f892e074c32281ed046a08ec2458501029e2dd43b8448b89160d5425484a716e52dd60a9854a96e704844f84b718dbe1b84334892e96c72d8c1634b6d824a100c1fe813d07792d46163888512162d4416149d78f5e275a5b5c13d092e0f0a5adc7310eba2d6c0b248f18c561954478496792ce1f5a5b4c89b0a3a1f523b6c35b0a010b4e4b384fd06720b4c41c46518f2223ea028c65100a1010e021876c8913279c2448a3f09012d364e1884a8afb279c20183fd080a253c2be8611027a125c5a589c3078622b43c88b4c96cf27841ba834a96cb0d3450e835496c722145a84b618c9a241454d4b5f801e140254eca5115391c360e9871c8e171c2c3864b5d813603c25adc04116b3221415f4b5782661dc2566c9c11599003e01a80c1001d2d56118869c969b241c47d4b05806a2c125a5c13d092e0ee25a4c89b13652d1e0a1877096731d7c1a549d790f616644eb49c793c2164444d891d138d1b961998a050a3e1b94476490b86c6242a25dc2b30f562cbc22b8797112212ea1a8c8690f4a0d42595c9e3026e065c06381ec9653279429089590d351dce3b9845c964b054c31b4b23917e1d820d4c11b019a0cda014c02900b606a257ec4ef117904ae095877093fb10b415e4969827a2bf2448c79d1a3d21a671f89c31c811eae6a487fd1a951c4663387108ae3166c2c889690ae1)))) (q (q (ReplayFast.packedGroup 6 0x138e4da8650897f12fc2714c8b8cae322a64cc64d11e51c9636387490e49271e12689c685f3342c5f28add1a6634d417c87948443088419c48b79116140a153c8b7054d090612089e4992f03843744c959a8227e2649c30b06ba2d92648c09d0edd15fe185857e860302dc180834c991f221c37e4bcf8d6e2f3a2a8c9e10a421d642a84c8d9ba637846fc85e50932136425a8bd309d615d46f94c8b93821e445534bfb988a31343808bfa991335dc6c34c87983a071460f45a99be616a236ec389092e1b72614cc450db6189c44344fb960a0cb40ed84fa97c727842cd8ae8979f18741bd4b678d8e2f12341caa917c61ecc341485190ba214217acae505f60bd2055c021013602aa27dc24709f52c1e0c5818514b51be637c86f68a9f16542a74a9387122eb22fbc5f71839202e28085d48b170ce427e858a8fa3165c0ae8a928aab21ec2aa44e189c22782318c8c30d9e18c226ac7d109a90f661ec84d48fa71f443e9456387b21f4a26cc56309b112fe2b184be8c8319044054b038c82359a4fcc6411ac902e605c89f888ef324423b46e598521b92514c94f179d20062cd8b668cdb08f433645939002164a153c7f7054d123e24789e68ae316642b841b18362278a50fc15d145116b62d689e6941312ac58148b3960e27923bec1810ef909b6010801d04d91cae1cc8a1e816b22cc05a443188622822305c60b13c106a60b1815f0c55028605081a887df1cac1f743f587e60fd427b496593ca147c3a48964948b278407f8a44990b02741964c81810a02ca3edc88913e515f62be8dee8d871b0c3ed47978f2a1e5c6b14c7f8c922a6c141825498fb279c0e88c5718811dee24b848084e709cc3bd4c799ada204263acc57160b0a645824c73810e19aa638c655165d31ae0ec81db13d90c0e01d830298d302fc040c09701011d9e44187668e6f38b439b4c6382d2059c1964b3f841e084c0a98b028dcf0a341b186e714b22cfa582c1691609317e1fa83f3066d317639c872d0b1d2f6e5ed8dec977b2a446c38bbc96bb27840858b5c98b71ebc49146b58d6a266262bc31518ad2e4e4de8b928aab0d942aa8b2a98af140454a8a1e98331d24363871a96c72d8c1614b2d98ee1dca30bc30b183118566f68def122637bc2f58615121a185a387c70f16591b0e04e86c298ab08bc0b24c4b91c2237c4a247379aee1cda17ac2f50c891cde6c38abf09d21cdc624c3791b0635b46b844d789fa22a426b8338988f154c4cc4939881224e411785d091e327944f0874f11e114564f081890a29310e18584469883125c54a848096d31e445b44c3f9ac635b46b84c3d8ce2126c03d4b6b8ace162a0c9c56b03251a064f0867f16d61a024c1c497130530ee54a848898732a545a54c3790ba20e23c0c6290e011cae39586270f0130d644e85d498670c2c5214c318a3618da1cfc5e509d60e7a615c669185530be2f285a893971edc4e54c2d935a27ea26bc7890ef2135a615c79116910f361e686e4959f2b3c3724c278dfa2f9256ecd3f15b930962c88ae898471ecc3d68b20984322043ae470f8e1e31da60dc9e5181606dc25d4c1986ba0d4a3a0cb9b02222e622d4c49909d6158c3a084d90b5212d2419c4a5092a20ca268c16709a1305e01e842d06c627b4164457b8e62281438e41159732044e08981148a5b14b42bd470f8e1e3162601cc0307dd240e6f68def0bd61afe1fd83f90d7d1e1e481878711f5287e0b38a1e982b091c0774c11806a0b0a607cd1f1a4d30361fc83c0980f0de426e8bb99bca109c4168dd11b9a18f45dc4be392562f8c5544c058f5e2aa23f2c4dd1bc9114602b845085f31f9417c83ef0d62300e36b8780933b267456e40b58d9202d21dec3bd14c20eda600ca950d752bde4ba89f4891734cc69a8af709152676685899c9423145c5084bff93ea2e72115c22b0b91228648b88a097c32fdc4f189e5181606dc5f04a1395ba1e745094bfd9a4e2f9253fcbfd016e29fa5fec59b0e352fee3138c7697f30dcc19b4bf3991e11da5f8c6c70e621c82504c4c506c228225a1c13d16852fbe3a48a8714e92fb601e8b9697d71a0c4954be9984e1b92554c9271552248a5f3c2e304d117de2fb8c1e97cb34f456e443f887e22a25f1c29b085e2e5a17ac2f515c92f86374862897bf07540eb832c97bb35846b84bdb975237ba5ecc6d914e91e9e6a088110c822a446b288271aea1e9a0f5c1e9144a07aa5ebc629189d233e467892697ab238446f883296471d3c55e46d78c521c4a36ac74914ea1b5436b862b0b0d159659189e689c315942704bd38e8216a25e8c9fb12552f3e4f286690ca618da592cb2504192f36389888697970de46898d831a4e2f266b88bc79a7a2b746b046b1983a307c0e0836f0d611e9e53187a6978b1d2453a4bbb94be38b45dd4bc39ae2282a22ecc8b08b90206040876e978319140f84bbf80760ba41614bbd957e209c52f8bbb9bca2ee66fb85e506a12ede217892a822b04544f845d3918a22fc2e94bb580ee2ea254ec28d1539282611d8492858b0b1c50482c497672a544c04bb1892e04f42168a9507712ebe46288ad175b10b45a5495b904e297c4ad87a697570e6454a89ed16092ea61fc83fb066d02d632a8ab08067013405a8032974f2b5c1998ba58a3a0362180c3010a0118c6318864904a9287e0ec84d086db) (q (ReplayFast.packedGroup 6 0x33da159c2b313c50fa64c28a4907d11dee3bd89e6991b20dc13882be8b17066c0c2818b0b150f8624b83e113cd3206199851b11d92ac605c8a0f17ed24fe217893e8d931b3c55845f98e6217e208ac6c90229310665289e692db057c4b64c2f851a328a249c60f09252e7e3fa8c9c967f13c459f409983a202625c9c01519e51b060af8cc889b7136c3604b699882279a59ac18119611f460b087d0960f05745b445358a6a2792561c73115850eb61d689e0876b0a3c1da457f8afe279a4aec95d17252a966468c2e9317066c58347638ff22e7a224c94f089116be4f385af08fd17f64f38763154a17f2145c98b13cd09de14582768be309342f842a587262cd2029c2a500a5073e0e78c808dbb1b744f3454f8ff6153a2acc7fb0ab1217e42f8d7c9a230d7443c44298852279a687c4cf052e324a686c01d00320702684c023003e0702683c03d10810326126874b041101a61df80c90329018e031806903d5341645483391a071e245254507827a141a4d0c03b1341141e216850690cb21944f149a185d222f24cdc99b134227ca67dc37319f5275e4eb89e290a726d44294c2d985a23ea680c6d31625099e25182670cc9228e6f98e2b114500263a8800899ff021c0e781e695b3054c56c4cfd842e06bc3b54147842e051a4b4c13d094628ec4b441e58432079242fc85f1afd2b9e0cd818912a22b9a67dc9e10cfe0ce42b384b099d305ac4f145f98bf233a2064c04b019133e602082c080e327841ba805500e1151e1c389410a8d0e0e263838299ef022c0f441e5811607925b4c94f16d133d62118a4699e71d7c0404cf183a22b940f64cef8e622c846574cbd86ea32f2547c71f151e1c6a670cce1124d28c651881a699db27042b4884a99d7166c2cc8352958b00f44f14a79958a0cb2243ce2b09ba29ac53c842684ef09dc2434c67811607aa2fdc8c312a217ea5e9c8ad18cd1396272872f09bd2d8e4af8aa690770cdc13585368d831b0422e44eb97a630bc3d4883b09d5295613280da8d3329542f445a39b0a0de217fc03f004e03c217bc0a516c50bd610b821905ea0bdc17f83368703108c00c801b070114fe2d285a30a4e0ccc29f869899d3229419b474d883a190a294c74d0a51339e3a28751096d339611a81ec92db194c4b64ce38472191403781370c75199609e8664985f37746e98de1080a37e461744198832279a670caab1249319e4a8892a980f27e46ba8d8710222afc2748d611ae2360c6034157989a0ac463381569917054c32b8208974f257c645470f8b360d2a192c26f06491b6e3348ba68d8313243778c1317d2313c360870f0db50d462f28350946704f40b6816f14660c242518ce302de05b4184832304ce33844724ce3877219943a9875f18e533863af866a99bf279c24b8389090115f62be8dec90ab226c2b38854982b278404e8c1499bb02145104cdb86ee0dc456a4cd9870e198c4aa41c18382278a2f8c09f0be203ba561c23d158510d64f386d90869335e4f1823d027a063a66ac1d30da607aa669c89d0fa9127e24f89e28063278c11c8030969b1e445a649738f22226c3ea460d92e625dc3064bfb854615c25e6cc4518b2189c5e646db89921bbc6098be90dd218a45fd8c450db6189c3b94cd1913a0dd448e4ccf91ca108c2094419895614ea1f4c13b07d20eea1b3caad00dd08fe20c84c7047e0d9a510c13d144133364428b6492a7133c4a94ccb826a18ea575caeb07713326293861a998f140459c4cc5813a0822282c5e71021130e447850510e90db6261836c99870744253821b041d328e1b185011945326e488834c916322c464d49e9938227a2309c4fd0c260ce22ffc9e70da6265c2ff443f87ae196421f406f8c8a01bc19b449393c22d742494cc1867e154a0fec1f503fa07b259ac1cd166907fe0ff81f90c7532fe502871c89f3091c27c4cbd8ebe0d4a563c9e70da62b1a5decd130d8a34b44fc87e11aea190440c8bbc94d7279c3fc8a6a907715d46f9421f843e276229ac2470a691bce41c86f310752e862798ba0829b07540a64cbb93ba2fa203ec1d700f9254e1518952997326944e7406f811201ba21fc8ff120210fa65bc4ab02a2082265acb210e3932ce09d833694db313420fca6d08b90ed621183b486db107c1b643ad8e960eb2658c527144d2ab610b8aac96730dd459c4aad827618ea0d4c1a9141117fe2ff8aad0bf92ac64d286391562157c398815309ea0842657c71d15061c8a63bc7310b321c7237ccc7708ed04564d286390df22bfa088cb9b1732044408a4c5f918a248a08aca8518be0452656c8fb151a23da61ac75f0dfe30d2655c89d109530d661a884a995308b40b24c1180ee0cda249c111066d0bf62c88bf0856b34cc17e82b509252d266a08640919f233c4914a9786c62d924e9ca0517e10a461488c108d671e2c5a4458b8aba162a26cc4fd0d6612da24fc23913a50d9e24f8366896b136425a484f909e2a5c4264ca7894a265c2444ca5892e12224abc1d112ad045608a8b9a974b1e4444d89ee8a2b061c28a41bb83762e92273cd8309cd328e05b8356986327943a78c30848b294c6954007848a001a650c16d16a112b64da84ad0afd327e3af8356986f157461b439d82da0e723ecc5190fde1f6264ec5a50b46295c45d8c9b8eee289a485c2971215194625289930901) (ReplayFast.packedGroup 6 0x226c2dd87390e5a279c11e8215028603ac2808b1b01da2c145948ab9079a28a2076c7911136003c4d940eb93ce07442e089e703a21dec290894f1136279c0e883a3081a103c3af8b3916ca0d2c352835901d603a407683770f660a746618b3f0cc20d0c32386ab03be065a10acd6d13ce1cbc0a184d90db6231c14d8b05192614046ad85e71bfe37744f381d11c5a1ae4685842f0c52344c68f86c51a4e301c5a1878310ce2f9410a821b09520ad236dc89b13ce0744462877b0a86315c5a6833f0ad618aa26cc5210e9e2ae408d8b290eaa226c6b6814309b22adc3148c2a8d67279c25581d10fcd069651881a48c530dd43ce8dff13ce30cc6ad872f0bce204468589e706ea30cc3978d5b051a07445fb8d130d8a27e439b8d6117ca1bf45e68b4317c2086410e8b6b0bee18a43748c09160a1cac63e8015198d1a9644d89e703a225cc2f78b4d0f0519be0e88a41074a04a2336c4fd12891706462877a8b7b2c3461345bb8286363a2d8c26b066d0f3626c8ab681af279c2d8823d0b8216ec0a180d70dce279a06bc0d713ee2792098c9e7099e0744240877f163604c4280427d826e24a2046c08d17ed037e4628506811b1cc4567808d13ce0f3433684c916de03845c185c10b6216ec11e80d7816e278c1b186a512b210c401e874f0b7a181404f85670ad6073c0e8866f02860d6c4f68353152e037c07684cf0e36035c66188dd04fa336c4958b3f085e077c0c646a58e9e18142b5866f06b6140458286530ecd19be36d86690d6519b656784c916de02344f38363051a074469f45bd8a421d64632408d959e283c33783cd0cda30246098be9130e25d44f184c916de1cc42e285bd047a1a9404689688d4b13f435282711215181629086048cdb03845c184c916de0a5c4f187310e9e05ac05b823d14ea074c6958363007a108c336808911d533164e189b9198919be56784c916de17041e6874f14ea1b8436f866e9a7f2b3c2648b6f13c600f450789f703de22f460482e3182607045f4466f8db6232c2c3466d847a19b433784f695e303f45784d2b807a108c1b1829701b92c8e0ab8bf285770aec15c83b890ab217442a49f39646279212cc25908a512ce43f84b28187278c09b80c303d901ee00c802100f5275e4eb87128b1b1cb439c89f28743163c2c6414d874205323f3c49707121dfa3f0c7e10fce224469541038206278263dc4c90dd12fe65fc883892a72c6c4a94c658ade181644d860497f309c40ac4bb7898a132c4f8480b960a202a0cbc9e30862065a3d3ca350fd634ac2f387a6964b25445db4af595ea1172383c2a90e0d2c56542874117f21b2a55ecc1317d12aae1b18c9a874f0e9c6f646018ff21802134ca4704d200ec61e48f991de2c9247ac9b50ff22632479cb150c89225e47a8aab11e50ca64ac8c048213319463d40b182120ca405847dd915a254447c476792b22af2258c8ad016a1b2221fc951112d0f5e21f89e0819327841eb84b1013e0322063c29b051e2aa2061c0c3018e06521c0c67108460e045f3833682632d4409881fc8e171ce43b3422984521f72384c8af0f0d15a619c870b0ad21c2269ec9e50c9a30c269dc33105812ad62508ab49a73052c46b4d378a9e12425b5c55d16d5292e3d788c6908b21145254c2d8e5a3174616892a95ab1d3c28a49339266278244fc04102c91d564de8755129a227a04bc09713cd065e56a819685d30b8c174807a99ff33fc54a4d3192a22d82697c3970d0934a6334831c95df04ec5774d2592a2248a55ecabd13c9348e217841b125534864e189b50efd34761b5803d10c1346e16388851a35010e65880429a370b0c02080a50b95346620d814f08250986130827296d7181c42e8b6a9a2f1fe43fe877a9a0f279c45f8428968f01dc034412f825e2d1a1e1c495085609bc48383c299f31ee406c4a01826a28023d8c39b0f61088657c822099ef108c147864a82eb069c0ba81a48ccb09943324c99826a005c5ef849700ed0eb64f0889b07592b7e2af82f695b31cc4590871c93d7341c4f1429d82de0a744d849bf938626d43c149b7871225041df4995922e3262494c1d10c7521f645f895112550fd64a78669125104061fa81008fe3074c36984b2812f22d404b47b188460a3c4ea402f855600ba04bc9950bf9020e04180970edd1d6e1d285008e870cb43a98b56833306bc09c81988cbb045c4aa44939736124c5cc465b93ce12541c48418841b027c2b7820c8b4b10bc20d8ce08a6b144c06c4529929e138a221c3b513c50bc6403888f0f621694178887486fb34244fa431d917e0c6e4a78922860f0a3428742f18b4a1ec456f829702be21f43c8888f117e253c497842f05d6015c28f85130a3a27844f289e3129e22fc497831d085e0a5c447816b05e2110c0b58535048e2b642a542f192960bc4183837d100e27ac36c8529136e133c38d824d0e8626fc4f9831b09c50df629a82470a96138c3ad82810cb60bb4319865d06fa1fc2175c7d50fbe03641758cf895bf22fc4a7892288f7074c23d49bf93ca10f44df83db034911ee23d8602854f1eb415345319386184212ec16504ba2b7a08dc9e50a42257c29840e781ce046c1db4cf3847a1c7a664c29715a132c602085d087e7086c1f94879853a21e21f9c3f309812d3e25d8b4e994b279c2a48684994705ac4df4c9d8946))) (q (q (ReplayFast.packedGroup 6 0x13e4f18591009e165c091859b136a1654267845f04aa27944f0837506660d6c5828c4704d216bc19642558666154c293887d12da10bc09f8c470f2211da091c04f099e16540c18d28823b1d245ec4093851a185a027c5990b2227841ba85950b2e166c14685ab100211e4571809300aa013c663811d026a0d6c199878f13ca149c3ab877d10d104764f1859113c2024c02a8599051a2004571804f198e0d6c4f28057062a11f41ba859b0b5616542cb8527136a25444c687190c6e054c22e8d28812700cc2cc828d10020c5423e846308f2166c2c889e106ea168444285710b5609542ca85970a4e26d4079876313c604f453b853f0ec627841ba80f3027a29dc091899307d6213c42e84fd0006187c1e0826b0c8a07ac67280910126047229fc98b131a154c35a878f0efa0f021f5c9e10be20a0a1e0c7f307822c5c33188a10a510a0e4bc8a7484ab0a344da83eb0b2216542cb85271002095414189e10a7e060c694453f86660d6c2808b0513c50a0e4f2864d12a226ea12ac52705060a0412a81831a510956199855304a90fae2ca85970a4e26d4151838f100218342318ae3062a27941f5864d120a258415489e287d70fac48b89e3083a04f41df43eb871e0a8c30689e50c9a149c4b089e305531074472841283c3074455641bf8d7e0ce203ec89d15f501a61b18297069d00ce3fc85ef13c610741c784cf00fa0aa4019889d07d6078424b876300d219745a5403380661e444da8849049219a43c889b5109209242f789e30552253c019807d117e078424b81bf13c610741c784cf146e2d2c4aa877d022e2b5c4f0837512a601a20dfc7d5037e0ccc3be890a87d705b458d870680d3278c11c813d083a0e3c01880691932140438343cd82c21eb41e642a98bde00cc52b853f092e04f44e440338bde133c1ad807d05520fac2cd85bd0a0600cc2c889e08c1b24644f145bd87d60d6c2f7807d05521b7c0b1815f0f22133c4da8807111e21cc50b85bd0c1a253c12dc22904b51836154838f1232278a2dec6df0c9223241c784cf04aa278c141841d194618321f5c9b511921b7c2de85ef0306058c1c789e512be25b4329813f089e26ec1f588db08360efa0f0c8af129e078449786b502be18920f0c1e10d6918964f18ac50bde247c21784cf0b361ad45cf833f0a6a05b442045ef8b3622fc4fb89e5149634941b1829b0b4222740f087ad10fa10bc3c889b5092e278c623884b049204f423b8d288bbb234c4dd45cf8866227434c45c18732268a2dec4a511e905d609f825502a6091c0ba44778ca625442fd88fd071211da2ddca2f0c8916861a98473069d14d614b850280fb168418a85350b3601f404f852b0b3622742ea45a18b42278400a800d17be021418a80b28b5f278402a8c148a9300540068bdf19b914d6239859113c2166c042866a89d72a143a087270d951366066863a894337346e883b10bca126427584b488ef0fac1df4419883201a222ec8e50e85111e02380f88833045c1dc440d899e17fa0a0c7f70c4904b60968141074a1dc21e6c1830a922cd21c1c9e10a361d3c499422984521f521bfca1317c90d7e40789e68643279c24b838903a21062184c7af101221ec43a42e9802600341848446856f2f9456e88910f290ad615b82b910c909e6138827884d3005413441d783ae2f7c134c2651761086e47f837e842b128411d835f0705077e14b84cf0825065e284853482fb0e945a841318dbe1c12076c1d30b361c12075c847108903a64e189b50b5d037e5cd8b99150a186458640d793ce1fe4563408d862e1fe4240407b80f6356c06b8b6f09921bbc05c800b011a314c3e282b118b21cc45a2847709aa03ac4f385bb19061174529872f03a2253c0768dff1ada38b411e8497168604f436e8077043a079c6ee8b6b0ac21e443aa8ae11a162ef46e688ad0d7230b447088df1102215c418407b8e6203ac4f3830b03a208f424d894f01da0d7403d80df053603a40cb81d1129e037c26284cb0536126c462846501521ae4217826905ea07b40f58a1502fa021c0a982bf13e6098c0984197883214ec4e18791115a23ec46a86b881d3126c283813d1a2233fa03dc0eb00f60a6c4f3830b11360d241468c730f2227bc4f2872b13d901ee2168a8101d61cc406b835d13ce074411e849b0ce201ec4a7889b04d21a8c17480e9129e1e4439881d1047a126c338807b113609a435182e90fae17bc5a640e98f221f5c29085dd099613144f282f5048e23ac0f5820f0082158407180e90aaa173a098cb050659037e55480df124503b626789e681d71cc44f3823d01d62794076838f092e2c1409840ed81ae2dbc26486ef0172002c0468c530f8a0ac462c8731168a11dc26a8627188a03ac5f087130ee6294c3f089e50d6616ec11e80ed0e56279a076cdff1bba35b44f381d11c5a1cbc0a18c83179a3454362864101da356c6038497168604f403b821d16d6342c2de40ed9136279c0e8830b123615fc5a685ef12d20e5c190875f16ca1b0c28740eb93ce03ac07680d716de132437780b90016023462987c5056231643988b4508ee13543598c8308ba294c3f085bb0e721cb411e872b09b103b63a781d1074a19bc65081530ecd03ae06b8b6f09921bbc05c800b011a314c3e282b118b21cc45a2847709aa1acc641845d14a61f84290874f0eaa) (ReplayFast.packedGroup 6 0x18a43888bf30cba1a946e686250f8a135433787e70e82006c00c8b1113c6019c6b6872f0ff235d405b88131b0e2dbc269814304be363c5f28abf1ac235c46c18379090e37fc47288bf136a095433244b38ff21a121e3c59b1a010d0619188ce83871b842a983c7000205b43af40f392b2125c5a181f70a4605b445f8922802f00fc06983ff004e278c00c801d10c6017c0e181c713ce2fdc5078b8501c218a46868c09192e2f5c38886250f8a320c5f984d50b3627944ac833113c21d0400d8019162202dc05f8b6f09b619bc6858d130cba1f9c34b86fd17ca1a640e889e7009600946b68d75103223cc4f3804b004a005c0798dff155210ac6ad81430e5e35846c7873709660d0469d48f38a0227b423f82c1095223ca184c88f061123ce2538a508d2f320c60489e518520fbc60c8c5887ff00644f1801d10c627940bc842f108225644934331918a082c02583ff085e2492105c8c5081e248a069c03f00be009c4f0829b01a6017c19a88bc81a7082c475804b058602a4069875e8417009c01f89e305361ecc3d6805f11e60d6c334842d0b360b041988c410aa61a5c1058a7491e7278414d89e30ebe10b413282c291d723141ff842f0d71082e04f824d041503ce4f1842302da012a01fc0f30319009e013803f031a03ce21689e2807f00ac02d80f2804f009c01f80f28063278c19688e50061237630b88871a162e741be84ba864b128c19248db98b2189c60148d3899e2e52464c62714d922c641388919aea298c1a8487598c20b263138b0e82330464164420f849a1d241074873950a0702324cd130c9121a624a8488806f05ac01b461b8c360cca39fc94d137a1cfa1cfc3b1073d219663d86d7110e347c5ce80df0975214e68a86fc90a307045eb43cd93c6125c09e89c90799213620e8b4a908f014c4f148458c2e1b5c54285f684432e44598410393c2148411081029083278c20e804a90470a5c54b480993c605ac21188a4900f108c0ef47e796921e8c32047e189922fda3e8c6df0dc234a23e0c21918cd1a9e60486a68d4b325435287a39122349a3a6c9e106ea2912171c32d0ea61d32052c2e301491e76171826b05850f1e1e388c680730bd401c4797885a291a3cac2190cc623ca3c0c24d0e3d1dce20e813d0dda0edc46284a508511d9e4f1841d19ad1d6633489228dcb23141c48c70899313245f486e5147231ea241c89d090629641a7434186920d0425946358c6a20ea0d2c1a513c91d5e4f1842d03211d0e3cb8d708e7327b414c828d0e72140429f81cf13c11ce614b89ed129e0d0c14d862b12451c9e447825a8e37270c25588fa8e27129c25489d88e0f1e043138b0e8e032fa44ee80e08df713745dc46ef8dae277430b46e98ace214236dc9a510691b1631482b08d87226c42546c198f61b5a35ac075066d0eee1df8a49077514de5ed88290f4212d409385e51bee37946ee83890a6d1ace62c862718c21be220fc09f109e002425b42259a16325435289f51a4e34241128d1317ae107a070c0e117d21b9451c8c968d4f0cbc60986e517ee325a231c7c108c50f6631286290f8a0ac41ec417582ea2792352cd4313f11a666a18b028c83350c32046719a822c0a22bc45715b919be52987e08cbb294c6964659946a1f82324ca351a59191e5588c508c6f2ac4629400b9562002a05cc0b918a118a605c8c528c4b02e400542b385661c0230bc2b30e2518361598c4e8993132437d45f189921bba070c0e10df512ce25989e68bdf2b5c6404171830625b2026c8c90099048e4608122825b05c4096417d82da05f22e7c7e713cd16f60e68a0087e712741f94099871202622d7c15f0fa10bfe17f89e680bb02fc02e4269802209a22d5c1cd1a7100be060802e88f7231423d45a18b3633ca29fc15f160d11de3fb88b08443196411044739a160bf2231c7c508c50f665f983d888c72c8c1ec43eb98b2189c3e3432f81c21bba17ecc830ac62ac4005832f07d61f146288c4508c61d2c17e4463970a0384567443598b2189c08440a584d602921f5cc590016189c3e3432f8016314c3e242ff917e10d2169c74b05f90ad63c8885284ab129424b828a84170bfc585818c823708f465740cf93ca1d3c08d405d861a31ca027c9e106ea16ba026c653143500ce4a4890d09c500a62cd89b5006616642ca8597150216444f0804f0052013402e80cf13c505ee58e8d1882471eb451340cf8a4e1fcc3fc84970f2204f4067838f01b60a5c52a89550efa0ccc2a9812306b627944058b051946227428081d7065a14a44b78b931141033e3fc8a37086204f43f98497129e1e4418e8d2905360d6c36f847716ea23d44f2880b160a22741bb850103ae214c1a68acd104605ec63f89b719ca033c15a8a9282f71e444b78a6905a61f5c086c20b0f4501762cd89b50b3216442ca8597150200a44a7852706161a9c1508922809b165c35a4029899e34a436f8723049a149c4a784cf1a521b7c35c842f063a1eb414d84c50996117c233847108e611d43c889e10ff228dc35a88f502462794014835b008e013412a8869077e09941968b93078100a62e783eb021a00fc087805d18fe00a44db89e302f6219a02ec00300ba00fc27e88bd109a0cbc2f843eb84aa0efc53b83c18cc62ea42944255827e04ec3608a8b10760cdc294826b1819048e4b6813f08ed)) (q (ReplayFast.packedGroup 6 0x2a4400f8739004e1cac5fa8c9702022c4401582c90b8231841358850803f0cbc609870107b21b145f98d0b0cb2179c6b6881115222c9c4f0824d0e622dbc51e8165003e220c0898c951622026c5ae810b143a17a2059cd1f049a253c5548ce1085e248c0a18d8f0e5e157c4f08dcd0f2237746ff8e2d13ce1cc44f1872b18ae111c059825301962fb405b810504ca095a065c32f18261c041ec86c517e6342c32c85e7164e2dbc51e8883003e2c4464a88131522044a059c55f13c21cc40bc85d104ca02dc196809d0166032c2f44257990a17a2089cd6d116237bc30a85eb11ce0cac12b884a803f0cbc609870107b21b145f98d0b0cb2179c00f8c791521007e685832f18261c043628bf3164e007c080811306f1094e4f0809b16ba042c19e85e8822700b406f8c94820331641b9822506f1028e4f089e70e621254129835d08562d4c07b84c50996270c25380a30e62009c51e8165103a20545118b5c814728ac19d8349086630544f680a3024a04040898164804f278405b802686f3006c5ed88271ada2242139c72b085a0a3439889e1160a315c200839704ca1aec1398379177e2b7c1668337028a0692200c9e10ebe013c19643cb90722514440899e86f327841ba807116ba02dc5ad42e397ca1a6215ccb1117c905d64f3849518750166398805913ce265c2fe8a030e3900fe664803f15a103ce14b803e81270dd4049405980b20ae44a780f3016a2aa43d6857a81e701644f182b90d2a0934398805705c6278c0a9854f129e27043a589e10d2a015c53e85970c56248c225866907b60f54516817501e50b8e0d2854f0f22253c4e08a7d0b2e18ac49187ad0cd2186c24886e5027e0f2c079c3e1077502ae09f8b0880cf15ec45c806680b3016415c824d054e26942af894f115a1cc4554857b0f9618e427a81d1167e12c404f8b4c8153235449640598d2a0724605832f18261c0415c89e318ee363c6e68d6d00b21cbc00586370f8a342c36287d319062fcc32c8d5b0bce204454887631c5a06dc4a78c591bfe2fdc64b8bd718c202ac68980d31aea361c55f8a5f084e37441bc8d831ae2358407985970b2a18ac49187bd0f9e02a2079c7310e3902a669a80f280b302a44f1872b00ae01641a4833b0e7227b460a8a830bb617cc2f682e280b31a540e48c0b065e304c38082b90152278c63b8d8f1b9a35b4397800b0c6e1f1468586c50fa6320c5f9865917ee325c62c81b717ae31840558d130cba1f9c4088a910ec638b41ae849504de2964216894f1bfe1cc468e82c500b22dbc38e85970b2a33ac31582d51246347c3de8d271a6a2f943388d751b0e2afc52f84270a6e3744542837907de1d0c6c142e385c61d7440e852e815310042a780a9057202d44a786691551111e54b844688031d8c36e824d057202a44568791129e26942af87310d7223544718a9b0e3613d40a981d104210ffe1ae8d1d113e21820b4c35d051a327a054c3ff028602a43a589e113c6059c0b488c5072e0e24597875f0dfe2a344058791195505a61ff89e3015205a40b385010802107a26dcc950ce2356c5f28c931a4e0a3468f40a987fe136c46280a9072e29843c889e302d2318c62b887f137e13dc3b18c5710fe09343af809d167e078c40f44f793c217b436144db87fe1d8c4f1816918ae107a259cd1301a5111e66685c887ff0ffc3a589e113c62c1422383150a022a540eb814b16a1111e3c883ff1382050c3a589e1088e23141cb8399071230d4597444787fe1d8c4f1874b13c22c1420fc1d70ef5100639886cd119a232c65f43ff93c61cc402b83ff0802315c14c89b10b361c72200c79108020e5c462872b049a2c145d5875f10fe02743b781e3167d10064f08a830bda1b0c5bc89be87ff1d8c1ff89e30ec62c1462b849709110ffe4f085f30bda2d342a143c7892e12221b0c94f0eb10d465ac8b4c86831ce428142b9899e0ae42078b1d0ec6125c24442b993c60e3c3988057052e3464138833505720d0438e42b98ec60e3c24b8488853b278c0a18297071e346413883350ec609942cd85910e1e281414e834d13c20d6c1b082b9065a076c1fe8cdb0ead0d062cd8a05053a1db219ac7f702450cc65eb887485c720543ae41c9970a17d45c141c3854e2e820bccbed16b503f6318833881e7347c5fe40d38cba1a92055cc830591019e0e886c880bf09bc43c82e280b70e64321404b9c5a00a4715403f8536253c491402b93c202dc689865d0d4a35d46c38abf14be1bec6f28379105a360c1a88d711bee35844818be50e9a303a013c9e1013603f42f44025803202aa00ec01d0036278427b80b7088d005e4f1803b002e034c00c89e3003a00fc43189e512b20094013801713c600fc0bc805f06920cd41604025809610042178926802f009c00b83c700ce005c01f80d307fe012c013859b13c6009400c801d10c627944ac833100b6072401589e1017e074468080f313ca256437086df12f625fc4be892f1246239400083330a3e1a6c134824d0e8a24d4498841f01e103ce53a824d01e603c2033c017007e034c1ff84b313c6012c00c801d007e218c4f2895901a6016c0e4802b004e2e144f081c30a3e1a6c12680f114d631144f189e512b2019c6ad8a3309460d044b440679a1a2fdc0708c09192e2f5c4f2859b15b631646308c830c4e2c3c46d8d15141e) (ReplayFast.packedGroup 6 0x6ce19e8a911ae20d0455f86e310560acc25a829f10be13da0d5c2470366011c4a7820b0355114615f84508843108425a435186a20ec42f2829f0a2612d22adc37909be156a299c2b30a65167e14f84be8a5b209c64a852c8ae3209c55f8bba860320444b58a91060114ce29984be8ab71374250453789e61e12299c5e5053d14b6159896b096a258c14f45138932140e41583790aea377227bca0b0bca37441d844dd9ba20d42253cd0b0cb1114625a8df708431794093441f8f3e37d21ebc4dd10510e3626e8de686f3297c414435194be379a1a0cd771b110cf66ba8816861335d46c442db8c4a1f1a165c6250f89002e00587c4857f38ac3d042b99c561e92093ce2b024d0ace71687a0854b38b43d2429f9c5a049a10ac3d713c1040e08189e48413107c4f341f18c56186a0ccc2ef0ee505c62cc830882c7058c0b8417d91a6279a096c1d50259046e02982b2820b108410a40fd83aa05f204bc38d0b7901fe3d985ae80a71324306401d803a1d8c4f3401d81fa007408d8a5906c60a344f18053007a06641bc8097117a21fc03f84ef0272125c11c8085042e07c207ec9e3020a03f20ddc89b1699041608280530e560d8c1a082a5053e02ec1cb86bb059606ea07ec9e30e5600742ac889b0f220d8c19e803d06f2066445e8aab116e1ff407e41bb8e560cf460b82651555046e1b189e3067a10b401e82bf04e214fc19a8cee81fb1ba44a7805705b61f5c5c386690fde03f2066c59f0f6606ea033c74b0b22129a00ec06713c202dc1b1824713c61cac01e842d160a31d408d873901ba025c28181db013a01fc00e8337028a04e43c880cd0d8e2704425870314e903362998209019a116423283ba853b1fcc2d287b30c55080e44c87510e7d07ee0e884971781046e05b8b050681045610181fb01ed025e39583790659019e08d82a7053a1ecc5908363012e253c22889e1016e0a6c2818115048e1cc438e8a050c722bfc0a987310abe269403384f5147e0d4214ec11b129e2aa20e1c9511255066639583791221045636381148253179c409411b8236133c04b411b82360e3c04b411b825227841b182970886226c4f1816b007a108c27b82c1009614fc4a782a70f22070c3eb8b210c6218cc08d81988253025c4f180b706c60a5c27b82b900961e444a785030faa0e3c09487af0539140e447848289ef09cc04b42b9908e110c1d28c2e83b30ae46b0412983b204a2253c5170c123192229c42d027a2c22068c0d113cd11461538cef0f662aa2223cb850662219208ac7310abe0a9c38e8a75022a281221ec9e7061621a21f5c00b07d510363fc840c864f27d45e4417997fe1e62013c5f118260c9c0168179004d10ce06f83ee843f087c27744278ce21e8c34c44259736187c5cc43d7911a0f5a1e3c95915510ebe24b836b10750e9e68f88dc86f300f42168265172d03ee30780fa86e73454693837e86d7125c4c2433d8e561ce2198cc6f043a31b2011c02300422c42197c185030e122a0d6c19b035a122a00dc01900362c42195cd0b0965025e4f386d3012d0c9e65d84c886032afc716895a854b0d8c28081c8853b0d8c39c830085031ef43e18aa88437250c498821a84eb00f41b5826f1a3a29344fe4273887a0e6c129425989be095e60d879884a705ac40341e387122c7421e841b03bd072639c8c9a82f70a342b84113960a1402080c501013103e64f389b50ec9034662b878281970adc6b0404b80961d8c4f3404b8e62012c368801f0b2a1c82025c731003e012c05984cf129e19a438f85970c56248a051cb050195016662c833080970164025894f0abe1cc421c89c10f22278406888c10f5a1fdc0dc83af13d20ce407c859b0146096c44e85d518ea278a07cc01f17e1034602587911382253c00f849102be274a051c28d0dce0dd4595810c8097044c2cb862b0096028c0c1833504e20d8414b838f02f5028e0898597003e2c8453a404b82261e444a785970c5616444f080290b36157c02c87310baa22741ba80f90096060c1e3838f06c1012e089805713c6012c6ff816b0539012e0898591170a2fdc07089e1140a165c590859b00b217541ba8d1f06ee0dc444e8c83014600a40258d5b1b1e1cc40e8835b0f2218ac02b8783137e28242fd815304ea114429680d081f308a414d86af159a0432068c72f170a0cbc4f082471ada342c6ee8783094e2d3404f845304b2084c07c836f0ab6034410b8b11134a329c0f184251b9a19ac08089ed1bda0fc41d38b8c83731e444a788fb0502112a0bcc60d13ba2f5a094c1330251044e00f8a8e820b014c62b41018d8a0f645f987a681471cc405186d10b2a007c39040cb8e56305419640a3803e032c051859113c2165c3158059003e1cc468780b306c1032e4f386d314e902ce367872281471cc400f871e80b3007c2cc8a8e803f016400f82970da6279c26781d3071e0a943bd8b1d0a02346419f8271066a2c82015c32716f9009e63082c8803f016436986dd00b21b443678669129e248c315851d0a2606e419f8aa91b9a2314670842f0f2237746ff86c703921a54605832f18261c0464183d90d8a2fcc3698e2d13ce316438c81d3049a015c68586590e5e050c6c7801f00ae093402c86d30d9e1b44334894f124618ac28e86950e32279c13989e2803f347c59380a31ab6179c0598d6d1022))))) (q (q (q (ReplayFast.packedGroup 6 0x36411e89e3027a1a1404581d105de2ed4271405f8286363c6e6872f1ada347c6228b6f0fc231342f880b902ae1acc3138c5918c2009421289e50e9e2e144eb8b2d048a0b2c26a84a70bb6204454887f914ca261c1978185030e30246ff8d0b1a26349c5f285f312d62afc02f823d13c62fdc641813d074e13946b18d7114163744243838d03a2128403b8ae107ad017e68f8c4516de1f8462685f10172055c359862718b23184012842513ca1d3c5c289d7165a09141978d0b1a26349c5f285f31bfe0b2c26a84a70bb63024016898700bd036612689e50ff2009403f871d01b2022c4f140d980520792045c42d06d61a1202fc1431b1e1cbc6b6896b157e37344088a91188a320c38e88db173a358c6b88a0b0052121a019c40918aa24ea012c9e5023a00944f089e512b21d3c2c884bd13c227943a78a74804b27944ac8033132622d439d808b13ca00cc45a873b13262564126805f03a61b8436f87190b0e19a44f18423125e24c449a80d90c02052401287f9054e339c2a9851f1596287c3518cf5060a0b0a06cc9e5116a256437086df0cd224bc49a89310b0e264c53587f90916138c6738d0f16e5022e53a81d30dc21b7c2c3866913c6022c30081490ff20a9c2a98a050a3e03645658a1f0e3e09fc2df863319ea29ca045c9e514ea1b8445a86df0b0e2564334892f116a264c4ac87f90286138c6988a6b1a1e2344336405f933200ce45f803300be279446387ad0f66154c53a403380be1f4445f89e50e9e2e1412680330aea017c6ff8dcd16de17c462280b90fc2055c1658c4d0d6613542538c5918c2189c4ac8d1f1812292c6918d8f1a162c9c4f1808b03a2114c2558a93071200940a48d5b04d60ebc58885e7192a07043a0802d095e2cb46898d2717ca358464188db173a1e6c1a08abf1ada1cbc312833d0f3209b2045c7f90d0900ce02f831d0f5a1ecc2a98a75188a2dbc3f08c4d0be202e40ab86b31a3e017c4f28d0b164e0c743d987ad0aa622fc1118d8f1bba37fc6e682cb09aa129c62c8c610c4e1d3c3a88b8513c604f404587f903a2125c01487ab15de01dc5888b4919062c3c17c8bf70be611446b18d6d00661cbc6b88ded12d61832045c9e500be0c743d987ad0aa622fc2a3405f917e31145b787e1189a3164630862719062c3c2f880b902ae1acc4f289e3011629d437086df00be356c195866918122fdc63d8d1f048a0b2c26a84a70bb637346b6872f02860cf44b58d8f1a16187c5488abf1ac235c45058dd1071a0ec424c8575073a148c39789e50f52137c5d28799170a1142291c421099e0f3466081008933050c6c7872f1ada27944f1808b14ea1b8436f805f1ab631145b787e1189a3164630862719062c3c6048bf718f6187c6b08d71141617c405c81570d660cac4b58abf1b9a37441c683b11a3e091416584d5094e176c19e8a911a161fe4334841b12b237742278ba51bc220ac3268b8509fa11443cc84df083e1ab424c84b5024e0e3c4bc830516950dae1ce8387099e07441778b4b095602641b58101022e009458d802f066d0c16138894480bf017402f408b917e050c4f289e30ff21d44126841b0a46022c2678d0f079a0e3c4bc897b1696154c138833f128a13f40dc839d0201022e4f2895913c609343a88d1f188a2dbc3f08c4d18b231843138c83161e2fdc6048c7b0e9e2e1430d83730e5e1fe40a18d8f1b9a17c405c81570d66091416584d5094e176c2f98813152235b44b58abf0a461b7c3708669125e1d1418285750116356c6b08d71141637441c683b108421ea426f87991a161142182c7f9089e138c2148791136a19342a28305131e26443ed45238836299434284cf03a20f341c782ef006612ac04c839d0a46009458d802f075d01361f18941046a33c2019c959009a138c0198b7b0f2226d465f8545122622242c6469588360e1c3ca84f08beb085c3b544059ba21012245c9b50f221ebc45f81b90be90e7e6ee8dcd1ada1cbc19e839e888f347c5ce844710aa122a1d4cded15c20ea410c8c9c8c6b24dc5c243dd87ba03f2302c5910e9e181230acb6f0c2a1b5a228cc0916de31ec3138c59188a279430d845085f3347c68587e1189a31845878d131a4e30244f28be505f2037c01646058ace181c30246258e5e282a30fcd1f1a16344c693862718b2311417c89e28c37189c62c8c4516de236c443861592ea185c422819b0d9512be5fb861688a330242288d0910c9114668f8c0913ca2e7457b8864880b0e341eb845082370b245fb811a80bf128c1ae826700bd022e257808a873f1e645488a0b09be20ac6e88405073d156e14b8c428a8f07943d98a6e84db2a442ad41e5809a3292082c72f141502c632689ba8117041420e826d073a099c09e84a300ba2394196802f19b2191404d808b03ca08d405885468c1f20ac55242b18c6e0ac2210c379114507660ec8d70857f0afc2104533957e1b8c4098a0b152237444158de11bf214ca306c4e70b531b8c6fb85e51026282c5488dd107ae37842d4431b9bfe1792111c7af0635087e111821e85f71ab417d459f8dae21cc37742fb854a167a036c2fb00d917f66ee86e28beb1fd439345f393a2109a2edc9d10fcd174628e82ea8a5b2c34570852c86a337341a845c9845213f200ec143003916f621686348b5f0934391451393c202dc3a644f79ac2) (q (ReplayFast.packedGroup 6 0x2ce20fecddd1b9a1b8c415862718b230245b78bf718f6278c62289e50c361bf41bf8d611ae2282c6e88de107620ae421084bf1bda37bc093891507f2245c35686b10d962d3c20f408b811607f411b854f04fd07f6045826d188a2dbc3f08c4d0be202e40ab86b3059613543138c5918c207f40488b2d0cde342c689865d0fce27844f28dff004a1d3c2c8851513ce07446b689e5046e25446ee86270e5e10f425688c50d3e0aec44987f513510aee4f387331b9a363c6198cd1190617ac44383010dfa2f94213426d988a2dbc3f08c4d0be202e40ab86b3059613543138c5918c207f40488b2d0cde342c689865d0fce022c11b8dff13ca356c3528dcd0e5e27846b6874f0b22145413681431b1d09b66ee83010c0a17aa0fec08b03fa08de2c489e683fb27946228b6f0fc231340128dff011617c405c81570d66342c16584d50cb2278c6048bf718f61cbc0a18733188a363c11b8d5b0bce320c6b688111bba31646308dcd059212cc68983010e6e37b46f78d6107f224545f286b111b61bf20f4c3e9077627fc1f2894114ee1a1c4ec83848117022c08e89e4811731145b787e1189a31643138c610116320c587409196de0242092cc0913ca2dbc4f18bf718f604920e3cdcd067a1e6454885a30c1e1cbc26f41419026282c54884048117022c4f288bf1495022e04589e5004a05044f1813d071210b425581d1092e00a40c481c70dc21b7c69441c793c604f42168a750e0a1eac4ed89e10f2a0dd400b41418ff222fc3428d250dc21b7c334408b93ca07a40148951136a22fc3fc814113ca00946228b6f0fc231342f880b902ae1acc4f182cb09aa19bc6858d130cba022c0f4873310fa10bc14684db038e11e45d6826b03fa1b8436f8d2883fb37346ee8d8f0e5e35b44b58abf0dc62794012828d1926356c01481d1092e320c6858c0916de2fdc63d89e3027a189c62c8dff188a1c143d58b85168601dc30d864503821bf43a08457097630fc1cf41c786ea278c13480290862074424b813d0baa0d5459c80c1017e0d641ad83990b822ecc15d826b0952071c3d586e11a5105064f087050e9e2d0434f85150d0213f428d81410aa5071e0e8849713c604f45a18cf1031a071c32241e9936a22fc34786e10dbe34a20efc4a3112906261ea83db077d022e3998b4880a32dc419c4033813e2cfa012c9e3006600944f2808b031207a42118ba713ce0e6c2678cdf0b9e2c6c02883dd03bd07a601281d113cd01462a8854f0e920a9c14b8b1b062614043af833f00a226c20c4c08b0066279415383c70f662fba092cbf70c29022e04580250db902562c8874f00f61c7a045cb6f0be2311405c87e102ae0b2c62686b309aa129c62c8c61004a279c0e886270e5e00cc68f89e512be1e4404584cf078e0ca46ff829b1b1e278c5fb88ad024a342c0e18b2719062c3c04a85db0be6204c0c4849b00ba279c68888d5152a064a0c4c63d1bba1cbc6ad8d6119122afc2748827056612d414f85e51bee1f946b6818883271c6c07b408b8286022a04acc4516de1f846268c5918c2189c5878c0913ca31ec30f408b824a363c04a802513ce343c6ad8c831bba00cc31e872f1ada31145b787e1189a17c405c81570d6631646308627161e0cac4b582cb09aa129c2f38811157e13a44138c0917ee31ec4f180950f2227944af802513ce074410188ad16c2342c30f81890fca37dc17d8df31bc2374c26f8611071e1e644e1871b1a2e1144480808b17090256092803313ca257c6028025012a08dc6ad409598122dbc5fb8c7b006627944af8c05004a31143f08c4d0be202e40ab86b31a3e342c59388ad16c2363c6ff82cb09aa129c39785e719060252092c9e10b2204920bec023035a1ac2092c9e513c21d3c4f089e512be12f40c94095988a313462c8c610c4e347c587861f044a35844098736812327845c189df13ad00ce13689e3004a279c24b814316321e444f2838f03a203dc4e185fb099e122418a83130952345c1fe817d052e2564177813d0552213458d8995024a11241388117089a048c04a8a0511e200bc0a981f503fa112c5c481e9047a24840488033138900be218813d052e133c0e8849701fa11743af802f16ea191467289f084db0094136854f0dba09fe4f2856d12ca18aa136c1431b1e37fc6b6872f13c6373468f8c4516de1f8462685f10172055c3598c5918c2189c0128c83161e091416584d5094e176c4088a9118122794120861f18f62fda120c42d027a1b746ee89e703a2125c6e685f312d62afc1a886e31ba220ac50582b31ae212d46b0829f1ab61794283826f1bee23141d483b71bde00fc35f419393ca148429f889b019e1aac2798192846f279c649830b00ba0a640ba41e592ca1b520c7c5570455046e5c2870702362e6c5cc8a850c3217da061c41b031e00d40208841052e199433e80c300ee07b40f383370ac20014135867f076e19cc50c41899ac235c43978a0a8293166443d84c281b322744b7408b8f22257c2908591113621543eb82af0d6e0c6433f83390b1a315202fc3731ac10096012811d13c9009645f802500fe017c04582a70aa5022e4cc805f804a27940c481870e8e009403f89e50a3225643fc805f0dc21b7c2a9866916761e2c12087d9046e1df439d8d230e2e1c6468d405f94ea1fe453289e5004a000c4ac824d00be) (ReplayFast.packedGroup 6 0x37743978d6112d635c4050415b9ada373442f815a832f0a345828cc680e737346ee8072832b31145f2837f0046070446d40739ac201ca0c4c03b0cee219a070cc45170a03820b7c9e7017e03045ef8b6882b725ac5ed857081c303846268c6106622c3a0a4cdcd17b6217c180411f83a60744342411d8d1229dc078402f8b6200b609d87350775001601686dd005a279c24b89e512be00bc0e8811b023a2be4290874f0b22278c459871f027a10b411e807b00ee2bbc33d8337000a1d1a08ec9e5005a279c017811b13c2278c08e8d5b170a00943998d0b16de17c4622804901721f840ab87d319062fcc32c8627189a31646308b0f1a2619745a48dff1bba30246e68bf718f6186c37e8be50d32050c6b08d8f1ada06ca08ec13d12be125c13788cf053610b4137805d1a2230e208dc1e513c900be017802d099e279a080c4ef052101e61fd85f4805b00b44f2874f019e01e44f28025005e00b43a789e30b2210b409e80cf12be148426684c714ea22cc20886e115f21c7c3b38669047a065402084070bde030c0e581c510061e343be849d153901e653a88bf00cb1b842c3404d8ff210a2016c02d13c20094017806506ea278c3fc804d0d0a0c7436f86e10cd10136216813d051a11c423a845f099613141df83e307ca01340f6815b134207a2032c02d136a22fc03289b5005a22fc3fc82550e5e27944a88627004a00bc6918ddd1bfe2e144f087331a162dbc2f88c45009202e43f081570fa631346048dcd08e205bc641811d17e6316432c8c6113ae2c3c4438d130dfa19743f38be50ce2204c4f18bf7027a2d2c28383bf04e209ac6ad81011ac212ec644879b09a6139c371882b00f222fc4a8811e80f3363c5058aa509be35b43cc40658d1e1b7c3708d28809302e4165402d805a278c4f2802f004a0a3c08d89e106ea133c024402d9bba2dbc2f88c4501721f840ab82cb1a161f4c6418bf30cb200bc20d8025099e2e144f087331b9a313460489e5136a1fe439784cd098e046c1ba8c590c4e31845878d130cba1f9c0328d5b192a204c20588bf12a2341c3428255032e1b8436f802d13ae221c37e8be51ac232242698079099e1fe434286df0dc2052203ccd8f0cd21e444f18bf700f225c43be8a050312154a03ccded1bde0fdc1f8813d03a6106c14781ed1342105c5ed8cd519ca01d403c41ed86b229445728ce480cb00944f0805d00ca278a0f3cddd1b9a0cac27b419784aa05ba080c98712ea1ac427e8100832b08f40ca411b8db21d2453a40a1957e282c3718dd110560ec415f408b9a2625ac6938abf17ca2f740a040739ae21cbc644853280c7159c2c2402f811600bc5ca8025011600bc4f182a3083a04f42518cf71a2209bc283835d0ea60edc1868087064a02845618cd500c61dd4174406584ce2394283800f0ea500be03289e701160e3c4f1884d04d6279420d802f0e9e164424b81d109122c6c039823d0e3d01ce4f1813d168d00be0458065004a278c017841d13ce0e3c15189d503a22c6c66f402f93c601944f38269011600941c7884d005e0bbc08b84970c2212240e889e1071e125c1ba8b1b062a0d1c007850108ba04bc0fa8205040207ac03983c90d6900be641802f0a9e09fa017c9e300ca279c1348431004a1ccc4f2808b071e0a8c4a889e11b1e356c5b785f1188a02e43f0815717e6118c6268c0917ee31ec08d866f0bce377442682ef022e2e1424b8dcd18b2186c31381d10c2212241fe8d151ada270c25483151636034c3978811082a25ac5488111005e2afc0a986e3171220ac358825f17ca35846b88a0b1ba237841d882fb083e137c3cc8d0b0975043e4db83bf021e198a0b7cb9b17322a143a0861902de1bb41dd826b196505be5428b7b1142340c36540ed8dbe1a12032c08b00ca278407689e50e9e164438f823d14ea074c3fc838713c6107409e89e5117e25444da8255130a01dc41d867b0a4222ca03cc079100903b604580ed118a279403289e10e9e16444f1813d12a2103c3fc89b504aa1a7c061823d0e3d03b63fc89e5004a022c15189e312a201944f0874f0b22107409e88bf136a145412a869f0772255427e827102020ce46688c3716d62cac10e85a101da07b2080c789055e2dda032c9e5023a022c032802513c60e1c1ce843b083a0a8c1ba841302de040402441899ada356c6228d0b0e66344c259896b157e1b8c6fb84211bc237445058d711ac22f940cb86fd11b6186c4ba863480931fe41c3843b083a04f445f89b50d0a341c12a81d312e225544c28189022e0f441e98a150c8a086402484ef05c1047e13887f910f630dc08b81d10052125c5bd81fd0eea29d4396875103cd01964f2811d13ca278c0458065004a0744177838f109a045c1388029054622fc4a88b7b136a047c3fc89e306de30dc44289a10781047e136824d05061c7c53a811f047a0ce45c58b4284db27944a8816c83fb26d43fc8979023e1ed452d8b8b19a9079e4da87f911ea1eac4c88b430c5e16ea0b6c8bf0a96138c0a983fb11420064110406593ca04740a18dcd1b1e356c6228b6f0fc231342f880b902ae1acc16584d513ca278c62c8c6119060b2433785e70e5e35b44088a91004a022c15188bf136a1a3c0e987f904aa254409e8d0b0cca344c259896b157e07f45c285910e9e1c7c34f823d03ce030c0b688e500ca))) (q (ReplayFast.packedGroup 6 0x15bc44d86e5037214da016c9e713c609a409e8497160a01942678a59031200b41c483e9029a03244ff406593ce025c03240c998d20cb2036c04d13ce278c00289e1014201b2017c13d092e01dc0178bac80db001402689e713c2278c134842d027a125c2188b050192296426580d9071205341f383bb065a1d7c04085bd10c600ec0238867046a2504087806c81b3001402689e713c2278c58281431b1e1cbc06484cf1bfe29645b785f1188a02e45fb84c902ae320c5f9846304d206dc6e6802d18b21cac20080e1065a1d7c68f84a7010201741228d5b0bb60cac4098a911bba17c462280b90992055c5f98b8513c235b40ad81e70e820dcc25c88da805b253c2a7802d118a1b943348922805b27044a7879113c604f424b8bad04e209ac19a8d370b2e062433b802d1821032602689e713c600144f08097000a01344f389e313c203246ff8b6f0be2311405c8bf70992055c6418bf308c62c1413484971bba019462c8c750e5631f4123805d01c235b40b78abb010207742538d5b0286219c19585e71b1e00ec0a44097812e337a032c9e7160a019418a8501152a052c46b40c993c2278c58289e7086209a4216813d092e20241c780db02d6094c07b848104d606c421b844102aa0c5428089f108ba04b41b8819f0342047419b40a1960a075a04bc14d022501964a789e7092e120455d8065071e316a045c89d06ea096a032c9e7092e12041cb816f0a9e27043c8894f13ce120455d85d511f61b940dc889d06ea19a4676894b04521af2026c7f9023e036400289e30b2201941a1808b009a00ec433823d03d234a2045c00510120132032c0d9000a02844f181c50c4e320c62281b3189a31646308b0f012e1cbc6b685931b1e2dbc2f880491a16158c05c815717e619640ef8d5b0bce10b42ba8dcd13da013400d8809114a37fc631826504d22efc045404d917e02842ba8dcd01b200144f185931b1e2dbc2f88c450092342c6418563017206cc0ab8bf30cb2077c6ad85e70e5e35b44088a91038a189c6268c5918c22c3c259896b157e0de468987f9036e2fdc2c889df01da091c5c18b3311b61bf41bf8d611ae2282c6e8838d00ca054444d89e3070e099c064852b009a083425283d112a901966ff806504b21282076c96b157e278c0a381df1ab606dc09e8bf7190615d46e68c4501da278c0a3842d027a0e1c34a846d136a0cdc12a868881db37fc0328c0b18f6236c37e837f1ac235c40a08497071232dc34489fe8193278c216838710121e52061c62718b2311425c8617191e0652050c0d91a1600145b785f1188a012405c80ed18b210d431387d3117e164c6c789e3027a06dc2c88d6d113626d43fc81b90ae60ad412a811f1352027c0018bf7099231343598c610cb2030c6ff8c8300ca2c3c6058d1318f619743f388db0dfa0dfc2f980a1019211c423383bb11de08641e040c99b9a03642c98d8f1ada1cbc6858b6f0be2311402480b901da10d43e9800513c626d43fc889b117e06e44d48bf70992313435986590c4e316463080c319062c3c689865d0fce20445488ddd036e16440328c0b18f6236c37e837f0be625ac55f86e3105637fc28b83070c12253c2a58153023e1e4442a826901921cac6e68d8f0e5e25ac55f86e3036e324c0cb8d5b088e35843cd81c681932e0c064816708d6141c6ad40a18332356c05040c381b200144f189b50ff2226c45f81b91352145c30485730ad609543c88591027a253c0b580c3047a07a40b28669045e1f7a032c13100ca1c120ccc507104a2314026416d87f20ef2076c43901b300144f089e3027a10b406c88c501da0e241c38a5d07162c1446c834302da03b406c8389118a1b644dc868e82db091c0a8867d013a13c466287f90d1e095436f83b70cd209ac46381ab0c8903b606c88c513c627840028b05136a1fe40b6847b0a52112c0a9819901da11ac10240ed84ae03b2102c4f91529066603c82471012088413583f9033105b600289e113c603643fc89b50f22231436c854f129e06e40a1856518e234bc2388479073219a43af81970baa227412d40d993c6141c6ad8005085a04f45c289e11a1637345b785f1188a012405c87f90e5e03642ba846d0286363c641856317ee13240ab8bf30cb2179c0b68565000a278c06c89e1027a1b644dc83e1085a0ee41328b05029a2f7c280832d0ebe02042de8029031105b662c8627012e091c0a380e11ada097c68984b312d62afc0b68005012e097c0a88147048e202411081d30d0905b66ff81411ae235841028d270dfa347c443805506ea08ca076c0ed1a5103664f187f9000a2784582842d027a1e444da88bf129e14a4225825502a60ee41dd826504d61df41fd867d11ae1d7c196824701b20d0c45f86d90ec231c42808d29197e229c34585f881b308840b6809d01b20f22133c4cf03c7078c04c4205970a2f941bf802301be12e410241dd865a140404e866b03ba2cfa045cd1f0115097e0a8826909f5095e370880d0c0508166228c590c4e0812119c4930c2d08162cf888683fb16440fe42018c1228420fec74b09c107a636f871c835f133c1c7848880f304f40d7807882cf35846b88dcd1bba1b8c6228b6f141616a455285eb15c2137c212823304ad025e0b3809683cb1a2447741c58e962f62045c32b011506ce5b784c917ed02866e6833d1522) (q (ReplayFast.packedGroup 6 0x37341658d250b0e1ca4685863102c62c9c5fb8c7b012e08944d78129152208346b6896b157e071436e86f51416097c27f8d71135a220c3f48bc6841b30244f28c591b1e2dbc212898707de35b410642cb8d9e161a164c2a70b02281215fc9e5057e0b24368862b1a490b26398871c857f1eb45bf42bb8e621c7456c86cf0da20ae64608586856f1cc43c8894f0ec61c8415b80bf01822a5424b8488856f175444e87d50d2207443c1877b118a282215ac94f0ec627842c882b3056a25cc36e804a856b278429f87ad19dd0ace4f080cf11e10abe05a847706650a9662f831d08790a2e2ec85e31a7a2e02081c9e11136040a141c0cf174109ee3c8893884db31d44f14267819e19a212fc7910bf619a212dca950a720c3c43b40539a3e2dbc2f884c90c52129c3f58bf301be014a0d5cd1f0356342c4d7421f89de08442328aea842313bc0a2821f0421096645689510ca629c446a8a9a84af1c4c5234241859e2d7208cc0831751025e6048b6f18f61f844f2805912ea30245b78c7b0fc2316457a80590232025a0ebc1d70481018e4f0860700c5032e42980ca848337340e2423b978e009c4d7419f8e5e067a119cb6f00be10cc5e3422f89fe13f45fc422996de37346c784b312d62afc1008a0b1ae22f1c42983ef17362e64542861915c20de40d784bf053e1b74114422d8f2222644de8848845317f40d8421d935e25ac55f82010dc6282c2818d71035e2f1c25f801b053e240c0d8420f92d635c455f8a0b038908366ad805f1ae20c2455f8105038b137428181af038a12d202fcd1f00bd08066e6820084172f545e9420189ba140c0d784bf038b0a7c0d881c50aea37744c441fd915a161a0fac9510a420a9c35441f190b6215c4a38bd083db363c62487e483cf074438f88eb047a2f9c3258c3c83cb191417a8aa083bb37cc0da41d78fca20ac0d784b5053e18f40d840118022005460041c986d208ec55a41c79bf20a920e2cdf9063506d66fc86ac836737dc15241b19bee0c6a0d7cdff056506ae3208810834b2d24409419f8c82204a029c0530e2106665eb8710832f0adc34c4195856e358a0c4c23d0e3901ce363807282df0d8c0e4416d8c762bb20b3ca8703e101e60a2807882b706bc4f34155936a14c20a6c1fd13c1052626a84a6828f2fcc23184a682830dd4619413793da324a098c8e50f6104b63fa8b36823b269450340818a12144467c404793c62794582814d014209a41c48497027a03dc3af832d077602041e283cf0cc6011c2d781a482333424275411390ae22244408bce821f08b42e340ed8e8a1cb438f4009916a264c3fc88c700120a9c35c87cd0f7e1ecc49a89310aa62b4c53a89ab0e8a339c4fd888106f6197c52785a70b6a07a2074c09b0432083c47c40e7991a20d2070c2991a21036e4f680d981061a8a066c9e518160332069cb6f13c22e0c4ef8616819b06dc3604061828a0182064c9e7136a22bc4c987f90515030e64a84b3004606b43588058812f014c63040878402278203bc8bf037101ce4e086570e9215a2036c95f0f222d8432688c501d22d8a033c8ad0385018609b8cfc805f2174017404d920a283201dc9e111262472017c55d106100b60fa8770800b01344f381d1000a01344f3806d13be2dbc2f88c4501722fdc2648157189a278c13484971b9a01240168c590dba1acc3138c611bba13546418b0f0cde00ec2678dff1ada1cbc0a18d8f00ce318c6858d130cba1f9c4088a91048201846e6804d13ce01b401d81431b1e1cbc6b68c4516de2fdc2648c4d0be202e40ab802d0d66012426a89e31906189c62c8c61161e19bc36e84cf1a16344c32e87e710222a446ff8ddd08ca06ec01785070ace00646ad852c80c3018410c821d01862dac5c1852d00ba356a033c04d13ce001401d84cb005a278c2168497114a00bc07b806700c208643228005009a279c016803b0996278c21688a5005e125c07b80670dba29642e981431b1e1cbc6b684cf1bfe31145b78bf7099231342f880b902ae1acc02484d51906189c62c8c61161e19bc4a78ddd086206dc09e8dcd04d6039c1f98065077a2a6c1f6815303da13e459988db1a2a19743f388111522056c1958d5b010e0c92030c1eb00c223ba033c9e3085a2294395813d092e2a544f680350c5a06d40338431085a04f424b826b01ce0fcc1de81ed0231019e32281e510c500be026802d0f2201b444d89e70076253c4f18591085a125c23281bb175a00bc04f856b04d608f432281eb0e3e158412685d70bda173459f8307110a18ac3d982ea807731145b78bf7099231342f880b902ae00b4359804909aa001402689e700da278c641862718b23184587866f0dba09a421681b71ada00ec1858317062a05c463a8c571ab6318c6c78b33067e179c45288db00ce345430880d31bfe2674039403b93ce1e444a7859113c610b409e84970902121455d871b141201940a981bb013e15ac03b820b0cd209ec3d5887110ce00ec598407793ce125c24281bb013e278c4a7879115761c6c504815300f21644216813d114a0cdc5988077049a08f438f40679136270c234867503762eb442c809f0ad609ac31586450372271c59f406584d605b2016c005009a01b44f3874b0b22226c2b78067005a07f40668097118a0e245978a8d00c9025e4f389e30b22062433b802e80cb) (ReplayFast.packedGroup 6 0x9945df83370272056441888e104d1041e2aa86cf0c62230c2af873113ca25442c0865302c6348c086813f13c613f40888271077a2efc08382ad037e2a6a088c6f51061041e3318941020e1da2087c05300f20dd414680fb0b36155407a835b10022cdc280810f1016278a087c6cf0c62230c2af873113ca25442c0865302c604fc4f1842d021a13f411786f3071209c41568a9b077a0ce41fd836f09de0a42086c10d021e1a7207dc0f503062b6207ac0f5118206041b0409d80aa091c1ba828d0e562c143af832d0802155404e80fb0eb903d6590857a81a337346c7872f1ab62dbc2f880df0ac61f843628bf30cb214145488c0918b21d8c06840df98b2189c16d40d1812e08a2050c7630db901e639889e10ab218ac03c80a080eb316403a40a18ab2253c334892280f31b3c657407593c62fdc0db83ee804f3164013405398b21d8c3978d5b1906363c5b785f11a3e253c106805318161f841f586c517e6052403a853f0f66342c5c28aa91b9a278c5fb81b718f6016419589af025208cc5488c89157e07145058d6d1ae101d603a8dcd1b1e356c397805318160fac5b785f10fc21b146418bf302920ad410680790b222e1468f80a11a162c9c3b184cb098a03440948a9118b235b44b58abf038a282c6b880df0dba37743718503035e12d414f81b11bda0fc44818111003608ea050c07500f216445c280531816320c10687630e5e356c6c78d6d13c606dc5fb8dcd07d62dbc2f887e10d8a2fcc0a485051522347c62c8c7b00b20cac4b58abf0402282c6b882331a1626ba03ac0790b3601d4279835b0ff618ac3fb8b21153e0ad410682470f22253c2af8731134a18e427a81d109622cfc4e1871b013e027442589ed113a155441888d1125501e603a87f70e622c8438e407593c60ad4106824700f202846e680f51ada18c46418053181608340db8591170a1d8c3978d5b1b1e01d45fb40f58b2a18ac1b040df98b22dbc1978425047503465b785f10fc21b145f98c590656325406f802680eb0fac5b785f10fc21b145f981490a0a2a4468f8d0b164e316463d8059044a26bc03a40a1929e165431580650abe1cc44d282a717d628143918931126a18e40e884f50dee12c459f82871386027c427822d096d01e603c86cf0da218ac1b040798e621c7203ac233041d0196367850a80a708343c8894f0ec61cbc6ad8c831b1e1cc45b785f1184a342c5c2806500ea165c3d98a1f0a3e1c7c3ea8aa90b4a317c4f18bf70d26210c6e684c91ada0f64029850515221b7444b82ed00f2265448740799a3e2dbc2f884c90d8a2fcc59381b71ab61b2c25c8059018626bc4b58abf038a282c03c832680eb01943fd87f701a230945c28d0b14b20ad410682470f22253c68f87630e5e356c6418d8f0e622dbc2f884f3164218ac1ad86310b02194c0b181a9016629c46e6813f13c62fdc00f842f02a206dc26485fb15361b141ec884317e6014c3eb8d6d164e0bb428286cb152212e402c80c3135e25ac55f81c514160284545863f03b101960688c2514b2080c15a820d048e1e444a7855f0e6207f4032815f02ba05842cb87b300fe287c28f8587053a23b4076871f03a21f542bc8c5f05e6278c020889d111213444cf82df03b6062c03a8ce71106273c5d7407581ce251441b834913da09c44fe809d1922269c03a80f483b713f427f8945110611542bb893e80cb0ad410681fd01a22964101894f0abe0aec2ca829d0c560b2c2c3872906b618c43298163027e278c0ed84fd02a22a6c032890905ba0f2a032c0d10576165431582cb0b0e058c09f82b5041a07f414e8653129e29641ad89e302a22a6c03286311a16347c6418b6f0be22fdc26486c517e62c9c6128b8507b2014c39887230d1a307c0d48dcd048e1d8c3978d5b1b1e2c5425c8059018626bc0948a911ada25ac55f81c51416028431f832682a305441c484fb0d7609941e983bc83b7342c68f8c8316de17c415d85950c562fdc26486c517e62c9c6128b8507b2014c106873105961c8c3468c1f03fa37343b1872f1ab6363c1978425192a12e40948059152226bc5e38c89157e07145058d6d1ae1034610682b50f22253c3b180d10ffa076c19f87b30a3e1f544f1889d0baa02fc63e41db81a21ff410682b50ec613cc2c086530352278c050878281a3083415a8791129e1d8c068833f0f66147c3ea89e3113a1cac40580bf18f9034615a820d04da16542cd862b059634943c8894f0ec6157c398829b0cd20d6c318865302c606a409f89e3160a31d4216880b01a22b3444e81db152a08bc28c896684db0ad41068283057e1b3c13682b6857f0afc368862b0b0d0afe398871c8117022c2ea42838f5a2dfa0fec581050605740fe428385920a9c5bf420d856a253c68f87630e5e356c6418d8f16de17c44f28c090fc20fac3628bf30292083429f87b31a162e144f18bf7164e31ec04b80c3135e04a40be8c89157e13a45548dcd038a282c6b68d7082fb31645e3817d0465083660483eb16de17c43f086c519062fcc0a489e5056a347c62c87630e5e356c6c7820d0fee13cc14186310b022e146e68bf7012e0cac0948a911a1626bc6b6896b157e07145058d71178e0df4119420d98120fac5b785f10fc21b146418bf30292279410182b51a3e31643b1872f0abe356c6c782bf0b2216545c2862b0592)))) (q (q (ReplayFast.packedGroup 6 0x18cc0a2813900561194237820480570f0c38d81d10a7500464f18043007e001c185835d0e56013c1468053197a1cc45478b7900561cc41858001098a132c5478b7900222b62029c007009e2784146835d0e620ffc4308041151e177c2eb8a3d103a2054297404f800e010c01f8055129e1cac216849504de0c2c1ae87310e3a2a3c5bc804f00a61b3c368801f118a22b43d98b3b15d62b2c43089fd0692036a02ac9e10a7e014e398804f11822b62027c94f0e3a308c491404393c6001c021835d061609bc521828d05aa0b12021c0070616253c0218c93053631ac24a8abb1245010e00389e10a7e253c15287ad19dd00fe4f189e5000e0c2c1ae8731007e0a34027809306ea166c05f80c1184a1e0402189e5000e00fc02780930e62208436886cf115a161a021c26f092a10b454a8aeb0c861d7c12d855f01aa010c12082c4809f27944f0859115d100fe4f28951000e0c2c00a804f0b2e16542cd862b00ca015435c8587085e16043298163027e09bc01f80e108562c241de846f00a501560278029002a001c1858c93053201740ba4053952a046454d404f802a2794003804f12a20c2c1ae82bb03a20cfc50f87b30a3e2b2c55485a518be10ac1378861027204cc15e829306920364196404f93ca340400a80070616324c14c804f0a3e143c44e85d5017e05d2027cc9318d60a6414d8d010f222544185865b092a05d44df85fb157602fc0dc84f3011500564f085910565001e3988007002a165c53e4047802602fc40540278b0630842c7401593c6001c4a7801505a6278458280270a9e18ac36387630e62014c3a4804f124619a40238c7080a7001c36387310e45013e18a83130a022a54631814b1601009e2a780b50cd20aba00ac6c7178a2792003c73100a6013c2cb800714b2132c262871f16f20054013801113c600ae02a8375049a1314265828d0abe1cc4216809d04ca0bdc02185e116ba084422c821e802301541ba824d0b2e0a342af873113c610b404e8277072e098400882650f260bdc02182cd0bc22d74277821110c605144e181a7129e1a4c553402793c6320c02787310b2e1c7438f801513ca03b46128b851a161d443b1872f1ab603ec013804f0b2e2794398871d0e3e03b43a8895100ce2aa4498893511aa06f425b8a3d110227ec01586eb0f91009e6e680271102220c2be8d6d00e9009e2cb89e5147a06f40138d2480eb2dbc2f880df0ac61f843628bf30cb204a46c78a9112d62afc1bc81af096a0a7c0d886e30dba3772013c55f175e1bc4138848d139d00565b78c83009e2e0c4f089df0b2e2ba460589e5004e363c00a8dcd00a6356c3978b6f0be2037c685856313be1f843628bf30cb212cc0948a9118162794399876300ea214c5e38d6d041d0056029828d009e1cc42cb871f13c22ba44f2801f13c601e42168365002901e603c8a9f016500560ae815f129e1e44334889b05d5001e0518053000e1d8c0278597067e278c04e801518f9001e02980a31ada038c1ba8c83009e0cfc14680e501a20d942aa8b65062e0c4c28080f1067e21fc05f8a9513ca165c3b18731115a278c00380a11a61001e21689a515460a342af84fd06721b6c073836f04e232c4162861909de04bc21882170a8605fc0bb80070e2503c64f18b6f0be2037c68585630fc21b145f986590e5e356c2828d8f1b9a2a445c2828d0ec6268448180fb12d62afc1bc81af097e0a7c0d886e30dba3772068c9e50ec6014c0518d6d01c62e141ba804f1a16165c19f828d0e66157c64187310eba28f408389e317ee01040de87fd153e04b4216879d01ea2d9405f80d106b22a5460e8c1f190e07042448ca703960c4404d810b10da092c25480f104e20e5416b82f6820f157c02789e50b2e28f40de80f513c610b45fb80e501c62e140518d0b067e014c3998c83020e0c542808d6d152a04cc0688975045d041e2af804f13ca165c51e81bd01ea278c2168053051a01043ce8bf701c62e1405183751a160cfc3998c830baa02fc54a8ca705b21ac46b680d081f72dbc2f887e10d8a2fcc259809717ed03d64d28b1f17aa238424640e580fe013a071c05301460dd4027833f051a03ec1b2855516ca03940718317062621fc07a8c7513c503d6398859701ea27944a88d3d1862054c645821313860a2c4d4861314f61c542c540fb8b2e1d742f08a8e81eb14245c740a381ea028c6e68b6f0be2037c6418d0b0ac62e0c4f089df0fc21b145f9865900a61ccc3b1872f1ab6363c4f18bf7036e2ccc02c84b302522a446128c0b00ea214c5e38c89157e08045058d6d1ae103d64f08c2513c9028e4f0804f0b2e014c14689e3085a03d43fe8a9f01660d941aa889d014503d602789e3085a26944f08597067e014c1468aa300e2315c03c836506aa227405140b3934a165c2af8a3d106206f44708ce0814705740af894f0f2219a42e840798b2e157c51e8bd5037a3382038c9e10b2e27944a8874f0a3634f4340404f80a60a34398807906ea03d407d85910b36043c52c84cb098a02cc675824d06b2041c038804f153e04344f1404f821e132c03c84c501f6166c02987310b2203d41ba828d0166093452c8ceb06b2041c46189e3009e01541ba828d0aaa157c2168b05129e028c495826517aa30e2086c04f00aa0dd414685551186157c2168b05129e028c54a892b04c2) (q (ReplayFast.packedGroup 6 0x35b444e872f0f22278c04882030b02019c45683c7126a161c12886d104921ca40f8852e812337341908ddd01162fcc1588afb04fd022e68e8d5b085a2fdc01e801d0d4e347c2398d0b1812279432c8b27011614144b58a91157e1b8c28181af096a08e409e8af1053e06340d8873d17b5022e64b8c8316ce030a041c143003a2794041808b003a27940a18083099e208c57489e08117279c369808b0e0a2782045c40d1045020e14b83630b360d3426789e70ff217fa005c9e3085a00f43fa828d172e09c4005407b853e12d203cc2a11a1e2f8a03ac2dd107101961b1803d051a2bf2030c89d111e01a202fcdcd0656087202dc29514cd015620e813d08322552029c72f1911013e4f388bf0da603e2024c67f196213f407340439a3e09140d540418abe166c5028b2b023900fe6ad805f1ae20412005c59916261bc44e6400980161f8431b4007800e002400282a70a9e253c4e088ad1256248c3d9866902ce19542ee402b8a7e0a9c19940098012001c00288ad0445002600380050192278c01f8041000e00240158791129e126c0e88b0500ba0014456842d027a2a541e181928083001c0278004807f001c00280c9000e07444f1802b09361f04685862716de17c462280b9086a31645fb84c9127a1be40698b2d0c9227842c889df1706012426a865906ba363c00288ad0e5e1d540218d6d1906221c0208853032e0a340cf896b157e13a401f8a0b1ae2065460d894f0f22226c0e185210e9e24d4305821503ce064a020cc59000e31145fb80d30c4e221c5b785f1017210d4264893d0df22cb432489e10b22012426a86591b1e001468f81ab135e065c4b58abf09d200fc5058d71032a2e744f0889b1a6a0cbc0d68b11050233ea015c143000e00140648d0b0086014c0158d5b0e5e01046418b6f0be2001c62280b9086a01243e98c590c4e002402a86591b1e0014456894f13c62fdc0db84c9127a2c3c25981291ada25ac55f84e9007e282c6b880cb110e01840668b9b1732109469281c30406186431086230f7e22a44fd84d7135a02c2015c04300a6342c015837500b6278a030cc830c4e31646228b6f00c9010664184cb098a2dbc2f88007188a02e421a80490fa63164313800900aa196412381d1000a22b468f894f0f22278c5fb84c9127a2c3c25981291ada010469982f5167e026c588863f00c2241c38d406591b6221c25c80cd012a2e1202dc009160a011c63e402b8e5e347c3c8805b129e001c004824703a2356c00288ad135e00ac5e38d350046006c3228b3f013e026c588863f169a1c6c3dd80a88057356c5b780070be2311405c843500aa12cc02487d30cb22c9c4d7819f1b1e001431e8c891ada2afc015405b800e189c62c8c4500b62dbc2648bf680b724f46418b0e8023363c55f84e9002101566418bf280a7010c6858052805735c4274802a80a7356c3978d6d16de17c40038c45017210d402487d30c4e31643f0893d0df219642828d8f17ee034c59684b312d62afc274803f141635c40658c83110d013e4cc86e10dbe34a2021c007000a266437086df1a5101066c78b27192a25ac55f84e9179600fe0eb86dd1bb9002600380050192279401f8007004a00242cc800513c6254406388ad164a192c02181d1093634941ae886f0862132c5f381e5187a28940b6804110c1010e00389e5000a00fc00489e3004a254406388ad164a34943db87b90392192c2cc849b03a20d744378be7187a191411a8a250f5605b42a9804104ae15fa01fc00906ba001c012828d093607444f28005115a070c4f1842f0f8210c43258be7187a0cdc322823d046a07ac191831f058e0b941738713007e2edc26080ad142a276c4f085910e3d00fe0bd81410a8100260038005019200244f1402b941600461eb81af097e0a7c0d887e50dba3772004c9e5000e001445680091a4a1ee43db8c4710f61fd436e820b04b22b22004c72f000e07446ad862716de17c462280b9086a31643f0893d0df2012426a8d0b0cb227940128733181200146c7801114b22fdc6418c7b161e192419581a500120c846ee8259005602545c2861b10a62f1c6448abf09da075c5058d6d1ae100ae0038005115a070c46f88e1126224d44f087550b221d3c076871f096e08f4625898309e615841c185b910610026003800513ca002401240119b1e1cbc0038d5b0c4e2dbc2f88c45017210d462c87e1127a1be402484d51a1619640128733000a18f4008800713ca0094004800480231b746ee8d6d0a0a320c587832b12d62afc2768827035e12fc14f81b103da2f1c42988870f220244008800713ca25440128005115a01ec29089f3019e206c0a9802b03761c6c12788d507e900ae21681d10f06150c0748a15062a0ecc10b8101152900465c28124800f050c003876313cd001e4f18007002200fc08d80430056077c025402b8022001c16989e1007e166c049811b0b2a165c31589c1129e1e44216835d061609bc021804f03062c1424a805b00020cb459d802b0606077c656850708de020c5d4813d076d013e24880ab02cd010e4a78595016a19a4554403f80221cc453e402b992604dc287889d008d00464f180110086001c2c889e10b36024c01f859113c22c142ca85970c56253c032829d0f2200a424a826f06160d74398872301e6248c00f8ceb058e19a444e86310fae) (ReplayFast.packedGroup 6 0x3c1d183a500ea022a007c009000a0744003800f095a246c03688c507460e9468280750076018a00ac0070012001400a801f136a22bc4f18b05129e113c271870902a6241407e8501001200144c987f9136a001c14b83cd02862b4c6878b6500fe2214028401f802a007c4f18007160a1d6c2d58500804f002400284d714e60ce435b87e3133500560048005000e278400a89990dbe1b84015838f088500560048005115a278400382970f2200540e889e31012108c0b5801f06260c541c7815518ae04f41548d1908961b0c01a862d04d6054c04f819d1661007e0038017892e056a00ac9e11136164400480051382153c04383ad029a147445d804d0c9e1f0c26b400f800e166c2cc855a8013013c00a800f001200a411b4015800e133c4f389b501ad003e0278009001e1e4400380290b2a165c00b89e512be0e3c315801f002e00240038143052e27941c7859b002a157c3c8889d0e1e2cdc2aa89e31636346413883351072281441f85fa803f055424b81d10c2206e412f808d0b9219d200bc0090052001c24b815b002e31d44f14017801216444f04015802a279c00485950b2e1b4c29380f8802b00242cd8143000e133c2ad40098012279c36987310e39002600384cf00121d8c11b4009802a005c6418b6f181200243f089e50abe1cbc6ad80070286133c39882971b1e003c2f8802718b21b145f982b300be1d8c00f8149170a278c5fb8097065604a41c7827b0082373454880470316066c3658049163635b468c826b0d6200fa024c0070ec6125c0ad4047801e017c3b18ddd0e5e2dbc60480090be21f84362800f19062fcc0a48d5b13c62e145fb8097065604a40a18d8f152217ac41389e51a3e342c4d7817d00a62afc371807b1312282c6b68d708083003c39880150abe005c4f28007003e09ec1598763071e278c4af8143052e26944568b6109fa020c18b849702b5009e00b89e50e621c9200bc0170ec61b7200bc9e30286005c5828007052e0e3c267816b1a32003c4a7804b0e621e44435801f19a6011a00bc04b002e278200fc7ad0f6632d200bc00f129e007c4b94015800e050c0078d0f002a003c0038143052e0c2c267835d1512343c4f08791129e007c3ea85ad0da6005a00fc731001e14fc3d68cb4802f1cc400f8720801f01cc003828f0286133c04a855f071e30944f08375002e166c40085950b2e155459b8313062a278c4a88b1b012204c43158d19001e0d6c138887f08ba28144198a2702a6348414440178e6201e42af8095000e01cc0a184cf004e0e3c61289e313c2005c4a8871d03a60a3c3c88155175a0bbc3788d17132a09c4041812309fa01fc5bf401793c61cc40398007071e133c00b871c804f01e42af8095000e01cc0a184cf0e620a3c2c089a500821c34013885d13c6108c024809b000e133c68b8083800e133c41b883516ca09c458d8d18804f0254003828f00e6050c26780790b02010439889e30e3a2ba44f0809b002e01cc0a1809500f2278c003828f099e1604020873115d227841ba871f0ea21d1438688ad12a2157c698808304560d94441855516ca009c06080bf06262a6c0a9845c802f005c3d8409b800e133c1d183a5012101064008591062e27841ba804080f30254003807302860c2c03c4095800e01cc26789e5071e110a024c19b030a062c4f0860700920e0c2794063800e2fec6878c33113a018a01dc9e10e9e00ea049c23119510246003828f1672331c58d800e811727842c88ad4810726940398007051e0ce427e8aa30ef20c5c4364075861605a2039c76313cd01664f18239007a23a200bcb1b0fe1002e00b800b13ce1b4c40786848017016400586e7003a278461289e48017278c02c800b04ea016600e805900be278202cc01700b2279c40785fe80b300744f28959002e0c5c18587910abe01643a482270cae25945f8854f138211142d9862b087e0a1403984fd00e9016600e801702e20c2c02f8b850d4e1cbc3b18d5b1ada296405b83631b1e022c4f1803d08e6342c6048c8300b2005c1858317010501666e680590ec61b7202ccddd05622fcc32c85051522016464b8bf680bf02444f240599a3e320c00e82b117e62c9c6e689e5018625ac55f86e3105606bc25a829f04722bc40d88ae117b60614686805900bd024606780908107022c4f1803d003a27944ac8083054e0f1c34187b30b2a2dfa045c0170116279c369880f0d0902462ac8c2a80f706cc0ee807a8117005c4f184231636278c01e849e810700744f289a5054e32e404185c316fe1ecc5b6403f9ab6283c55e8637192e06645f98d0b096625ac55f8d1f07de00fc26e85030dba37744c481c7096a0a7c0ee81b51bda37bc20f891707f605e426f40838b66273a00bc01d02860d8c00b828d167a279461289e0802f00744f28083002e033c3a78a8f1746167415c4017803a2794041809101160a6c4f189510b4a317c1e3876313ce1ce4099803d18d62a3c1268c1913c2005c14c833b0411005e11c8bad092e127c00b818d04d6029c45582208117320c00e8b850d4e2794041809118320ac45f9814313c202dc3b183631b1e35b439789e3011600744f28581115a161c36887310e39022e6e6808b06423772048c0910ec6279c39c835b01e623045024091803a2e14353814313c202dc041876306c6363c4f28c8306a6))) (q (q (ReplayFast.packedGroup 6 0x17da01bc8ad01e5008e00389f680432abc011802103a614343474023800e08e44f14021800e0d8c00389e3007a10b4004813d031a2abc692829b03de008453340018aca00240e8843913c61d240038497027a00cc0ff8001006e15b200dc0230036338a01cc9e302d600e2016cc591191005609a802d0081001600a8004806f174c557400d801a009a01ac739004f00d4003400f862e0d7a000c4970cae27840008a590f2215b44628027006e07e410380410a020cfc292862b00fa03ba000c001062614f40078a7f0009003e00083130a7a002c41740018002002c17f4001807e0d140358001122202f40048a95026a125c31d81f9001d004e413803b0362004c25a403f868a00fc189800103aa244201fc2ff00170c5c1af400980160022009c12700260a7a006c0130019008601089e6802f004c00b403b802606ba008c013002100de00981148067004c36e402b80261842014c01301ed009e0098542801f004c3bf400d93ce133c4f18143001a34ac00580250f2200a401b803b001e0e8c330816f0056118401f400f93ce278c01384cf004a1e44014803700760a5c00788ad08460d8c01e82c11a56050c005836d091e094c22081e500660c4c2808911111600ac20181a1034600fc22d83de8067279c23f8121169a090c019403b874a16aa01bc9e108460d8c14b800b1a5627944af85210fae1a8424b803e8053133c2118363052e050c00582391a560db405b834f06ee07945a1402793ce133c4f18143001a08e401e83630872278405b882315e22c6c01340259136199c0304021802622fc00f89b50ff2047c12a8aac803f032400240138026007c4be86e10dbe0d8200fc013000e002c009800713ee00844f1803713ca00944f18013000e007c3fc8029053227b439d8bb106b625dc4658271011e171465f403783a2260a014c013000e02244f1803d004204f4216818d092e0d8c0e88aad14cd0096009800713c600f4010813d085a063424b8363116a1cec0e88aad03de299a010c021047a00a40f4402180421b8401481888043004c69440199ada1cbc5e1401393c6008400984cf0042278400c838f13261fe41da83cd136a14fc56940138032004c01480248043006400988af004211f458d803b006e054c0a58a1b13c900ee01089b50032264c3fc8501067e0f345694037871e2d5a010c021006a133c411402593ca27843a7895f115e26d43c38102804300ec00cc02513c200dc4f2874f008e008400c80050052022438f823d158207ea01bc4cf005200944f08047003a125c0e88021000a00641b3838f088614fc0228188801f007424b81d1071e001411c841d001e04f401b8ce2808f00944f08013136a0e3c002800b08360a5c1b187f9092e078433c826b066e000c03b8936807300144f1823900a9009624b8005099e08fc05b802500160a5c1b18143104601a45718377007201040184025862a073a009c4cf00260a8c1cd89e3083a275458d809880270744009802509560e6c26789e3073a260457183150061004e26781e2801b00d40068013017614d2022c3cd0aa501060e68cca807f191411c827d00dd00ae05e802a80771ffc1788c46806b133c00040258012009200ac01502760eea017c157028d007600e800880570aac0b98044804f278c11c803d084627ac057805b0321007e24b8548802b031426c400580120012007c2ef022e2132000c009000e00040078313062a0054000800704e6278a00ac0250262278a007c0990003001c14b8009000a00544f28025001e26d40148951003e022c4f1802b1a1e026c3fc899300020c4c18a8027199e03f40a7815304e21f7455389450f1e20f442b8c4712ba3174284851116aa0592000c007002a279400f808b00560024002800f12a2266401289e30052074414b8b65110a000411e871715e615844c140018116002400280071a1e266437086df13261fe44f1809b005226d44578ae71a62254438f87ed0e8a1d440178001188e1424288825d0b9623b410d861d123e1c2c67383a104f22512017c007012203f40a98a988057007c00a89e5001e00a40408009000a272c623401f8012001400788af002a27940e889b515ce34c40128007052e34144f18423003e018c3fc899309fa15744a2883704e21ddc0a78c4700e2026c5b28b1b0825007e0048431000e108c1b78029052e007c01d8cf706ba0c2c02e838106ae2f9c11a80c1066e19844ab8713058a1e5c131817f025601d200fc7f510f60024002818b03360142007c009000a22b400a89e50012009400289e3003e003c28c8187030a044c4af8791000e00ac013835b01fa0a9c1018153140a23dc34e8c5d012500ae00a89e50012009400289e3003e003c0c381850226257c3c88007052e20041538143040601fc04d8b65075622144e1871b0bf631740c78332801f003c004800503a2001c14b88ad028634c404d84fd00560c5c1898315004e333c07e814f02a609c42258945094a3482015c00f0286026c0048005115a34c40e88375000e108c3c8829710022d941a583ab0ca2221406080bf138628245398d050bf6054c3fd84f3005e03f43348271080e29e416882c2804f001c58d8b5e803f27940048025001e00144f0808b0b22226c30285210e9e1534454860b0ad622b41018d3103ea099c07585b7004d003e0e880071236) (ReplayFast.packedGroup 4 0x544f280230036133c0138929005619140018513004213f44af8af8804704f44f14021899e009c0128674802b33a41c78009099e009c0e884970056005c18a8313002a00c200dc01b03a2003200dc0270546106c0524019803e02140038393072200c2009c50d15662abc12a40119566143456380c9003e00044f1813d083a00141dc808500b1003e0448004800f00044f2800713ed001609e823914762882000c00900022784010800703a2125c0f0836313c608e40f7813d00ca10b401e818d14ce0a6c5d24001801e050c008872f1ada0a6c6c780211906001c05b8dcd0046000462c8d0b00121b9c6358035188a347c5d28399026a189c24b80330c8e2e1400280290c7604246ee86a7043207dc0f98bf3005a00bc5888b27008626bc54882e312d62afc371801317b603fc1e485e9113a015c183401193c604f400382390042125c0e88363007a10b400480dd031a1cf4671400f8042001c1948363016e00dc3c88483000e0d8c0108009006e000401181d10c7a278c11c8431007a003c2658067085e0b0417a8b42801f001c1b180b70012278c01e823915e22fdc507872f1ada342c3738d1f190630246228647086a2fcc59382fd0cb207446c7834d1926003c6ad8505092e006c64a896b002200645e389af005a1a9c55e8b850dd2)) (q (ReplayFast.packedGroup 2 0x2400a8003002e003408f8255002233741c8839300610006004801513c6004c00780010009003e00a801d13c6003c01c400180020062009c001002500460008010802f000428640158002007a006c001155d002e00080c880072acc000c003004e27dc00089e48007000c0e8800c8007125c00480170016) (ReplayFast.packedGroup 0 0x16001c00089e513c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000a090000800140020000000000000200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000a090000800140020000000000000200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a090000800140020000000000000200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 157, 170, 172, 187, 204, 207, 213, 215, 231, 235, 250] 0x400088000a090000800140020000000000000200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
