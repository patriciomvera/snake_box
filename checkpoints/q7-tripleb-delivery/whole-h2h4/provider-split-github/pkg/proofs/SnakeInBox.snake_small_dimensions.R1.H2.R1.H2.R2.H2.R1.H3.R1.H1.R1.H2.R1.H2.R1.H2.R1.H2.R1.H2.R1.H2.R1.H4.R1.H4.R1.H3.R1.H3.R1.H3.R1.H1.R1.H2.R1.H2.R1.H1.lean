import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb4561234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66891)) (.fork (leaf 0x10616d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x102145) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc4d82302)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5602c)) (.fork (leaf 0x16e2d459893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbd5732e4)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10c147) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121812)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xea1942a845)) (.fork (leaf 0x1722dc54839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822c456831) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc8589310)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc157b2f4)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc31833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63cc6d8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c6585b)) (.fork (leaf 0x13623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x122894)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce19c31847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2744688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1822c4568a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239464869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6565234)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x109145) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc6d8623e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16629451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846c8a1)) (.fork (leaf 0x10d18f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6704e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d632c5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbf57723a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118629450))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d85b)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10a163) (leaf 0xce595242)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba56d236)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x14622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x101147) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea394628a5)) (.fork (leaf 0x16228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x104177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2cc51833) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422744a88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x10915f) (leaf 0xc357f23c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x102159) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd1d9c336)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10114b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb5563234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x105145) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744681d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11f88e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239434865)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5b036)) (.fork (leaf 0x1762d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d80a)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcd593242)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc4c839) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44a835) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120890)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762cc5589b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10115f) (leaf 0x11e88c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb155b2b4)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19623445883) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd159b244)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b839) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b454831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc758730c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc05792f0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1941a825)) (.fork (leaf 0x17e2dc53837) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xcf597242)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45689d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x107147) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcb58f240)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39452865)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc3d802fe)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb355f2bc)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19626c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd2d9e33a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb4d62234)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16625449883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x103145) (leaf 0x12222408809)) (.fork (leaf 0x1722d459895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11f80e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e23c4580f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2ec598ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5702e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c428831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b859)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121892)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc778df)) (.fork (leaf 0x1e22c456891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb8d6a236)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d452835) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x120810)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11e80c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb0d5a2b2)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd0d9a244)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43683d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10c145) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc758723e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x6a054)) (.fork (leaf 0x1762d459833) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbfd782ee)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x16e2cc53897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xced96242)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21e434867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x85)) (.fork (leaf 0x10e1b1) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233448851)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x104147) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcad8e240)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea39462865)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec5983b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2844e895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61cc29833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd259d338)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16626c49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x107145) (leaf 0x15222414809)) (.fork (leaf 0x16a2cc52895) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc658523e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15629451883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11d88a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc598a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2844f897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xcdd94242)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb9d6c236)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa25449815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2e45a835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc9d8c240)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39452865)) (.fork (leaf 0x1a224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762cc5583b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x101177) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10815f) (leaf 0xc2d7e23c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe618c29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622b45582d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb1d5c2b6)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd1d9c244)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee19c23827) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb7d68236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a835) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc7d8830e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b435865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc31853) (leaf 0x129822))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x122814)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61b435863) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45a899) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x87)) (.fork (leaf 0x16e2d4598a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x109147) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcbd9031e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x10316d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc4581300)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11a804)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x123816)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x250a194c32915550e6652786f0870f2aa41908b1306390c861908aa8870b0eac5544383851209621bfc6b506b10d6e5518127089a0a7a0e4c8bf039223121acca510de10d5e3d688be86ab293443088be869f0654551434d8e320d221a5c83116c220d21a4c841107608421a3caa90fca277441640e9919e03a21a0c343068a0802194c329114603a6469821081cf039c074820c867f217c431820a865b20cc55443299556227c0e988a2864f0cec19b8200864b3d747b642a38546365a18dc2a31b290c5e1518d92862b0a8c6c843078546363a130c261194d0bce1308ca485e3098465142ef84c23282176c261193d09be1378c9885d709bc64b42e984de3252173c26f19250b961378c9084f309e463d42e384f231e216fc27918ed0b7613c8c7485b709e463942d7801631aa168c29718310b2e14b8c1685930a5c60a42c5852e304a161c27117ed0a0e1418be685830a0c5f24287850e2f6214cc28717ad09b65e4829904da2eea15fc299176d0af654f852685772a7416b42b995320af2045ca990115017654e805c856f1ebc4b242ab8c2a185c55c42a98f2a25dc4a342a78f2a25dc3e342a59b561ec46d642a39b1600046c642a18dfe1c0438187050422214c42b8ab8853f0644551428d93ba2a8c02c8aa884fb2fbc5f880898ac20224555427998de085c638426f991a323c3284267995232ac0ab8aa284c3326c10d8c9c848f317462d8ae31865037606e8c468017002c62b8c470492002c148829718ae091c6048c191856002c14b827118ae091c62c8c3f188230cc6138c17053e301a124cc1d15c2307a123cc4717fe2b5c600400b8542098414b8c1b052230341468bfd05062fb413e824904ce09bc13c824700163dac7b48b7c8017002c5c54247848e2e6213cc279174509be1378bb084cf099c5e0424984922f4213ec27d17bd098614b829104e20a0c1438c2f1862307c60c8c09181630045fc8be717b20a8c136826117722eec5da8ba9022a2e9a151cbc90bde2f12150c297052209c46218c4518660a6c6158c1918160a7e5fb8bef15a62fc214dcc33183a2b6c60f429985322e941098ba6853309845d44297981e0864608429184e20a345fd427185220a5c138826d04c22f2c5e68bc517722eec5da8ba9021e2e9a14bc28717b50a461418be8851b0a34143827d17b90a361418bea850f2f4c0018bd485072f8410a8be284fb09241388bce8493099c1248bbe84cf09bc1338bae84df09e41378ba084f309e413e8f691ece2dea13ec00b171109e61238b9684e309241368bbc8493099c1248bac84cf09bc1338b9e84df09bc1388f671eca2de2138c00b170d09be1238b9484db09241308baa8493099c1248b9c84cf099c1368f651ec62dda136c00b1709099e1238b9284c309245cd826104ce3d847af8b7284cf002c5c04261848e2e3a124c24904c23d8c7b08b7484c3002c5c142499722091e54e8b8c80172a645bf400980122cb4005424380122cac005423d80122ca4005422980122c9c005422780122c7c005400780122c3c0054005800a2b24003421b800a2b1c0034219800a2b140034003800a2b0c003400180022b04001421780022afc001421580022af4001421380022aec0014211953e2a6c55a420d953a2a64559420b95362a7c558420195322a7455741ff80162a5c00441f99526002a0f4ca670015079e532800a83cb279c00541e38f8a001a0edc7c3000d07663e0800683af1efc00341d38f7a001a0e6c7bb000d072e3dc800683931edc00341bb8f6a001a0dac7b3000d06ce3c2800283531e0c001419d8cca001a0c7c65f000d063632e80068317196400341838cae001a0bec653000d05de317800282eb18ac00141738c4a000a0b8c587000d05be2c2800682db160c00341698b02001a0b2c57f000d058e2be800682c315ec00341598af2001a0a4c577000d04e62ba8006826f151c00141358a76001a099c537000d04c62998006825f14c4003412d8a5a001a095c52b000d04a627d8002823713e4001411989ee000a08bc4f3000504562788002821f13bc0014101800e13b400240ff800e13ac00240fd800e13a400240fb800e139c00240f9800e139400240f7800e138c00240f18006138400040ef8006137c00040e58006137400040e38006136c00040d98006136400040d78006135c00040d589a60022064c4cf001103162618008815f130400440ad897a0022055c461001102a61e28008814f0f0c00440a587820022051c3bf001102861778004813f0bb4002409d85d6001204cc2e700090256172800481270b8c002408f85560002041c2a9000101f6153800080f30a9400040778542000203ac137000901ce099800480e304c4002406f825e0012036c12d000901ae095800480d303f4000406781f60002032c0f90001018e07b800080ab02bc0024051815a0012027c0ab000901160548004807f029c002403d814a001201dc0a1000900de04f8004806b01e4000403380e20012018c06d000900be0358004805b01a4002402b80ce0012014c0650009009e0318004804b00dc0004023806a0002010c02f0001007e0028027000d00760028025000d006e0028023000d0066002801f000d005e002801d000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x25d426584c48ba3085c0a781230205135610a8410854f00141534009889e00241d484d4808f011c55345cf8bb22ce42ef45cb84a22bec12a40b1843202c2003c0070ef10d761ae8aaa8b9300043c345c5845227c22dfc23d14d116f64168aa8899b090c2664589843216222dcc8a5155516de4508aaa812f15cc54e8096855b000415645b5844e24aa2d9c809154d16c64038aa686970d2c55445af906e2aa22d2c835155116864188aa88b17085c081435f86be2aaa1b0c36115550d961b28aaa86c70d8c55545878436199a01cc2130071065e0cb8aa28277086c09d419383262a8a0c0c181154105ee0bd8aa082ff05fc5504585842e18c214ec0070539160e3ff8aa68af32004553454b84862a3a191c805154d0c661918aa885bf0c6455442c980122a52143c2150a95092600484d481770b7c05d8c6518b6184462e40bb8af20b2462382490592311c2bc80bb050e30e461082c5032a09f416082990a720afc5d98acb176909266198c3704920a1a05dcc1d0176307a0bcce5309263952065c1791541031e06580c704010e861d088f90719022e044808a8b030f4c100457f801213522bec9b116ce26aa29cc539178d0b261648c4e8a5b14b4798457b8a5a3cba2bcc2c918a109f613e8bf2832b0654601457793aa26c22bac803154d064606781c1032115863cc88a68abb3c2c4ef8f0c8323085419d81908aaf34c43838d328a9f394c46a8e548a9334c43868d3287230c9c1ce83908a8f001410645459ae21dbc6b745439a7e34c46998b0a8a8338044218e0280cb0e2456c839280c70194031829e8a7f033412d419983322a8a29eca25143e2ae229dc397074a0e4a27fc14d04c6095a1d6c57106b10cd6228814308590c7e134825085af0eac1d682cb8ae217ea161c14d04a10a6e5538131026a1ffa14bc36f11aa2aaa148c31f155109e63398675041509c610984fe8227044c550426f954e1f344df880884c3193438086f481bb380419a8e02801714ec29e826104de0a0c645827905960b0c005827105220a5c6358c5b18da307414d80dd183e31742d78bf081bb2fdc60580dd183e31742f18c0081bb30646038c17185a30fc06e8c5285870b0c61382d7048e30ea165c2d7048e0b2c61f8c55001631b229ec267196914ee6638cb885c7099c659428385c614ec1648c5505060b2c620453b98d20b246278c4718ce31745728c5a85930a0c61e8c3b05360a1e1368c22850709b41618c2884db0b2429d853d05060a1c29c826c8a7b09f45fa453b832a301229cc539178614945e2453995522a8c5e2805b178514de6be80071afd14d66dc80051b7514ce6e38aa70a66371c17e8dc88a672aa43e88dc88a633a344928e8e8a5f2a9c78189d31e0114b67968a2b1e5514ae7a682431e9d0b467aa80091ead0b2e1618c2d05a206541488c0885870b2c295827d058514ae0ca8c06823f047c0cf81988a4f34c411a8d32832b2ffc2b98c00808f145c54c80468323020403d406d9546064403681948a3b28a43518a148a331c0c38083488a2b212c55c4513955220b441b851f0a0608444238ab88a230acc1ae450d83b60842281c8450a05142e4d88b691359141e2ac86de8a07212410845018b16163410544fd8f9a26fc4d744fb90862a9a20ccedf08323b8227cc94716ba252227bc4f30e360f0227ac89d155513ce38e871f069113c65268a0c89df17fc0a484ed8c160842275ca27142d13a63d788c889cf2b540f944e59542042c0cf817e89c7087c08581f489c3127c11181f089bf1f7c3f1820a89bb0f941f1820089b710c421b8ab689b32aa4492832289af214442d8210829317fc0a485fa89a7227c55544d1892a0f3c24441619192058445f44cf84420832265c6210c462ae2262c97912ea25cc4bb82110c3a187c55c44c39dbe25ec77044c1937e1f544d644bf93922a9a25ecaa31552112422884050632064404a84b980da0832259c7d30415126e2c888f48927239446f821089171f544d6448795de065a242c7131571120e4be897f157112061f48a0c863b0c74554447f99ca33ea23ecd31044a34ca1ccc64d073111ee2b286f688ef293443b87ad08eb232459e88c288e7229c55544719546066c578834e88df25a45b0896c88d70f044014463909a118a234c8dd1571119e526896888cb3c541148f1687632c1c128416182c20ec21f7c28107dd118e307892a88131ebc526840888c328445ab8a1688bf0e3458d838888bb389471d44539d36089c74e44419e6e110220ac415154d1126554845106391116439887b0711110e2a6821087fb0ff47a0444187fa3cfa203c407155510fe4ba8973157110f61298b03049d109655381b503761ffa211ca4f0c9a1bcc0ce8970882f293c3268964882b207440988028803293420044118b16152a206caa908a20c7a205c91111fe0e2a204c3e9117d101e1b08b1106c510165518451069d100e76f84171dc110063d788be87ff238455c43fd9e7608f479e43fb8d821afc10543e990f20fa21fcc5fb168217f21fac17104210fce35d86b704150fbe0e7824e87d321dc105419b83362a8a1f3c6fb16aa1bca1e2c1c304a10f0e0b6818d04210f0641e883f15710efe2eb8b410ba90aee3d882ba82df05bc10843bb83a608421dcc8c716de23021d8c1e304210e9e554882f16ca20b21cfc799144e)) (q (ReplayFast.packedGroup 6 0x1b6e59f85690db51c7e1ce838a8e3b1e54191471b82aa2a8a38cc3ab00c91c4e3d789dd0b5d1c3614b820c8e1304bc09a85fc8e0f1c0c10846fb85162ada0e4c38f162a0e2a0b7c571118a07240b786008dd31c0c37b426f954e0d24108879504dd1b7e38185690ded1b76000820a8db703a410887a311911a5e553850f0aea1a5c09a8b370bb91b663ca884f06451b5e2a882868d97030c1ce838e8d93250c0c7894a84ab093c57b82548a0b141413846c78c0a2cf42ff46c5954e26fc3cc81338af204cc2d946c38a1e182c2ee45b981d208443c985b88d7b26fc10246af8c12159c30046ad886a0cd2355caab0f3228ec269469b8ada0a1a1e1c60b07851a5e09a81330bb1082630485590bb5081633b868081830814104829e817b02f406082008d2b193437c4661839e1982349c9d70d2326e44d9417b954205ec57481808beb0d2438785f48d1f1424138468d8502096a345c1050d13048c2c54687820a04f42c5415982b205b430046858ab618242ed468384220d243d285ae8d03252c4a487950c86084233fc94903ae250a33ec78f0b9119ee2b287030cf31bec5a486f68cc3030c330467792ee25e410844879546121c1a74671893228ac507458187a216020a0c0410182050401c410d821a05fa337c2b3055919b6090858a8cd70f841ef82008cd3067c0d1820c8ccf021c1ae466587ae198e24a84888cc30a04134813f04b5197e5138a0e8c47167c14343a38746242c555461385fe0c0410045f587821c241a445f38f5217220d4c1a912c917be75d8ed48bdb3aec76742f19d5a3a0c17845e79cb239b22f2ce2f1c91178e7178e428bc3381c70e45d59bb637c229bcddb1bed14ce29b85328ba734dc6a545459a6e354229cc2ed1a4114d66858d208a63342c69342e585ca33ea133c26719ad14be65e8cd68a5b099c668452b997a334228ac5131dca184c76645138992184c76844c98a2613242fa8eae8a2714c475e44c989920bc42f98e848993131c2f78e6e898f0c1c2f68e5a860f0b742f38e4485bb0b742f28e3085bb0afc2f18e1e857f0a942a28e08854b0a9429a8df2854b0a9415f82dd060e3682152c2a51bb90afe26382bf0bc2358a263c4bb0baa353225dc4630ba634e2231c2ed0a72348a176c2ed0a5e3432176c2e50a5633f2172c2e505da339a172c26705ca334a133c2db04ce32fa113c905044e118a1d9c9250765104643c8551042a1abc2b6841088b72a1c34d4061852a0182163c45b058d024625d809080bf132402f4379898e0de211cc4c704710236263808c8093131c024426d84da188a13ec26d189609f428a8c6285b709b416d851318991196232852c8c3f119430f46198c32187a32ecedd1de1196e76d8ef08cb33b7477746579db63bba32aceb51d91194e75a8ec68c8f39e418b46459c9e399a320ce511cc918fe7278e648c77389471e46399bfa384a319cdff1c2518c66ff8e148c5f0bbc6f342a39aae0a8a316cd59054518ae6978d428c5334b46a146279a5e3512005c00b19e518960058cf08c47312c16d426d8c4609b46124623984230e2168cf4505a10bce7a182d085d73d147a442e39e863d2205dc0bb19b50a6605d8cd8801702ec0058cdc85070a6466040bb8c460b8c17982eb01760a0c644462385323312310c29919850b467a382d087fb3ce41fe452d9e5214b230fcf270a5915ee792857a8c373c8c2bd44659dfe119230ccefd08c9140e77d85028c2f3be4281431b9dee0c6a30acef50635184e75c85318bea3aaa18bce8b062d0c56744831488a73a1c22985311d29114e2298ea28beb17cc2fa8e810a623a422fac4531d3d17ce73585ef9cae17b672085e79c5a179670d85e39c0a15166f78535854a3762177cda705dd0ba66d282e885cf368c17345339b3e0b72152c3070a6614d46ce82a51b5d14d629a8dbc8a6714cc6e542a39ad60a8a162cd6705890b066b282c08a6f358415f43078bc20c1c29b8d5f0a8a35ca29bc5371b0117866a485d59a6a174e68f85399a1214be67c852b99c60bb666782e584ce32ea16dcc6104f9099e28a826705da0b946408c5f05b5099e1338cac8a2b3124289cc21186906565da8194864b2ecc0ca42d1864a0b442958f5285a30b447ad4325864a144c2958f508a270b447ac446588ca3c4c2978f0888cb119478e45038a063c442978f068a07119478d431b86363c3c2978f048637119478c4317862e14c474c431788a63a9a18ac3150a623a5a18ac4531d490bc617885311d250bc62298ea085df0bbc17882a51b6d0bc629a8dc485df14cc6e942e985d20bbc1528db485df14d46e142e98a663742173c2e705d20a946d942e98a6a3702173c5331b9d0b7616e82e7054a36c2173c5351b7d0b762998dcc85470a8c16e85451af50b7629b8d88858b0c6c16285451af10b1629b8d8685830c5c16085451aed0b0629b8d84857f0c5415f85451ae90afe29b8d8285330a6417880bb190a0ba214cc267196109f613e82ef05ce0b74641427d84ce32ba0cac2c5032a09f41608299057e14e2274c6ff15521c0c38287010a261e94108851f1062140c28a43858fae1f743e68385071112c625884e88207085c0a881210205090e131811103e501fe1218a6b151d01ee10a807f00f5139e49288e7071d138e10b83cd020e040a265c21f0216139c27144c592e6) (q (ReplayFast.packedGroup 6 0xce424c84889203030c42448f38fee060c0b7487590e221d4105443390ea15bc143442f886610ba2a1cd410a86346c69248ef8cee25b2275ca4d09d5106e3b482ab04210fd620d8ab6816b060c37b83f5118502ce05980b5040123b6029820c91d721fc761474b88a20a7a2a5c74b139a152a474c55b042116b627686028b5716b42d5820a8d13054434448e78d6a23865288a1891ab02241af479b8f362a9a468c7670de1233602c844891932aa4551805308a20c740198404918f1aa45168a1891771ad45278a1891631eb42e448a794522862452caa3032e2b340cc48a3820a09cc0f648a18fa619f244fc9bf0fe92276147829e9133293450c4897810a0d8244aca4d07d22862449c39d067a0722099c5b302660764108488f949e2832276c60909d914962ff8b3b0c0501ce0f6807303e1016e02d8525155122362c985da9117125c3bc4889864e1c7a443c49906b91f16482890f157116de55587c50b6d0a0e1928ccd15462a8465c873105063354674451390223aa40ca8755064a144a323c8110c8d0bc6754881105e118562ae861489930c947548811032a1d542648ed488a720442294621864a1882299c7550a650b9e3aa82e689770c940ca84bb1aa10ba63aa82e88c5f1d543174885864a0a0a133c195064a099a05dc32501750b760ca8755064a0b7472142a5864a1d540ca82a48a730c940ca853888c70c940ca8462860f06543aa8325060d0afe0ca83250eaa0afc70e452d832a0c942964883832a0c9425d8d4a85cb0c940ca82e485b70c940ca82da848f0c940ca824685db0c940ca82ed1a4d18662ae861888cb1574232461f8aba187a281c55d0a05185e2ae86168cab3aa432a46539d52194a18ac81106290c5e4088e7b062d22067548eb090ff3aa4759486b921e152a0aec1250b1500be065802f02fd054e0a781530401056e0ad815d040121a6436886f0415219e2268123053d216e5138a1090a734c41198d3290a32a042e5484b8d6a2944506484984ca172a423c147063d211662e861118b5210e60e8593183d20de33b8948906b0554419c28104ad200e76f88031dc120c60ca8325199a0b92417c91711e920b655182811053049c0cc4773894a1dca412cded1c2237d4410cdd51bbd207e7068dd50ba920763798b4f0de120664ee89650f562062136c7670d6609b240cc81904f226aa40cc7c90f9e082a40ac7030aca1bd235cc6b10d72203606182650b9518963e689ae853326fc4d9400b864a189414c8ccb1026203400542998532002a409c731196d0c9663e811318fd065655381950a2e0c923aac755154d204673f87871cf9203e7a582d0901b0a0c05d45b98b722aaa405c0b705121d5a404c14d100f112c216480581861c7a01cc14b0071200e4c58989042120060aa8157135904360cf810c8fff293c50c47898f121e842e447838f0625b23fdc1d903762302020ca7f143100e602080388db31b645534115822a043c2fd47f78c0204b42fd47f5954e0844340879503b616ca3f6ca5114211fae305850f0d861f9659b85d88dd3159437447e18c1a183c55c47dd954e213c4dc85b28f8f18242b286048f8b2ce423944078112157c20347c38422147c27747c18c12159430047bf889a10b22b5caa70b6216cc28b89d3019513562b584d48f7b2a9c07a89bf0d8a1e023ddc1550f730a2421e47538c1a1d4c2ef407f938601fa3dbc2b30f3d07362ba81cd0af11ed628b803902962a823d9caa300ae2a8c22a812702a60a7a3adc75b04a61e8e09f8aa08f3f0b4c156479d83b206ec46142b5856a250c3c9c9bf154d1e1e4888aa68f0b15c41fc47838396259238ecaa706921c741084781954e0d2410887950b651dfe52786948efb15c437e477b865608323bcc4af091110be2178ab68e6b0a0439a477794a21dd62b888be8043099406180210b962a8a3b9c08707791dc67698ee6835f337c0d78ce08ed334c43888d3289433334295447b8942133213ec3490a3211ea136c56b0de1091e136824704f91d7e6ef8df48ebb3b7c4c58ee08e63337c0d38ce08e271c4c55447258ada082a384c2e305e51b6e6838d0e877b04440f643a3892e1222155cd310e2a34ca0c1c6f703061bc214ac47302d2134a07ac799137e1b22032c78d0b91008601080f514a2030c0e48aa707460e7455581c3037e070450880f300ca24941d585710e12231439888930b6103d601081b7018607241ce8aab14a206fc0e080f300ca24942b8874f0e4903ce17d82f5040100860108aa2804b06fc0e082008043294436d80030186070c5088265145606fc0e082ab15561b2c1ce808707160d741b08077014608040128021087a036c145828904f62b8c02880f307660ef414a80f48b43147c2d042ab95522a9c4208a23143a2a843ab82890a3e15c449085a10bfa275c4f082aa8eaf09a409f82528eab36643cd8d9a8db72aa4061875d036e070c5288a11124a2aa43aa875714a21d3c36d4757955628ac3a7808706c2124c3ab475d871e06dc49087548eaf232446287a30ad208423aaca51073a2aac36d874f94a215c41d681830ded1d0e37f87428d2b1c0434a474d8a420d2a3a3c58504151d0e3828ab88e7f392c730473985121cd60aa824e8283015c0a042d585aa0ab2398c131025617f236dc6db0e4b03a4462472395520d2410887a30b5d) (ReplayFast.packedGroup 6 0x6262c8808d806a1eb4030887b006a172404684790d6a2d5415d8ef308521ad40e28035011a109c20f89bb087a264c3b781890f762a8a15dc2bb1de62a8c4c585c90ae20eec4b28969133624b443f42bb83a611da0c4c785011f2464492838c811b018443d808d006a19f4553408d806a02343d8803b006a3bcc21384210f560b7a01ac06110f6023c23c86b5038a1a8c5aa8ef3084e107c210842907e6084c15d8aa104c6094401a820107ba019c0bf81890a36272c16c8aa30f6202543348219121a19dc515896f133621fa0c4c6b51542098c7798429083e018404783f30426071412880350402019c0bf83dd129e163427f876f0576109c21089d10f622a8c0c487af05bd0f462b88381098a10fc48a85248777193437389c487031d94306860486ab0a3414f4309810e07b2170c7970b6d0aee03086b5038a3bcc214838104a2098c550408d924a21dc3d6877680c3018404687ad07e502362c6821300c21ec477986b5038a2d542138421139a15c417089cd0ae2084c0308ef30d6a0714492808d019e26ec2c087a715460aec27f8aa085c3273c16c80cf137613743d38aa109fe1dbc3c287c70c0a248c48a88b90c1a182c276864d11de266c4ea887f1442286c55c42bb96aa3bcc3b782810f821fdc30086770422193447783e7131e27544ed818d0e1e252451087e0811b3bcc21486b5038a09441318aa080c33bcc214806107a20f4c3f489c680c3273c77986b5038a01843b784ff154101867798421084e26041f980610576033416c85931376023437589a10d1e2a9a16cc5230a420b7a15dc9811de610a435a8b55124a0eec03c83db138e03342c9837b0ae20ee41aa836311ca0aec0e2876f09fe2a8215dc7f7092619dc3268968811b2d54779899f13921b9c4b24061930201f4779842707e60eec030859b0b260e22030c3f300fa106404a8ef308521ad435181c5138210844e689cf019e26ec3f482bb00ce01a416c82e1011a0184184876f04762744291851b032e00cc4ec81c516aa1a8c7798219121a19dc515896f12d2263c326894b04221e5455349d9841a01d40f981f515aa022a184c21303320a7c01983090a4601724c0c8770d6a0714779841f08521ddc48c898113261f5455349d19de6272437589a10d1e2a9a4e7cef308521ad40e2825104c62a824e6cef30d6a03343dd8aa288333bcc21486b5038a10641dd89cd08320fcc77984290d6a0714213841f084203343f48067154213fc131876f02fe272c4db831d03122a8a4e6c25104c62a824e5c5230a420c724e4cef3133e046c37543bb924a0fcc77984290d6a07145aa8421138e03344dd85930fd201a42b88777077227ec4e489cb0ede1fdc33b896f12d2263c32683bb1295272e77984ff154127263e086090ede1494291829e938f1ad40e2825104c62a8220cc6b5038a21dc20c89250eed10667798427083e10a420c89930faa2a9a20cc39308322a9a375cb55082e25944b786eb12ee27162768604938309940618250932700043c38aa70f1e26fc4c985170af126ee1ed83dd0fd126de4908784933307cc56a81f493272a8413182510196019c3f4498d810a08324c5c0cd0f752626698822f1a650d8e555836315aa0d924adc4a30999253e1288add04ad18ae513887e8c4f18ac3138d311a6634a45858d1a926f28a44a141638bb2058c2eb48a184ca22060e1825a90ff283c5aa8a1690b304242e846559c02380c42c8aa6862f04d4097860285cf0c5c32a42c185820b9a05dc0bb19dd195643f865488a721fc76242ef88a6396473942e985d21d541778de890fb0ba46f2486785d2378a229c45311010c5673b83148fd3033c4a7445988b22a8a13bc27715411a0e3418aa8897b232425e47a181f224da3c5c7a10f151ede13280c302aa1a323adc2f5066e1eda333caab094a199a086c10d154105460a888668d170f2c3db46238e921d6a032c7d500c90ad615982b48be721dc2f945558d4e15543114689827a1a2a17bc2f712b5106643e88a087eb3b7c770841907e902fe1ee8688807302fc01c452f8c4214ba3f3c7e90fce082a4c3ca4d142d26163cc89bf0af12606492839305f22484554497b84be136a4bac50f0b61259e4308a4d10b5258e109820a92b70f6c3cf49599cea0c524abca27142d25564308a2d12a31a8c3f6494f81a208024a0c3a9072524fe06180da926f19dc3218944926b18f42c2493392ee1e9c4b448e18ede09523bcc1cf0ef1199635188e087ab0f541eb82008ca7198c33283d504010e561d583948c8f191c329491d9bae377a48dc91b06662ada02dc91d0a9e2aaa01dc05b154500de01b803b03e10ae63cd82b8901f3adc2f78eed0c3e0ff440784410c36140c2618ee692573974494c8811ce2114a0d8ccdf03623382027c04500aa07c201ec03d009e07c2493c7670e81247e35986b10415247672983751ca90cce70083331c051e2e3c585c88f231e442e4491b9c06380419787d99552150455344fb9c022c64701433389f60ccc55445e78bce0bc2223cab7088e06941a744b38fb212ca48bcaa302aa1d2a1a3caa90f5e0d1a2cbc6a10ade1b5a15bc9dd056d10ce2cb85510d4210ca3e8c1470296080217ec2fd15521f44553491181420832486c1ed007e07ca483cd1b0aae349469d44cf819e184a08fc11f1545087e10f84ce9207)))) (q (q (ReplayFast.packedGroup 6 0x19567008e030caa215455c4abd8aca2af2384c7090c2a2bee2bd844090a7214c3bd4a6194c2178257cce0b157638ca57bce010656380a40fc81f15752afe5138abe95e71e6451f4a919a22346c4838d2515212bc65138a1895df353c1604aed9866311c42285388a7f098c0e1853e8f7303343dc4aeb8a1e15d227ec4fd13ba2d3414c44fd93ba13f231ac799144e0a52291c64f126909c6291820b0a4209c20fdc1fb033513ce31a864b146907460e88a68869b13cc1a64ae995c6178a47cc8f90fae23d22aac56d0aa92b966ea82a4918f2a0452688c695c717542f0478d8f1a22c2570c4df15352b7e1f984d495bb24842b886008abb3b2c760833d1da6157256dca4f101d2b66084858a8abb3bb42ae4ad78f4e11d239cc0cd0e71097613d825d04ad1066359841895ab071435a826304a12b4e0b8834895a31b1435e44198ade106229fc2890a7d1aae2af86aa959b24243cc8578959709dc41a4ac983c6252a563c0d10049131e232857b098d2b164df87cd13692b0e0e38a66939f21844e7481f9bda37846fa881e8593248c164446f81f203f42374ac18aa6135255fc79909a50ca61708328957b03fc07e84ed0c0a2cd43e04aa59a6208bc6994a9d967a1812237c67712de11bc3d2864d0421299e082858a93a3296415b486581d222a2421c6a3149e2842418c5dd0a2e032a408caa50421203e54e820a8b731c0c38085b88b5f2aa41968b350b5d1d5612f827b04ad1b9e290868e8d431a8426a461b84be09ec12943ff8f5e0ffa2aec5030c3e186c263c3fd08821c221ffc9210ae229641ff433d9d963b4c4e843258c361102178c865101d065619e884314ce1b9c1788755032a0c942638e6c8a2b299c42188308a27299c421833d0dce144a18dc33d14ce210c373855d064a3aa44088755032a145418d44c9867a299c42186e70991178619e85e08977210c53384ba8c770cf431d445d867a1172133c84304cd0b7619e884314ce1b9c16e45399086299c29c44639086299c2314307867a299c42186e7060d14b6421852c9107210c5338882848f210c123447f94ce11fa176ca6710860bb2005ca670016340c68c43fd90ca0ff2220c86508812aee19e8e20956b299c6804ab394ce33fa558c33d1c452abe54086bf0d82137c556c2791369175e48485170bad1aae48486aa954b2aa43d28683166a0cb254fcaa91242147c3914a9d8c9e259254dcaa9124214842de44f78f5e25ba1a6c4f7069a0f0254cc38b15be0e4a54bc3ab019a0e22383c7010e0d2a56083858a8f872a142ce8740857f163c49086af0f850a96533833d10860a942f084fb057d2a4e23e8d1a952334f46838534951f277c546ca27010e2aaa545c63d126d0b9653388430a5a11fc40982e4951308ac55b4a8783462a8a282c51b0a0915162a282c094f727d44d64a798cd61222538c9bf13590fde51583f70f32252a4f1c11113c513ee6f584fb1bd921967998a5b1e690cf670b833d1c2e219470c433d95560cf470c4a6f9a56150a466c8cd155129b65408a148537176c59885de826b2a9c14d813516ce16c2117c233045e08320a2c145154529a6083866c94cf33d40e28cf694cb23ac76b4a6392ee252a530c5d50ba7174c299421f843e083404281f4871b0eac05c838c94ab2aa422882f905bd292e47f878707250b6e42182da9493219c6fc44f5955624242af84f4948f0e7405c838e94871f543ed820a948302240f64a3f937e252a16dc84505b528f64928571077128e60aa83ba8fe71fc43f985d6946b19cc2c24a3392d62d8c4b64a2f822604444a14a2384c6070c1614a1f858234ec6a74a1d80ea0832509c1c3129d282e0db8256808b0d740228364824b049427142c18dce0b02299c6e70a650b1637382c48c5b1b9c31642a38dce0a8a152c6e705490afe37382be9407286c3f045918b2223fc47a49f593a62a9a4f9c9dd136527c652f82b68923123424881a493df124426649ed8b3619fc0ce82108f6b00ec14f405780ae1ed24f5c263077527a651688611421279e5418873141927962c787490e811b6e69f85430aae1b6a4f1c4a503d9277e5158a2903d927664e98aa693a3130c773477b9c02380c06e877a939f289c44c432986522aaa4e6c005042123a613b876f04ad0ca6474832885c32aac46782e0843b088c10e8ab6939300540088340938f055c1f749c584c62a824c9c6510b09260670084d71c052516554845500b20b7a478c64f0b091ffe35187fe883b116420e89b0917f115455447c790f628323cbca2b092a2852387caa3050205541ad46eb8e0a1bd2373cd5d04ee356a05dc0bb199a335222cc45913ba2aa22ccc5990d1d1a3619c871e82ef28ac5138360826f04dc0bb820a8cfb00ac013c0270301172632889168b6f1dbc21e87668b3f15c43fb42cf859e0ab22cdc94516b62522291c59f0b46082a214caa900b20eac16f41a5834a068455b442187f6286220cc553050d0ffe45f8b6b11810f7647882fd07150f6e106821f010a00f4027803701610ec60aa825a84d3030c13483b104a50f4e131802504a10eee0db868c86af1d9c2c7860085771dbc14086f683132a0413c87670b1e1d02030c87706ad00d601a80610faa2a9a046c8d907fd018601a86b5038a3bcc20f8429132600d43d68ef3011a06242c9806110f6109c1c689250eed) (q (ReplayFast.packedGroup 6 0xe7c55348a98ece1d3a3b0c9091151001e3b0870b000d1be632881270ec21be4385c70b0be92d9e6ea8b66973f19440cc45638ac60a1a0d7c16502720aea0d5ccdf19c22a8c0d781aa911f1ad44474b9d8d6a28322a2caa90f9a27742a2449b91fe21cc24d4b9b949a279a5ccc1c510912a4e0d18053090d01fe3a88a2100fd151655487af124216f2231c463154d12fe21d847a88ff0ce43e344638f9a12fc21a89f2846314f411842c185b6188466a8b070a5611fc2988d0708c60b045498544901310d44044a5f94be15c40b74b27924a0eac357479194861e4410545918e86213c15044b38966164219fc33f164d15fe1d484ad0afd0c7618e809505bd2e5e32883ac88d72a9c3e6846a96bb25e44b4422d8ede08b257bca4d142d273e35a89ce82df1fdc0b7411d823a083256bc1a5033102f605e838a8df709ec37d40dd95fe2d7457b80dd154a174a074c0e915ae08425cac65114652abe12382db188e1c64619420793ba2aba0fec1fd040e07ca2fec603168617f25c9c155085906ae0d5820c89d721842754b91800608ba2dfc925075623ca118c5bf157108b6328829e827708c4116820c815b02b4057813a838f071c34444a18942204c5834b538de61bd45a9471985f21c625c7c093013a0a425c6c18b033a1bca5c5c03b00b217ea26cc093013a1362250c52f094227c2165c76705952e263b7818296d31f34556c9bf15592d2669d82c4939b1c444e6822e92d725bc5a4896a967f296459f4b4590ce2d12407ca590ece1f0445c880f12ca25bc08d8b68970f192431b8746970b1cac39489aa970726fc3e689ae970329643ed8a43123e2cfa5bfc50f0c16176208ac76702292df62b886f696f7013c1064b7984ee17625bbc50f0bb12dd601283b096d71ad45278a6c89eb2dac27a4b739c1e18ea5b4c64d12ee13ba576cc33188e2bb44228b6896e31f3414c4b6d8b262af25b4c5d30aae14ca29cc5330a72155c2e9475781861d5a0bfcaa104c605fa5b3caa91bd61504571417f822205fa5b2c77b04322602586c26316192ac617a8ab095f337d457c4b5f8bc217542e982eb8836000c55242d185d60b42462c8c516be230a3e1c7490f8523e654285a711f1288e49087c087cb164c13b829a87c70f941f18a2296c706f44814a238fd2288a14ac295026611ca341caa906921a0c28f834a96c30a045054b19820a040a1cac0b907290c5672f831491a72c644c040c7818e0e52454c55b11a622a25aecde11baa2aea5acc63d0b352d5e31b858489ef293427b42e385c60bca530c47f14c12d563f4888294c314d453044d38aa6134a5a7c9190f81241e4838aee969b142410541158ae2248408a82709697091c2954b459bf22d067078ab2961f38fc2f14833827e20ca582c499010e07c230ac69d13c917b609f8a9c8a7f04fc29f44039d823b4c776861708ca0bac1688afb0c2a3b9c77484031d6e17b2580cdd5157514c66838d0f0a622c3a032c7a900c9295e52b82c8957714dc57f8abb0a8237b42ea44419dce1102299cd0708c6174c54985328833165420c4a899a6234cc2938a8895bf051c4e9404194a2010255fc26315862c02558c3430f3d216607780d715bd13ce35284f28dcf1f3c2c686e68c5b0f340df885885d318b4174462f8c5a18ba151c2a30c5d0bae1fe82ea85c70ff4171463b956218ea55acab11c712ace5588e36817702ec55a42c59aaa0b124f8cceb15651086540842093a706e4582486d957e2aaa31ac63515550fde4e983f68f6f12bc4f847a181fa1e823adc3c7028610d43df46ab836e1eda181c2fd06051a862a886a0826b1aac5554131826204d220ec9f508390f2e1e5875a82a30544551406590da019202ec03b00b90af601d82bc826f04a409b4a478672291a59fc64f11a12cee19c839d039123462b888d08efb2964327877c96732ce41088677055205cc5194b3992f2192c51942ad859a0ab259bc64f13a12cce3b382be93d72ccc4944883827e27aa299c8830a652cd63a88745087d07461a2834107aa0742599ce5d165f38fc72344bb87f6273a160c4bb0581250e4df879912852b9632783ac8d3f193c34f86f490a72b942f0898910a5282e1318a0a95c32aa43d78ae08f8315c452c87c10c021fdc33b8a3312de19343d384ec965b1dbc54e4b2b899612641ed4b298232082a54ec2630386095a47cc91911f113be2768a9d09dd0ef624b83bc964f290c3c6820a964b11fc298449b94fe1f5c48c849a898f185c30a84c69647185c220428385062aca55dce0d15752c864df8673148626ba568c5571a7529a65518ccd0e620a923acca6b13861d64435470989da14042ee457b9d7e185c76984651dce0ff4384444188ca18541fe857b05d611041684783827a29a2371ca3b15a11b8638386e30dc21e0a58fc67b163b1a541084b1b96760982311c2bb0c452c6610d877a962f1f8414d46dd8dba1fa2446c27711191e964bb87a512dd074609e81d09627114c76b45238d3e148a588cdf515fd2c3e548847d1a7522fe540845905321f3445f4b0d83860f841ef8b009617354c16248bf917e2a8a584c279136124460198910960f33a45594b05820a0572580c7e904a12bfe7058aba936738cc72349af935e2d344d94ae7937e0a645a689ae89fb1f3427e41ef83de2b9c0f84afd88fe344242ac47f0a69) (ReplayFast.packedGroup 6 0x46408b8a9b15422a8c1c082d70c0628f43ad876f0eda2a9c0f481e303ce13b44c187e10f8a2884435857904ee1e6c12b82f7004907a643d81150f360bdc09441af924a28f455080951de621dc06c8861155621ec43988050a0215c45b78aa70fb61b9c284868f00762a8c387875b137e26d45408a0513ee07a45538509029a21dc06c85010ae22dbc43d876f03ae18040c181af09da074c08a41e9954e3bcc3ad89bf00761f6c0a6844b04261ed4094865105ee0b4c37a879b056a10340b8894b0646063c26b416995521f8c54d4129804a13fa08ac94b128e0c8c4fd81d916c213b41e1817d0de9025604a8aa681572aa44ee8ae0812b157443b88790a862a8c439886116de21ec7798155022a071401a8a050d6a1a8c4fd858d0a1202547798aa30b1a26544d08119082e2a842d884fe812b1414373868f15520be4228842d13ea26d44ea89db012a03f43268969031e2a843568836812b2a8c22882f9007605544e085090e7216342b881290ede09ec1458281012a0be44a985e107ce02ac0b68676815717740b28591042102564b48651032e0254525890f124a28f4593860101560842094c2f915461ce40aa8257122e09dc328886b12d217840b185d91066084208ac8731de62a8c0aa855d01b221dc43c854316de21ec08a89950cea26844d381190252045c4b78417154216c457082f9152e15c41c082f90e121db40b48a4b120a243c49284830b5905a62bc8a9d125a285208ac8731de6157406c887710f2150c551886115562dbc43d816903d219344648289022a2aa43068bb9035d23260f4865102d2157443b88790a86168c77940ab91ba1f8204ac0ab15560be429d8509012a073427640958c0217742ec8925011209dc1c982d913960e6c04a8033156e04ec24f81f0906725fc3f0470989de0b5c52581cc8b633bcc06c876f05122b8417c82d707261e1c0e684ee8b471664373803b122e2aa20f4c16910e63bcc2ae887710f2150c5518b6f10f627444b289691552263c4ea89db05f22a5c2b885a30ece166428481d70a0a00ec0f4416990e63bcc55181550aba036443b88790a8621845558b6f10f618340b4887710f621cc5b78861155621e42a1855d0c1a03644a985b1073a030c0e48ae08b6321dc43d887316de218455588790a86157430689530c9a3bcc55180d9035e2b820b4c9d112ca2aa422c898f13aa276c17c8a97100a15c428085090a0a1a3c01d81d703d217a42fc85b102d228f22d8caa905f22a8c0aa8a4b0b22176425e8277033a095c0db86f483d32aa417c8aa302aa1bf40ce81e90bc22eea0ebc76f05020d620d7c5090ca2055406c82f908a21404282868f00761ed411681af03ae076c0f185b1147a292a0d7c4ed04222c9c0d78a4b0bb918367798aa302aa03644b4896f0ca2193422c898f13aa276c4ee8aa905f22a5c40285710a021424282868f00761ed411682bb03d2292c4e581cd0e1206bc56541e9924a28f4593860103d2084430687c5039905a62b8897903c619dc27686af045a05a22aecb6f07d2193c4b48ef310ee21e456d89a107e616140c78873166e2aa417c89db13aa263c22c854310c22aac43d8a97100a15c42f0855d0ae22a8c0aa818f0c9e249451e81e309da0d5c5578593126205c415d843c8abb2dbc43b88790a860fa43278ef315b6263c4b4887b10e627544ed8b3715520be44d083f30b0a063c54b8861155620142b885e10b222a8c0aa8459042e11145d087e90aba15c445581e3155d157656d8b370c9e25a477989a107e616140c7857115460554089899b08b20ee42ae85711de62a8c0aa8aa905f20fcc01d85f908920b7c1ac809500fa0a0424380c1085a23240368aa102d620cc4f2821e8abb13bc3b787670aba2a825ddc59109792ee606188928b2316440eb85b2897b2a8c22484bd04322b2e10884d715d524c60c7893102652abe27683570c0600ec0b482110a1e0c5c2ba4169954605c40b486f50536030456545e19496102c4928a3d01a6078c0f384ed0f8a1d94300455d925e2a7450a45439de61f6c4cf8ada894305e455786210176128468a82f9152e311c40288451546333461982e51a2234ac2a18b0b10fa37e47078ab31c963984005862705d218e422e863f1cd2256417385711d961e9c276841b042237546ef8df515fe38cc7238e5d1252114c76b865d0aba179c2f185e10baa174c29a8d070e0e2ede2ac8588976b2aac24c833906b923e642e88f8823b121c0cc8053023900ae0cc802b053d2ece11680e195ea064a06fc8d101be0384328829e92230114488836490371ec440d82de976328ac24c8a14975f06dc13184ca8cdb173c2ef85d901121e1c1ae414f836e053c084866c8613099424c81c30611238e0e1849900e5236e46d88e315712eb63c788b09757030c59d4ba99552112c16982de974f0b742f38195174b153c71542c185822bba591ce5f1251229e35488a6897300cc25c426d8ca209b2426caa302861144549433d9d963b04769833d1dda2c8a2c8c1bb03b625a2150c591109a0a821b3c085009e0d9a56bcaa3027e2b5a250c6211546333466a84a080ab343c69586da807f015401f835e97470bf43eb845e9743164c1c4490b924a24641c744df92162a9a138c4df04e12b4617e82ed94e22a9a160c2db0c4233545838d1105da2b4416049d993b2))) (q (ReplayFast.packedGroup 6 0x1dbc3b38252804f3bcc1ac81830f5e009c0c8415995520be40ac41918f4e193c276819083cb014c1a741698ede05a430041af8f360c8a013c02715510646280860082d31dbc2768aa305021d3a0afc1b503760c8a0acc4510851045e26780cf01a21fa4051c5810cdd025643c8877170e0fa201ac3c705f22022013c2f9152d001e551803507d2085c43b8ef310c2001c17f83010c26133c5558191004a15cc779815507e6193c0eb89c504b5001e4308aab10f621cc402803507d221e443b809516de001c08b8aab1de626ec10b87e9059e11345c989f50ae205541f9892506f6009c10d864903ae2a843ad8aa7170e18dc4d489a101462a9c0d386690a861572051c34f105a00ec37a85bd0a8623b2013c92515563bcc4dd82170fd20b3c2268b9313ea03342b880d302aa05641bd8ef31376085c3f480cd01a603445558805004e00141bd89251de611344dd8b9313ea03342b882170fd2034c0aa876f051609ec0eb87850c0219440b9803b032e028c0f381e881470f0c21781e4804f001407d89251de611345c989f50ae20554555815f022605cc0138aab056610541b140279542047c1318169154e009c0518795010a05dc56483b882d303fc00280fb124a27d47798155089a047c21b8263154e1e5401381e702d206941d48aa90ff61f34205826e82d3005c131892502aa11341a78181105a00ec02386f50c06012c119861100be0a7402e83a909b5057e7798aa10eb606ba0acc4ed0c02180c3b7803b08e21c3c11686f502b23bcc383851f15422aa43ad841705ed056655089f51de6098c0d181670cd208bc10c8085042207ac5d889a513362a9c07b812b025e2a7c2418322822f0e4c5508aa70ae2085c3f48ef31376034c0aa844d07e6045c779875b059e11345c989f507e619245c3863703ae26a44d0815902d6069c0b386690aba03f407c87010e2227b4515858682b30554226834f105a00ec37a819d128e1e6c17b8aa9124216f208bc1171de61d6c5538787059e11345c989f502d6068c0b38669043205642c88085045e07ac1a88bb105ee26944cd859882b33bcc2b8815502b205cc37a86fd0ece2d820acc5710c9e0aec77981550dea28d45054117905a045c779875b154e1e1c4dd82170fd20b3c2268b9313ea0334069815502be24842d6860902b21784301415f82be08642c88263154e3bcc0aa844d0432021411985ad15520bdc169879b06a20c640f581f109ae044c12085b3033226a44c9415f9de62ea401d8aa900a60554226820d023e1dbc11d81d709de057c0b9837082bf2aa45d482f700a60d441a985b10419045e15d860c800f2184555887b10e6025443c803507d221dc5b7845f07160e6c1cb800710ee00d41f983e90ede0a0432783ac800f3bcc1c58787124a05541f981691de60e2c3c38925154e055454b83af070a2aa40af8aa9154e3bcc0aa844d07e626844cd898f13ae27843dc8aa1170e01fc00382770e8a0ec40e18a15143611ac1e08ab90a1e170408b8780800f2a9c03f8aa9000e19442c281130a7e098c50a8a1b127215ac37c83c0800f2aa4452829f15ae069c01d823d0b4a0f041a4861d000d057e0af87b882d315c421e827906ae163c3b386090c1605a42b88b8b0e1e17241d64169970e05a2306cb9f0de917863b7803b069d16c6117810b03d516b655383490f9a2bac137459995520d242d745918c7a28a43f589ec8b0f02140f5455d92f2161a2a1c0fd01f206744f6894714561e6c02242cf855e0b3a241c79b05ed105e3cd8a8a86e327d477983711541105624983b888172cc419140278cd20834013834e8787249455580a306c60ee43cd82b303c6251a1b8c75b154e1e5449b41e98cd22a820f3caab093e0dc444b41af954e26fc0d741e5954e26fc27681af8f2a251c0f18a3c82d309bc554415f950209e4562411791b216d201ac8731de621e443d8877006a03340af8ef3006a084c17f842b1546045a0afca99152e1e1c551828902aa10f4553850915521f6c5408279022a26fc20a89b4822f0a24066802504b6098c55041158fb609e42cc40bf84ca2dd201acef3006a0bf417c8aa915362a9c4d086e6806b21cc779809510f221ec43b80bf10ee03644308aab10f621cc77988050a0215c404a8b6f124a045c22c89a1131e267c0af8a3d02d22a9c284868f0a0a00ec551815503ce0f0c7798861155621ec4398805012a21dc06c8501124a045c4d0898f133e057c51e8aa715460554347803b0e1e14241d48aa1022a1e6c17b81af0e9e071401a8ad50d121fa208acaa310e61d6c0aa870f154e21ec4308aab0a7611642b88b6f064615e40f2840b137610b421b81e90ede09143008b8d022907a62388917034a194411e81e916de18045c6837f02290f0e10882190d5e1dbc0d7847105ee0f0c55040bf872611143c38aa70fb6105c55387db1de614244dd8aa3089a2e4c4fa85790f36055417b87e90246120c01d87b5032e090405f81671541120e3f48ef313762a9c55187db01b21404109868f04f22a8409482410d11105e5548a9b13421b9a1e1cb8f0cd106be3b381ae83d31db43b287c483cf1fec0e98322835f2a8c0aa803b0ede17a40a887e904a6102c5bc41698dce2a9a0afcaa90dce2a9a08bc169035e249443b80d910f63bcc28085710426025443c8b6f135226544d3815f04f2) (q (ReplayFast.packedGroup 6 0x8fc0f845558ca2049c378454d8c2202c22a1c2631101039607880e502261d1a298c551053513fe551844d1051102e553840b0b65139e139877289c30fa427844d782861efa25ec4970386090a25ac2770e9209420d9c1b3101d128605d88851971069e5518aa1034e1a62241ca5d096909c63ea8b8083d307a455340bf818602fa08ec11d1545062635a8188837b06f444540dd84f209c206bc0dd1551010643980408157035c055411581ae0452238c43513b107fe0ff870a88d72a4c551444985f22b4203fc90f00fd100e0dc8b18867b100c19e442f8ece1852214c85f0f19109643088c6883328545b78a0e882f0bf440d414185f6050220ac71513990f3e512875887871db452b43bb87be2ac21d8c86308310ebe4318554870b1e1c27341298252394a1b8c0e301e229342404359954604fc416435193aa1a42197c5db04ee20c2195c9dd15890c865158a29151a228a18cc9dd16d100b618c802d05bd0c5e5d783da85e315342b141fd83fa2b0a174c0890aa62ed2172c4970746098c0fe42cd94520812162cb01154d0b063eb8aa6853b29643ba426f843605e2129ca21140508ee4ea8ab8844f0b7c14f807d00d21fa20f5c677128d075e3fb8210836b06640158a1c835f2aa41908acf0631034e27680d2833b235c48a8226806300c40c04195879e1ab20bac5810d59029e22882f91556029c55584cb093e088c27083db03e602045c7836d020a08041b181750f0e15d2053c169033a0be455581a502d20e9422480a7065e06520cec43712b506560d7836283230be45518aa70752295452587b116ba12f20bac32b059a0a420b5c175165105a61cd83970349058e3fe83490ff2058a0afc79b06b904a672a805b0e19045e1d4839281a722e445e8602818313b410885670c05028e0a18aa0804f1aa45148a14800f2a9c551802710ee001c5b788b9117a2a8406680d3019e0344779814d137e094c55482f90476028c0e286b513f60fcc3ed850916c213fc0af876f0c0213b45c683710b35028e43b8007004e22e445e80cd02d2028c3b7819103ad028e0b48ef3000e2a84439887710f621e4430802716de22e445e80d1019e094c55482f90476033471f88ad022e0304439802710ee21ec43c88611556001c45c88bd1542033462380c3108a30cc66682e502d23bcc1298aa905f20b6c31082670e622c1c06780d1137e38fc45687b113fa27dc5148f1f1a0e14c405180cd03d5028e09480a31d6e30cc623884505b618841338731160e02ec68a8ccd05ca344469586db0016189c16282e91de637b40a68e551cd238ac6a38b6115de346c43e8df90c62209422e8ab30c7e392c3238e6112b2065465c40c1833a0d4477980d1019a034c0618aa9033a2a046a3899b134a29dc5358c47108a30cc66682e505b618841338731160e05344df81b508a20be406680d3029a0a7413786010c0600ec11689350416142428280c1137623bc3708bb68183114419a816b04ae030440a815f04210a760cc834f0ca200ec49a868f041506d6298812916c22bbc0da8d1b1552114455582f90a7637b406680d3029a1ec4715803b14aa245c1a7806d06f60ea432881a303422d941ac87650bd20b040a68aab13761efc167829d09b50b0651984a1087e0c5c16041b58a4a13b40da82f086e306340be86f286a3281c78f423b8b0208ea178c1cb147d0b0648285b4853b079c106426f8c1613b430481cb0d010676779814d137e28540f58a9c822f009c439887710f621e44308aab000e2dbc55080c318660334623884505b618841338731160e02ec68a8ccd05ca344469586db04a637b4005862701a23bcc0a688ad1caa38fc3d88e691c56269c13c8cb91a8e0b04585887d05d237e4318882508ba2acc31f8e4b1cc22564173819d13fa28a478f8d070252005408b819516c2346a0cec2791de6269c0a68a9d1429065675b8ded155221146238c331c562bb440f8e331c8e397449484531d7e3b6432e82f10bce178c4298dd50ba905a64398ef304a637b4013887710f621e44308aab000e2dbc45c88bd1542030c61982db0c4202ec00580cd188e21141338731160e345431380d301a205344568e551c7e1ec47348e2b0ed21d740b481171d6e09bc6a38b611a361d3c694876f0eda1d9436d8a9d199a2c2c78f82e505d22a44577887d1bf218c4412845d156618fc72586471cc225644758659033a269c28e8a151972341c5108a1b15da375432a8de1157606547198e4705390676013887710f621e44308aab000e2dbc45c88bd15420334779814d04de2d843a7876f0f6203440698169022e086c07e80f904a62aa422882f9137e02543ed868f00760b64116834f081a0dec37a818d033a27b44a38a2b0f36244214ece5d12523afc76c82f084df21dc43d887910c22aac003802716de22e445e8aa104c6086c77982531552114417c80cd01a605343d88a8104f209141258767059622a45d8809513ca2e2c16c8a93069e10341bd83db171e24420b4c1011de6085c00a820b148605a40948279115204842d142538f5e001a11dc6ad0475009e5508263004d08ee3d78aa883d3082c52185010a12073427685d8804f3bcc55081e9004d07ae1ab81890b8e170421284ec83d3053456a40279542001c45e88b910e62dbc43d8877004e2a8c779814d0775009e779814d004e) (ReplayFast.packedGroup 6 0xa7c01d805f0ada15442fd8605077e1d4c48a86090c16243c025405f84162eb443b405d853e00ec02f8b3d0c0a182402e405f8bfe052402ec60b0fc228c435e404b957228c4102404988b20d52022c8db1ca900ce067803301a21604540805d10f221dc13c804513ba15f45534045847e16a4122824b0066034406180cd00ba2184555858110ee21e413c8a8107aa0934553857d08b2276c4ea804506fa1e1c1bd8227007604541f483fb08320124540874909e608244f287eb04221d8c0ce853c8093041c0448049167a094c14d87210c0901261298062808b00cc1f6803301a21604540823f048a092c025805d10ee21e413c824d154e15f422c8aa910c22aac43d847b00be085c3f480f300f214ec4a08aa315561294022836515420124092820d06da06940bf405f806603442c08a81047e0914125804b00ba21dc43c8279049a2a9c2be845915462aa44308aab10f60fa408a803b0f6a2a84024834f00d21fa4079807900fa14ec4a0829100be0692031c29b0e4217fa02fc49d122101762c083d5154e2a0427887370d7e1b045218a708097126c553402f822200ba024caa1003e006c540810d0cd20fac20e819900de10bc12140238106008c1004033954e00cc0248aa9019e03cc126824b01d22a8a024ca81154204441268aa108c62774122824b0066033c066806302f6030c011823f019600bc023804b00be01740e8804700920c1428b8aa1002a0c0c54a8651042e2a8c0a88a4f00e206a406e41d18c2613f20bdc7af12420a72031c2f901e60c3c188821715422a8c031829f00e2293c2e88651103100fe2ac829a80671ad4551823f0b52092c0198aab154e074401f824d01d21fa40008a81155209e40bd41d188220474044810682f71f344df89dd1369047643c869a81d307dc5504071952a1e0c527826c807f00cc555824b0b5208fc01f807101d21ca4550877313c6022414d8aa681d300cc5558071007e2a04126824b0b5208fc0618aa7020e0224042829b0e4e2a8408889bf03a204743c383530dc2177421a85170a12122c0bd80e9055a19a455140e98fd2085c10580e915450476038823f0b52092c1268033007e030c5538aab020e022414d8727154207440428245023a01c411f85a904960934019803f01862a9c555810701120a6c3938aa10e422a5432883ad0f062a8a08eca4d0fd20acc156866f09360e4c189811c83a32a040198aab10f60ce4278410793c62a82038caa7020e2a8c3a486a9007e2a040198aab049a16a411f80d101860a6c04485510ab201c45278aa3049609340e88aa080e30c9c52687e900e2000415982ad05aa1e5c3c3827906be19b45bf85170a122a840bd820b0d5a19a427989ad06ea08443f782a683a3074454a410795461d24354803f150200cc126824b0b522a9c55080c3053602241108749154e16a401f80c305361544126823f13ea2a8428b80cb020e1fa40008188844317643c3807103ef2a5452781d18f060742038c0d115560c9c52687e90f2e1442035c07100d6066a01fc03f137e2a9a0f2c9c90f8d06d61e587e8824b2a8c0d181e4807f04940688aa1150200cc555824d0496091411f81b50fd20c9c15982ad149a2a8c35689b108b2047455584a50222021401f81f6823b2a8c3348341023a07463288160836b2a54526865102c21e0c55141618d6a2342092caa1049a092c39786750e6e19cc55181250822082c00087e90f062e5c54a4125954619cc39b86750e5e2a840198aab049a092c122823f13c602240b0819b0ca2092c2d481250759058611f824b13c602140448669000a13b412585a9115204961f4869b0f061b72074c14f149e09b456c4033884a030c5508111149a03a406680d10066093412582450b5208fc25e8497044207b40448125154607443c183a305ca1fa40b0845913ba06d41588aa882c30ebc4308a810f6e24843d784b109ee233c0c58161057e1bc4396889111310ebe5548341833619a4158c2b10559049609285a4858306042eb8aa681d303a45508a510d3a1d24126824b075e23443288a950fd200040c440e99502092c11f8033092e2a8408881ed011212f43b380cd01a2030c12685a901d216a416040e98ae22184528834110c203a21a0c6f90ca22a541a086b511521bdc4798715124a08441c984df0de11be62b8876711a21bcc39387150e22084427784ed0256173a074c0ff01f6040452c80e88de31b0c55346e1865e2a9a160c85d058119f6434820b0aa61a6a1c3c509130900ce51388611502261a018c67d070e00cc01842c191f6246416088f48db72b9c55346b3924a15c41ab41098212057234cc56d0ece296435981828cc72484165457f8672198a227c02513810a16142844f0afd1a464308893155509f6554867b0d2a09f4408419b95460664567819a8cbb15c448c87670b4e1802324c1c31019187635a892684d3052c134461593ba1e92306c179000604a20eac1d5152917861f488e68bb71b7c1a445d5810e238a2e4ca290831171e4eb89e10e850d2e420834a8b432aa442085a0828b051422c846a87df1cf439b841882a7054c1f745bd93ba13da2dac76f0ae217ea2d8c9dd1355168e12785a28b4b0d040de45a38ede26da2cdca4d130e2d44506459984ca009412c459192522c3c72f458782fa251a2b5ca510ac72184578455d8496))))) (q (q (q (ReplayFast.packedGroup 6 0x33c068819913b6277422c810d0096092c526849909ba16a411f897903a201743cd809d012613643648947022607b4044818480bb2a8401989790332277422c810d00ba2bcc513405d819e0344335804b0496293419c8499048a08fc050805d03e61ec404c822312d20d8c328837b07360e5c0d48ad680c713b403181eb137e033406780d113ba137412682450b521ca4390872b09de2a8426089ad020e1f6c03484bb0fd201f402e40ef8ca203ba0facacd154d07ae27680c30096092c2d4823f053619b404485cd0a1e07b410886850141018e066824b0b5208fc03c8b8f09b21fa401d80671482018a0e8c6990ece15c40c1873b0e6e1ac452189ac835312b41244199819e03443358a4d0672126426e8033033225e4519896f02fa1ec43d7818f154e26fc550894709f21e6c02e419989da2a9c061804b0066092c2d4823f03320a6c04481ed0226028444d894283331ca4395857c831f0bf436d410d819e0344335804b0496293426e80cd01862a8c12682450b5208fc1068003031e1fa4011807d021a194415b8aa900a607440cc81a912d90436122824d1546033c068866b09ba2934001810d033206a40bd41d188b20d3c25c82908353012c24c80cd0186092c2d4823f0cee05fc044855b014207b20ccc72f0e6615f4553418f80061264033806903da02240bd89790cee13b40bf872105362a9a0bfc56712f213b4357814912462cd414d8aa682f704344b787af1552066c0d18aa0821b116401540ef8f4e25dc4b78459005501765538a81006626fc555804b0496033c068866b149a08fc050849903da022448684dd15520334061824d048a16a40868459024a05ec10680ef0f5a13043c7800500ba13b44bc858712d105ee11f80a10096092c5558499121a030c06680d1019e13743358071006626fc5518a4d03da0224554824d048a16a409281d1041a00ec002811501ca05fc4ea857712e62c84519872f0e5205ec0d4417f955205fc01d87210e4e1d4436384ef098a063c31b817d041625a42b6869b11722e2a0c7c94904a505fe14d81990fe613b40c7894b04a504362be8ae716421cbc39b87290536066430586090cee25bc519817d021905ee0be819881cb26b439b8279023902865558033049a09142d4811300ce034406780cd0fd20c9c011807900fa039424c84dd02fe028439487210ea21cac550807102162a9c4df857d0aee11640e8803b0d8e13143f0894914350286553804b1546030c0bd80671556034419380cf00461fa403c807d01ca13742d48033019a092c0bf8767155214ec24c80010226091411f89bf15420aa408581eb0e6e09e40d48699023a2aa404482e901420dec0d741eb80ce034406787e901ca13742d4876700022a044df8741135a1f6c1fd41d185be0a441a7837b122106be2568457049106a627684ef0cda0a6c095844281432aa45558499176a07c41af837b073608740d7833101420f6a0ccc29b0fe6182c30481ea82ff13f455340e582f6033403387e900fa01e400080cf00462aac06883271546093412285a9150203944dd81990e521c84393817f0a1626fc553417f9542042c54084191456044c2d48aa908aa2a9c538857d0fb605fc1bd82df00761b1c2dd811d12c21d1a0bfcaa908aa0e4c0bf829100760b5a0ccca810c3a2a0439b86730cea1382072ca81019a29340728615056e16f40c582bf0e5e0cac55340e59502019c0bd87e900fa01e400080cf00462aac0688327019a044c0618aa30066093412285a9155203941bd81990e5a1cdc35f86c107f62c9c550810b154e26fc5218505022a29c441b803b080a28ac488840c833305ec2d48245049a00cc55180c3019a019c55580d1064e033c01187e9000201e403e80e506f62a845268aab15022ec41ae808909e221e420c8925155201c4089810b02fe2a9c4df82a9033203e407e8185155a2ce4521419989da1aca0c2c45913aa0a44129803b00c505fe488830d06160d3a072ca8102260e4c3c38aa7137e0aa40bf84f1083221e413c80e5148623c2072ca1b00fe26fc540807114e226d452a89d50076094c34786c707d2039439087630c962dfc55c8915018105fe54086bf0d820fec5218aad022a116416c417b954e126a03ac651033501ae03581f500de01d40cd41518d7e2e6a0a4c60f122a1802086c7a7042213b402f82f0820f00ec22c829e81d3252c5a389468097012c35440dd8fae26fc4d640d38f4e034a065c6730a45012e06880cf009613745148a4d14d9012e02589bf154d017e45e88b90c01012e2d480330096030c540805f0e922a9c27e829b0aa2156402e89ad0afa290c27989350c7a254c154894704221fc45bf405d819a093412285a90e5e09e4590800108b21fa402e8069167a0a7c01d85fe81072aac0c282910922244202fc60b0c12017c514407194a61dac4ed82c880bf1af4553405d819a093412285a90c021814492803b044d012e019824d048a16a417e8083084e012c4fa89af08b203343f4821700d2017c3998a7314fa275402e8aa680bf109c17e89ad0cea0fa417e8aa7175a09e42b686d68097020c17e8033049a09142d4823f084e030c06687e900d2012c3998a7314fa2a9c573845913aa0172025c06900ce085c21380cb00960bf433a87931359012e55382fd0e9226fc57383510a2e26b422c89db0e5e) (q (ReplayFast.packedGroup 6 0x1d9c2b888d10dee254c02f80c301de2aa427684ef02921f04359804d1246063c59a80670ece25dc0b2817e80cf084409585d90f0e0e4c23f8a8080bf15c43b380928057033401580c300d213b404e824b0036294435a85a9047e2a0423f8aa700fe017c03387290ce619d414d83e90112029c4538a2b01621222033c5a90d6a092c00d8a51013a0334061802b00d213b40778aa90d662a0423f8aa700fe017c55080cf01a2093411f8449085e292c5d889030406019c0f9855d0402044c044800111e2047404c40b1840607c204ccb4d0bb9017e540857106ae248c3b381490132212c20c874100be286c3a28b35047625aa04ec02b0496006c52886b500d2093412285a9047e03bc55480d1019e033454080b10ece13b42e4809909de1acc55084490076132c56f8aa704022ea4072809c81df01a40668b32805729440158aa9049a09142d480cd0cc600ec5518615024e0d6c14f88bf154d039655088bf024902c62578902814f2a04473402b800a25dc3d3802b0496006c52886b5049a091411f80a7095e240a053caa11502029c22c8a8116d61724551882d154228ac26581a307b5029e5b585c912e228ac265865107b62a1c0cd402b8f4e25dc002824b14a21ad412682450b5208fc499896f0ca21bbc37286ed01422a8c22c829f005601645c586c7122a248c54089d50702094c55088e708322cac55388ab079e08c2050c10712dd024e32e891902da075a03ec7670ae2060a034c0690ae21d9c326837e80d7115414f406980d6028400d824d00d2274c55040698b52092c00d806b01a201f4067824d048a08fc3f4800100d21d24208818880d3024c33986bf00d1024e10d80931542029c55184ff0c26059c26b40a789fa2a9a050c97913ba13da04ec56303ca2aac1678bb107b5024e0008a8101261cdc33a82790cfa0fa408e8aab0ce22902049ca8115460244049844d117e2a9a049c00102ba2a8c093802b01262aac4308a27149a02ac2104093864e0b3c10f409185fa0bfc176407d8496006c0358aa3024e086c1268245047e1ecc22a819b00560a7c1888aa100fa29340498099013a0244321815d043e0c9c16787e8813b2a8c1268245024e066c550806b08aa0a7c188802b0f66086c00d824b047e01f4048815d064e1fa43cf82cf056a28a410f409995021cdc33986750901024e25789028123059c3df8aa70f9a022e5408a7080fb2aac0198a2701ea2a9a035caa700d62a84067808b1552086c00d8033049a092c122823f00fa26fc07e80f9059901f656f87e901e6000454088bf024a2a8c03e81270f6a0452045c06b154e033c5508033137e2a8c554821b01fa03e400d824d0496091411f8a81059a022c3f480f3012229345408aa312f2086c33a807d02f605145ca409194e226c43ed8459024a01f2045c1210d0d01ae55380331552006c126824b048a08fc06880cf011601ac550812515460be421689bf04360d641ad8167150200ec08182010002045452683fb0ac6079455582f7059e1e6c10f8a290d91022e554806b1542049455182f9137e086c08080fd01f22a0452682cd08062d54000807d022a1f6c284803b009a07d41a78aab064e06440538aa880fb000452683fb097607945558bb107b601be15782ac80d7114455140698c962d5a033c10503f9018e28481f480bb394c1b58e54809b00ec328891680971e54108401b819a006a023caa900472484389401b8d6a011c553890500ba006c03f80231502030c12585a9047e106450d89df011204740388371155a27540264023808e030c00d824b0b5208fc025802301422a9c5408071137e01fc48287d50fb60fec20c84e11436277c33980890aee01361298ab90e8a0a6a025c01b150216a44dd899f154e1f543ed83fb09e221e40d9404780362a040238a2b08321ad2023c01b1502011c39b86730cea1382023c24b047e012c553805d03da02244df804700362a04061824d0b5201344da832f149a01c44ea82530832285c39386bf07d214241df405d806626fc089839f0141013620f8a7a808f2a9c125823f0096006c54084eb014207cc3ea87db07f6138459f82250ece1df2011ca8110c2289c57b401b9546012c126824b048a08fc06880cf09ba008c00d801f008e1264550810b0cd22a9c0f984fd00de066c5544047847e09340258aa30046033c06880cd09ba030c12582450b522aac02e8047003e006c55084e5021619a416080890ab62a9c039867707ed011e00f801b00321ca43958aa109ca042c33489f50302142c0238aa9009a01ac048808a80bb086c07d860b0ece13bc01d812b00da173c22c84e50e521cac4fa89b08047008c5558a81139d00f628d820a8047030c025824b047e126419c8a4d0046005c00e8037121a013c01e808507b6019c05080b10ae21fa411987670762000403c86f30cf20d9c326864f0e4e1e1c3c981e88047033c068866b149a09341228023000a24cc077820c8047012c24c80c3019a033c068866b09ba00cc126824b048a16a411f810d0332017417e802306fa085c0338069154e07b4083808900c62a9c4df8a4d067225e403e89bf0a122a041f48bad01c901f60fa807d0f36251c0be89690f5a0394540407d86c60dbc540847701c9018e27684ef0e420a6a02ecaa70332277422c810d0672012c24c80c300c600cc4df80c3019a) (ReplayFast.packedGroup 6 0x1cb43978061154e1ccc195433585f20cd21d1ca810655022e3e6808a873f1e6c20542bd8a0e0842124c59d150609220d3c7d704dd018655383cf15022aa43a48a4d084a2aac3b58763168617a42fc85f70822126c030847f003607240c0839d071a08240d4810f057a082c29484f308b608440d383a30f4e0ee446b8468808328a402041ff9bbe0e7a096c12d03fd0ebe17c81748747213c4dc89d512fa17121cfc2c105a90e360968b7683ff04ac2ef410181f203f408081fe86831f241a0424990e609221c1c86114310dfe68382d886fb12ac2538ab686eb021c443436b8ce626b21b3c7490a610d960778d0700a90c0e1818aaa86bf24843bb435b8f5621dc14ec9210539092647f824886b30d643c78aa686b3038c3ef8aa8865b0cb4191c12b0645093e3b78767049d0d5e3b3859e86ab0504550434b95c6239446943418f1e17ca19fc90910d9088e37b82230de90cc64c08aa6865f1dec3ec431390ee212a166cb7306220b3216acb4105aa0c4627d8df4805f2a84131802e861f0534131825a861b2aac43784d2845b0be42288b9280671bdc1168b5280272aa400a801301e600ca185c257158e10f214ac29513e233340ae4305819a0a24127419b83362a8a16ccb25143e0ad423e82d886070e7433342ed988e211429642e98ba62ba2172c8f711e90a9e42a8813054d0b7e09f8b6085b7289c43088ba85b3346c42a429f9a4a2d220fbc1f713e233345a54135826a2aaa0fcc29f15fa07e465b41358f3228ec27a813484cf227c55342438486099a16ace1115650b3e7088ab4859b384431d42c99c1e2ad2160c87d1bf505b6433816c857f219c6fd42b59a7a2bba158cd291a810abe2508d128017128400540bb8176344a156c0bb1a290aa605d800a854f145429a429f8a2a344214ac2db0a5d091e16d862083ef091c29741b9838607da0bfc17f154506ce0d98aa28143289c050410983720422148c3ab0d650a3e51b854a83ab0f5c0ea428d90e61a4213ec2890b6906f61e481bc82471adc47840d781ae2a9a078c13d0245038e07180f0838f21bc0e3407194fa01c206cc7d5085102ae06c80aa84df246443a88f484db184449f424d8fa621c45d642498f9620ba122c8790b2d090e123862081df346c2ab80ee847f0fa442540e79502223a06dc0e701b507ce247823503e508ee58d827c8467098c1e2422793ba0a62091c12309c508965b38aa683270be41c64049851a1164551819315ea0122111caa30ede19445d942219722084210fc9890c1908764df8936841f021c451416587360e3a09cc13902ca1bda102c4c90a263ba2086c13f16c2006c44140e195461154093810d051e016407040f181e20fa44584203816e1eea0ffca29059a08445ad87a083fb1a743b3867a83f31cc455141f7838a1fb20f5c6c90529069655181a5028622920f2c49903b70f64244410d9546016422a810c83b32a2c52141d78fd60b320e8c7070f8a1faa0e5c8791095071e35d8ac08377128c13a839b099906ce02c840483531f942ee419b81c20a7a0ccc435022207b404486e0832304fc3dc418f930a2a9a0c6ca5116f902fe14480be830b04fc1c1403395520eac01941838faa2eb20c0c787039105fe0a1874a809727b40c6804b129505f61378128808b0114729417b87c2071a05ec39d017905b6318863309f637e20b3c3b1067d057616d852a828b15c44908606824320fc41e81ff090a17d208ac115154d046e553876905560452018ca5b006104561a48aeb0f0104365518127113903a63ca897701d1041e66a8b06820b0f243bc4103838a1ad412b40ef9a5234fa072caa91bd6150458840df85f2063a02fc4ed00bd02c635a8a14814328ac546835c813b19dc4b54099944e2bca049c113128d01fe3ca82a914c6044c4ef406b8cee08443ca8a3e80d32aa43e6868280cf147c1a5405f8e9200fa026c1db081500ce55482d31289006e00d80331556029c513403380362aac43040318ca2083c468402b80d62a8a00dc5a90d6a2944015804d00362aa40668245049a248402f866300762a8c3b385710aaa0a7c2268a8116e22a9a00dc0cd0d6a006c5288a81005616a43b38aa111a219440268069154e019c0198aa7137e1ad4125801b14a2033c3b3802b11a219442b886f7009a093411f879500fe1e5400281bb03b620ec0ec894b128e28ac08986d10b1607cc51e80f3006101fe20587db00fe1e544df8a510ece15c437b88d10fb62ec404986d3126d024e049811302e607b452183e901122162049c67f128e27f40f181cb08e901fe4258b3f07d1019e07784ed09de1acc01d80cf049a092c53387e901e60b4c5d488bf05bd00c6018822e809b294435a802b009a24643b388d10ca2093412285a9019a0b2c0838b4e80bf234432885a908b2041c06f82ca809b017c0158a510d6a093412285a9019a1d9c4688b3f0ca201343d3896b020e0b2c36381f913aa019c43b807f07d1013635a802b019a2a8c125801b14a2234432887670ae21bdc59f80c300be01a412682450b5208fc07784ed09de2aa41ab803b009a041c359819b014222e414f818f0f5a115c049811b021e146c5c2821102ca177a049ca510416165c26a8089150211fc5d884e115420e4c24481f1015e05a203fc115154d019e12980a680bf00ac52886b500d209142d48977019a))) (q (ReplayFast.packedGroup 6 0x29444f44027804e08ec550813f16c108ee11d82d1018628a4146884284771a8c0138aa10eae1dbc0fbcae501572aa40fb80ab07d1028e55489210145002637d8008843324ac5898366836321cc53f859a835b337c67081b1035606b41b4407584322054334807480cf019c11d8682840b299477586170c8224ac3238ebf06563b4c220400b840a002a083c10705290dd66f68af886db1d943b68ab885df0bbc75f418b83161bd2164c2c904e2150448e436986d20db455b42d1804e1922157ce3f055d0a7614382d083ef1ebc14e41079026041a030c1f7102601821b8c9210e4a10221b3c65b069d0d1e1438346867f1ea43bb42af8596391c32382af0cae25641438a6505a30b44775833e86ab191c4ac865714ca0d3e1438eeb068f0b8c19fc61704990bbe72e82ee8657114c32c432588a63b6218dc8eb0cb10bce4758ed885cb393473142cb9c961912157ce4b1cc50aa61548628851f0aa431342879e3e1862137cf1f0c3d093678f832484870224143400b86360abc4428cd502ba27c46878a6f161629245a08e4b1cc225644758ed71a4a287c6ef8df515fe38cc7238e5d12523afc7698eed0a062bec00586270c5e05b422e863f0c8e196c23282f307fa3d2a118c44715450756426826e8377121c195406780ce2aa2087c10f154d01063518040834f0dd45554147867e2aaa097c437037504261e6810881bb051c0ea40cb93ba189205cc7670b1e0512038c4350c26135a013c02701960ec455389bf1486018c0b34027804e01c401382fd04b62aac19c880480e3032c21987e6804f2a8412d8aab0cc2009a030c243160d009e061802704b6018434e85710ece19e40388339073a2a8459d890b0b4e0b2c5c580b880e301c455489dd124226bc4de84e8817302e412d8339073a032c34e8b3b072a2a1406f8aa706a211644ed80dd049a04bc33a85ab04f221d40d3891305c907f636487f4814f029c339867507d103965538dd501c9064e3b78600814716843914069955224841d340278d56009a019c8db0461009e0138033154e23e41a781348067009c1ff8aa8804f2aac013869d069e0102013c033004e01845538aa90f5e24844ee83a68067028c542834f00661d9c554892103262aa44908a590d3a01f446881fd12c201a4553419380921e12051c135154d00ce52c8a850d3a02e40c98967068e0be422883ab00b21c640518355154e0e840198345154205d44d2828e868f2aa40c983fe835f29640d785da8327096c5428aab073a064c55480b90d1a01844908346869f2eac12d432b832e0d3c328876f10390c8e52286ea82fb00640be42cb8b4e0b2a0a2c51f0c16051214fcd1b0aae0a7a188c63d16990b3e6ea8aa7155237ac2a08b4481cb377c072412f94ea04ba147c6e3154d037654280dc80bf163c07e805e84e30b2418882ce84df11ac22c857d154d097e69987111a61007600f801d065d006607b80f90661005e00b8019065d096e3548370804f293c01342459baa0b1429b82ce825f23f4147412b825e04ac2c141d39502142a0d3ca590ade1d0c11140338d3a15a4381803282cb12a4244410d825e0c8a030c4250b1e04345558aa702ca1a74030832b150a1f0c47f8119034d05960b28aa70d3a018452c86df035e2aa44ee87cd153d059655387490d3a018400d8a590dbe06bc19c8b3b03020e3410887490d3a018452c8a8102c209143a0864f04e2046413c83e90f1104360868aa080930124212412d807619440cb410f84b62d6c1dc40e391fe0602024c0e304be038c024859500c22a844ee853f14450126071825f1552038c3538aab00c2074c52c856f0dbe19e440e8651021e10cc55485950aa21d241d58a47025a1c1c3d38aa1013a0a24024410f94b201842b7881d0ca210cc2ca86a7042a2a9c3a48aa1027e043c5d581d506ce03cc2f581650f8226744cb874084bf28a4526887908c1074e0868aa081c7038c3548a29149a29b20d7ca590d29038e3548aa701c62aac137825f154e13f40308749035e074a12fc25f07460d6413c425f8b1e043a071c25f01c61aa212fc6a91452293453640e39556038c554826f04bd0e2e4928a4a84bf163c087caa7137e03a419c80610e92006c5d58181071a043c0868aa0821f296436f8b1c81c71aa41b88aa904be163c555833904de2a9c030874901c626fc00d8bab149a032c0c0838d0d2a1b7c5218211039a043c1f48a81114d0dc654085c884bf01843a481ae80bf03fc02f41d39502163c1ac81d2835f163c0d78a8106e2074e13c8740835f06545504165867229643a4858f1756006c0c0845f071a24941488071163e15c43d3867911821fec38281d30b661f744e187e081c701841e280610e92038c339858f0e822a02071caab04de2a8424a8339154e018401d8a4307162c542c78bab003604fc14081c902ca073c1cb825f035e038a1c5caa714862aac24a833904de2a84030803b0b1e14ec5d5801b027e0a0422f838b039e0ea41cd825f01c50f16540837104f2279211ec21701e5038e0388749027e2aac1e78a810e820d442238279047a11dc0718b1706e61e6c46a426f8d522a9c47f859d00c22a1419587d70f86046413743b9825e25d212dc12f15d5073e0e7825a856f1ebc4ee896f03160ada15ec7070579096e140801b04b50cae35286730f85065617c819480c3) (q (ReplayFast.packedGroup 6 0x14e3a789ff0d91012e0d18053032d002e20e8aa7137e2a8413181311542002c09f8aa280172a840058b611545002e61982471a0e0fdc6ea8d47054602ec550826314260f1c5378b0b02da211454e876f0466034406785931c7e0ce424c84c31d9610747348aa7137e346c1ad85711a4a2a8c6668aa91bda1cc413d828b05da0afc52482d901ae377c17782710596002c1318a13154e0d6c5548c33048e341c1fb8dd51a8e0a8c05d83c714de2c2c0b68ded14922a8c3988ccd05da0b641778e3f1bbe346c6928845057e035c13882cb0466034406784c31d960f8c1ea8ef31d6e10a43238e470cae0b9416e895914ca3bac26383151d7e24ac7298e5500b6153c14b88e511be38ac174400b891201fc00589091c5638cc72382e512b20b9c32b804b154e24247158b31121e15c40a4835b1bda2aa45518e3f067212642618ecb137e098c6ea8111097a0ef413a83af121a02bc044891b1de6120c0a984b7047208f407d8aa7137e34cc2a482ab08361c5c3d386d91572276c04e40fb8ba62b8c2f18b2316263bac26383151d82179c10d817880973adc5328eeb01f6044c07e804a822715c4526817912563afc18a84c71de6001c17c838b02dd002e6ea8d071542098c50983c7154e2a8c3988d47199a0bb416c8ddf1866091c05d8a6f16160d6c6f68a491a36349442282bf01ae09c454e828b04f62aa42b8876f0466164c71f83390932130c765841d1cd226fc244807f00162a9c55082330b262a741318a1306b6126419c84891866091c68383f71baa351c15180bb078e29bc585816d1bda29245518731199a0bb416c82ef1c7e377c68d8d25108a0afc06b827105960a2c13d841d1cd2044425e83bd06de044c5508aa70466164c1b784990672122452d89bf04c60664206860905f2107c5544113921a02bc0448ef3090612dc11c82211c6a391c10d842680173adc08784291c8e0b944ac8a651dd6002c7298e5502f22394025400b89863b2c61982471a0e0fdc6ea82a301760f1c5378b0b02da37b4524873105da0b641778ddf1a4a211415f80d704e20b2c73486470cae07b46ea8d07078e349442282bf01ae1cc46f68aa9188e39a46198335084a149c05781ef13320214089810b08e20cbc65c8e2b0442002a0f6c92b1de60d12098caab0f3224244308a27145e051c31a8089077a07b40f583b101ea01ac23682fd155204c40958a9702be04fc551415f84662a742c9876f0d8d03ee3c38aa7121215c407c80fb047a13bc35d8879021a090c0af423d954e03e407d87f709de2494086851b14961e3c11e820a85d3234c17582e8809725e4326804b0e9d10a66ea8e35054a32e2087c0f901f6043c277421b84361c4411b44279c7e130c76581790e7e2564173865712562c4c77584c7062a3b042f385e31c561e644308a2710c908866ea82a5197101fe13185710672126417e87d50fb60fcc3a783ad031a19443278abf14860fa403782f10486278c03f822103dd109617c853b09b60cd220fc9dd08de16b220ec49b154d103624c848914b608cc2c98263033210d4304842d0cee11644b588ef0f6219443378abe878f21146238c331a1e01845514345898e3afc18a433f954e1e543fd8582862b3b2c261877080970f9c4ff804a85bb391c172831505b90b561f9874e857f30cc62382ed054d053e15f82d4820b125c0a78104840b256457f8204837b005c09d891a823b248443b833e82131b0443c8a0c80cb2a04032811d0a1501c61e38109037a0d140384409879610243f4887b087a0d7c3b78827136d0dce09f862d0eb60bfc1b94409954e0f2c3f4843d01c61dbc2ba8817136d100e09f85ed04661dbc5b643718b1e0dc21adc92106b60f4c2b2858d0a42182430143d3949e1f344ee89210f5e13dc15b8571166e0d2441c85210a3e0fa410881e311950dce18084cf07a50dc63b38abc86b70d6c59b837083230644550416780fa028a09cc1390535036606c837302cd04f63cd840a821304f408443ff838612f41b7841487fb0be422f433d94fe0cf21fcc37909260dda1b7cb7f0d8609dc1fc415390f221620a7c479029e27241a287e902a505f600b817c82a329344f381510d820dba1fcc08907790dce48f8b3e823b163c33a827907f604721b7c91910e612ca168c7b9075603345d18800835737545538ded1552341c2f38e531caa016c1b788e50356234c1688ba6854b311c6f68aed054909d613a843b073627ba16eca651dd62c8c2bd40d79bda0ad43af80d684630acc3f4406d84c6061202ece531caa0174094837300da115c118400b85ba002a1fbc0bb051d0c7601d831c87db0be41f5c0cd0756117a1edc01b0b1e1ad42df8388854b30cc6838ae3003a005c55282a4874f30cc62383a6854b211415242ed98660bb21ebc8d314c10bbe41082cc840b26cc102400b801638d42f282ee879b084406085670b2623841fc411d8aa604721e2c499095e0ce453c43b987e61fb21d8caa70f9a1ef21d3c84505490d3e760832509860a72195cec1064a130c195834e874725641d0c92b068d0e564958394843f087c49543959626130c1b3421982f2200c10c43479d7e0c941b48347071b130c775429d86560a721b4c4c306350d56304829a8587098c161433d9cd20d52168c25f043d0a5632d833c851b15c455489210c9e10243e7874c8477) (ReplayFast.packedGroup 6 0x2a8200fc5930b1e1cd2004caa709362a847158dd5001630cc1238aa3199a041c156836515560ce402082f9152e0bb44228c4703f20a7c20886a314a228a450c8877015a351c48381ff1bbe001c2288aa702aa26fc1e785571a360aa4317816d08ba14ec73485711c7e06543aa8eb700123b2c1ad84c3020203a46f684ed1bea01f400f819f037600ec05a85930a02027429140b58ae21494302892512461dbc52583d100ea1fac340400982aa0be419c83d9100e10c421b837d03b612340048ab6815b09e421740a58f9a27ca03ec60d16ca1cfc102404180162a9c0528aa100fa010416f8aa2814b29c42088a430a450116553800b0822290c5558aa3027e01140448232808b04fc19c83c90afe021425584a70392093c5d18169124a04b43c2404180fa002c5148aa7137e1a8c528866510ee21e45518aa102ae0c142b8809d0b26098405a80a500fa2aac19c800b1452199443b88791546055c182809d01a2033c55383d50ca6010417e87db133a290c56d82170f6219bc3f440418ae2294435182610b2638ac6ea8d471866091c514866510ee21e414182ad06ca2c2c5508aa30e62333465c815d15fa241c0ff8d1b15da377c1628e33005e155c15482a302da117400980411cd225641738157154e0f3c4df8ef3053227cc1a8845913b637b4022803b02d6088c49983230dfe0742022cecb019e164c2b887311a8e2bb47348aab067238ac6ea8aa70702034c1e8804512d2194406e80f30a7638fc723892b16260a542f385e315c60ccc5b2811104ea2a7437d819f015902d60748a9d0ede0eb40b584ee814b01f404e859300162aac03e8a290cca21e45508aa302ae2a9c4df808501120fa408c8a43154e002c514866507d2142455183050ae2294435183cf137e2a743b782bb04fa1d3c27786c70e0a248c36c87e0813b2a8c0ab82331541022610b8a8b0fd21e6c1dd4085879603c43f4407d801610bc00586750ce61aa4514889480e32a9c6988d330a92046c38b87c480d719d43ed89ac80cb17942c8402f965e0b92009ce3f0595002e035807d1552002c0178aa300262a845558aa7137e1f344848a2700ca01c405a4081954e24243cc89bf0d8a1434205407d801600bc0098aa100d603845558861154e24243cc8a2708e60b840558089137e01f43ea87db0842098c45988b7077a1b2419484ed025617f203ecaab10c22a9c4848799144e02ac04489bf03d6098c1de406b95462a840178013095e2d8c1ef83e116a9004e005801300d62aaa009caa7137e002c540801300fa2aa43e681d317061a4c1b5867513c20204550853f154502063b3858f0bc2094c56e407d805e002c0098aa30d6a2a8403e8767027e163c0bd8aa7117e2a0424c89bf14a215c40c685550096021417e80f308920854040827903de1e3c04e8414810b002c0098767154e29442b8849b15020ce44df80a51542002c017801315462a9c45f89bf018e1ad4553849b0ece0eb409f858f067212ac253801b0109031e48183c90fb61d9c35a83ad1152126c2b88a510672006c1ed8ba313fa0fa414881730cfe13b2052ca7106d619d41f483da813b04343058604810b2e8c0e482d702d204b203ec53f154500c619f84ec8027002c01786b506722a9c4df8aa103ca296c0098aa90f9a00c4550853f154500c61b8858f0ae2248405c876700fa1c7430085c30b59004e1ec833903ca129c255812f0932112c17c8aa302f6050c018801304922a64212816901f5004e55182f90756056400988cd081e031c052809c80632a8c0a1858f14b61ad4468849b00621d9c03e818d04c6109402581a1045604b44cc81ef09de042c0428546816b2a9c555879910c207aa017c00b005e2aa43d789dd149a0adc4b78aa90f5e277455387cd137e2a042c78359040e2b1418c86730cea21e417888950cee0d24496832c80ff098c098406b954e01ac3ed80d880d72a9c4df81f50a120362017c00b0d6a2a9c5408aa3154204e43b3813f0ae2126c2c7826305b62aac19c8a4f137e006c0e780e30392150c0c688a902c22cfc1cd839700d604441ff81f3028a00ba035c06b05fa112406f810f0cea1ca44af83e900fe230c05a87950265051621c86fa82732a8c29f8aa080d71ad4454857109361d9c527858f00360f6c1c489fd124a2c9c1ab806a8263006c51c411393ba1ebc1a083e905e22b6a07dc27f036502be55489210ae21ebc46087670d6a05841cc818d15a60a3204ec09d1545012e0258aa281572aac4308146813b114402c817f0526069203fc609027100de0d18669082a021402780370a99014e521838680172a84005813f1545002e55389bf1542098c509809d15422a743b7823301a2033c2c982631426002c55389bf078a01fc59880ab00fe2a8411980cf001603441e28b0d12060ce454e876f0b26098c5098aa7137e2a8c0bd87e901e60f2c1dd8a4b0f36249459380530ae21fdc55389bf0422297c4fe8a6281572aa455187cd080626dc1a081450a420b5438e409d95561e644848861144e051c31a847301120ef404c80f503c60844276812b02bd01fe550841d001608cc06780d1078a2a743b7809d153a2c345538233019e03441e2890308262afc0008aa304f6129c25583390ede164c4df83cb00fe0eec212879b0af214241f983ad12ba25844a589f9053102760fb86b70155)))) (q (q (ReplayFast.packedGroup 6 0x34c05a833115fe38cc0178e4712b20b9c01f8593010a3b2c1ca82191caa000c30588ab0c02180c3b7803b00b9017e55487cd00bd00fe06986a3096a093c0c0803e80bf15c43518aa7013a034c05a80c680932a8c5508731199a351c6198539197100fe57281e8803f007c553849a803f017c00f403392b20d1a00fc01f154602741828aa9124215c43518a5114522a9c4df87cd1542029c01f8068803f2a9c551809d1a8e37542ab8c33048e346c15482a3199a041c15680ef161605b400486a3145226fc20c823b14a22544715800710f20c1422e8aa1188e0bb439888450ae207e44838ddf0112004c053801f015639a475b80091546351c6ea85571866091c68d82a90546333408382ad01de2c2c0b686a3047638ac22e8aa71452254443c8aa10e6202741828c47108a0bb40fc89070112004c3238ddf000e21ec528801f01c600f42c980491c7e00ca055c03d001602d401780c706620dd2053c0f901fa1c040c58680813b04fc5504089848e2a8c6668107055a03bc5858dd51bbe0b0468d82450a7232e2041ca4d14521a8c2b88a1110f60e4c49286010a4a1db43b2851b087e2d641f440619d6e38d40178e4712b20d1c4958ba500c9017e55182df154100fe01f86df0be201262ac86090dbe23a414d403d937e1fc40ec403386622a8c22a8aa71452254443d80e3019e164c43c8aa1027e0c142b889551c5626fc7348eb7018e01346f6823d1bea1dbc57f811f1c6618340178e470745007e7348eb7001225547158d471baa155c61982471a360aa41518aa3199a041c15680ef15421cc409f830505da2bf414f816d08ba241c0ff80130c8e377c52886a3003e156430486df0ede093c4468256803f2a9c00489551c56346c4df8eb71baa0cc42d68ded1bea2bfc719802f12b20d1c0328ae3108a311c6a38c330a7232e2005ceb71d96130c19e400980160024540400b9542002c16f8aa28017002400f800b154228240a680ac8017002c00f87391545002e5508571001229fc00f899b134a26445008a09140e27e40058aa7029a018401980a306720be429d803d0a1e182c02f801f029a012202fc1a912121e1c5258941124a16fc3bb85250ede1ec401d851f021a2a8c48b84050f36061c0cf8082807b01340ca8aa2803f2a8400f80cd04aa0a2455140339556157c48480330d8616e40c6876f153900ce2c98232803f007c09f8aa2803f2a9c0058009140e1a8400f80331346148c5214033801600244fc8a09140201840568571154e02ac19c8495137e281c3508a77079e01a4024803d0f0e2cc4482805f019e0224305823d0ede1d9412b843f04ee0a6c3368407073e0a8442b80328113011410840618dd21dbc54e4045954e1e543ce840a807b2a9c34b82110cee1e540e6878b0622253200fc01f019a09541448aa2803f007c09f8aa2803f002c0048a070d42007c7158845188e2a9c75b8a7f1cd23bcc6a38dd50aae30cc1238d1b05520a8c50480ad00c2002450480ad0ae2002c50386a1154e26fc50089f9008a09dc25a82570b261dbc0c688f30dbe1b34490821d0cfe27b4554878f09de022401e40458016002450386a1154e02ac19c80450f0e012404e89bf0f9a290c1ee80891551027605c8009141202b40058049140e1a842b88aa701560ce44df89f900be01a4067804d047a1dbc54e404580122824056800b140e1a8455389bf13f202740058009140e1a8400f8a7f154e26fc53b83cf140228244fc8593049e1d3c1d6818d0dbe0a842d68aa9014e2a8c22a8044813b08243f582110fea1e540ec40619d96130c05a8aa3199a02741e983310e6201844838d251bda0ab46ef82b1169218e452482cd029e37d40098aff0c8e38cc32b802f12b2299477584c7062a3afc0328ae30a7232e205cc55906a90136553868104221e5402640ad965a1d3a053caa7137e2bac1334069954e26fc55480c680bf2a9c598824f01c60e1455487f70e3901262c9823280470e6c13584be8013002c0118aa300be002455487af00922a9c4ee806880bf017c053800b154e0f642578b630155017e005802300122a9c35488a900bd029e553800b0012008c55487cd1452029c538405f94a22aa43e683cf0d52017c3b380b902ce08440c6819d0b8d00fe07b80ff0799008e55380091552002c55180ad004600fc080810501560ce42688a5b056d00fe06e8aa2804702b455180091552002c5538023106a1cd413b8593007e1f3406c40dd8f9a0a042d88157153a2a8201fc83b069213b401f40d995521ebc4ee85ae80472a8c0568009154e2aa43e68281014a16c44e381570b26095c13b81630045034e3518a4f16361dfa063c921154e0d2408a840b16621e5438e84ed0a3e180c2c985a2816b18242ac867b0ede093c1f28256815b02b455380091552002c2088571124229443e683cf023a082c4ee87130d3e0f0c1a640ad80122aa455189210b1a1484550827d0bd902ae555855f0155027655187311866091c666810715fa14fc176407d878e1ce455140418f9a089a00fcaa70f3226fc0ec8aa7121228ec3cc89bf0d8a1d840fe40098016002451688610ffd0026553849b00820be455583390a7601040048aa3003e2aac19c800b154e01f4142809d137e017c00d80e303ad027639a8835019e034426e822d013a25ec550409d891a059203ecaa3032a) (q (ReplayFast.packedGroup 6 0x15ac5558aa7137e2a8c1688c33048e341c1fb8dd51a8e0a8c05d8aa3199a041c02a8b0b02da00140e281b70ad638ac22e8d1b1a1e349442282ed188e0a9c15a81ff0026377c00d8e69154e2a8465c873115da2aec719802f12b20b9c0258041154d012e1528065038606dc52881c5141a001c2b58e2b155639a46668d1b1a8e02741a7401b800a070461982471a0e0fdc6ea8d47054602ec5518ccd020e0154585816d038a06dc0e1856b1c5611745288a0d10f2001c43b8419143628847348d1b1a1e3494553898b02aa311c1768845054e0ad40ff801b0096035c71980591cd200140e281b7038615ac7158dd51a8e30cc1238d0701762a8c666810700aa2c2c68d8d0f1a4a262c42282ed188e0a9c15a81ff154e294420c8a211436055400d804b01ae38cc017895907ee0a8c0b6845d002628340038aa10e6200d475b864700fe01941528cb880b33b2c26182af1d6e2a8449e83af0246258a025c921158a275c4f0882b0fc2007e4db85250b2616da00dcc33048e341c1fb8dd51a8e0a8c05d8aa3199a041c02a8b0b02da00140e281b7038615ac715845d1556346c6878d25131621141768c47054e0ad40ff80131bbe06fc0e080f314a21f1c29d8a0d000e2a9c4df8e69134226a41e18aa1197204bc3988aed157638cc017895905ce002400bc06500fe007c75b83731d95002600281bf038203cc0db8d1b1a8e341c6ea82a5074e046c03887870452045c5444005800a002412d8016800b2a9c0028aa9003613f400b401f89860202002c009002e1ad45518aa700362a044df806b0626072c528884b047e007c20c8b0904f202541b584590116112400283ab00b20a2420b8aa1033619442c2892f08ce049c46840058d6a2a045288bb115461d9c5508263027e001404488d1031a1944025822f010902260ea8316800b1d9c2c7800509da13bc148831c8037005c00d8aa700122a0c0a8407f9d7e0c94261829c80c737b471f85d301ae38cc02e401f954e2aac4848861003e1e64513830d00c501f672a81290c1a22bc5c4812480c726fc32f89570d7e22d452180630f21006e00b858f003501a65268a2710c2118200dc01b15522a9c00b8009006f29341a08a8102120c6200dc017001201fc1f68aa1002e01a43a482770ece294435a8aa308a2050c5408bb1003601f401b407f9556289c4308a4d08c100de1fe88a911a20634492829105ae04b41ab84ed000a00da034c01700d22a0430e407d80fe2a8a034caa100122a8c00b801b0e7a1cdc39783fd124a01fc18783ad04fa0c4c0e5816a80bf0cdc17b405d9c8e3adc030803315c605f4495405b8c5a06d201fcded15523754553839500be394c72a805b06960192016cded155237545538e47005e2564173805f125601947298e5500b60a5c46f88e5035a0bac1eb4017802e2a8200fcaab144e158200bcaa70936005c5518263027e095c14482df0ede017200bc01705be2a8a00bc01f1a0e01a403e8d1b1a4a098c0a6894f1a8e3754619824707ee0a8c05d8a6f161605b442280091546333415f82b51bbe0b041668dd51a8e0ad46ef82c3019e034417c81751d6e053455389bf04c6095c145825d129e1dbc2c984c31cd2026401f8ded01ae2aac71582711c6604bc009802f0c8e256418d80171556033c06882f902ea11442b88593029a098c4dd8689064e080421282d305ee01bc3cd802d124a0b5c1bd8b270fee079c33b8669012604b44cc823507cd00b624f8393005a0d4c09d81ee802f3b2c5328eeb04de0b8c1268503062a3afc032801715c6174c12f89890c1a27aa00bc01d002e246c0de849f010b26640f7810b131901a603482df154501b60328346806700bc019406980d203340368aa280d3375400f8d4700122a8c3988d07078e3334176837f1bbe346c0348c33048e02ec5378b0b058209c401f8e2b1c6600bc1fb82a302da0b340098e6912b20b9c131813f04ae1dbc77984c30b96164c04c80ab0012007c5538aa3027e098c12b876f0b96164c04c8ded1baa351c3988d07078e3334176837f1bbe211468d82bf00d230cc12380bb14de2c2c160827107ee0a8c0b682cd1de6130c734808501120122042caab1c5602140098e331d6e00bc323895906360a1c171824d0c2e3bac1798ebf00ca38fc723892b1ca6395402d829711be23944698b5e81573b2c02f8065054a32e204ece3f00a7178c0d5403f954e00fc4848861144e259c0e383b90d6e014a04ccaa70ae226fc3d789dd0f9a2af421180c680d3375468383c705da0dfc6ef8845188e2a9c6198abb0a6632e202ecaa715520d044db852107e61d3c2b88aa9154e1f34490825100d2164c3574049954e21843cc805d0fb60122044ca2710c22a9c484826301e2071c31587ed10a21adc3f48a430002063c28483f281032564173805f96260d9a02ecaa710c2289c3cc83b90faa01265538a270ec2026407a8080803f007c00481b0803f2a8c00f82df154100fe43b8182803f2a9c551809d060a26fc02f80090d4628a45288a111c7e37546a38aa31866091c6668107013a0c1442282ed188e07e44838ddf047638ac68d801f0a6e012200fcaa3154e0274004887910ee2a843aa8135003e008c4df8d471baa30cc1238ccd020e0ab414782a301de2c2c0b6845d060a21141768c4703f2241c0ff80130ae2001c43d86a31cd2) (ReplayFast.packedGroup 6 0x2a9c3f5817919722bb41628e33005e25641d08e3f1c8d007e0038005038a006a00bc0170386001200dca7f0b91005e5518aa1154e001c00281c1036e28a40e28843149e14744d289a70a46293c228857110ee0fa428082130d1e14141d7803b0d7a1c0c1114007800a001c0e18017155200dc5534017836e07040df824b0386071407988a90ae229445538a81137e212c0e583130f8e11140c480e3124a0a442e08030800f00140e18a51038a001c439800994fe2832003c00715462a9c00b8aa30012064200bc19106b62aa2004c00715522a9c3e689bf002e00140e18a7714d637546a38c33048e341c05d8aa3199a041c02a8b0b1bd629241fb82a302da15045b983411cd206dc68d8d0f1a4a29440e28c4705da21142b88921054e0ad407282c90026006c5518007154e2aa400281b7124215c43e6801714ee29ac52881c51de6113455085450e2600ec004401b95421cc400f8aa9154e1f344df8005038a289c50d8e2b1c6600bc00d8eb71276102c41f8121107a0db40c6401b92b20b9c5138e2b1a36006a00fc1b910c221e47158e33005e007c75b83730a8a1c4c065812102d61bd200fc95905ce21847158d1b003732e4576822500d900260908222800f00140198017000a070c0df81c101e639a461982471a0e0fdc6ea8d47054602ec5518ccd020e0154585816d036e346c6878d25038a0fac62382ed108a0a9c15a8ddf05820b340038ef31542002406b82710026008c5518005036e2a8409f81c5003e006c02d83cb0b6e00941d682130c9e0fa200dcd471866091c68380bb154633340838055161600140db8d1b1a1e34940df81c101e6070c1f5884505da311c15382b51baa377c160800901ae09c400f88611c5638cc01783f7054605b416680131cd2256417380071de6006a011cecb0986259c7158e33005e002c0118e3f005e25641738aa3027e391c0168395007e0a2c22b8e531caa174c0928297154900ce5558861144e06e200fcc33048e341c1fb8dd51a8e0a8c05d8aa3199a041c02a8b0b02da00140db8d1b1a1e34940df81c101e6070c1f5884505da311c15382b51bbe0b04166800901ae09c4009800715421cc47798e690372289c7158e33005e25641738cb9054a01941958e3f00a5006e75b80d71c6638fc03180331c8e097c10f4009800a06fc0e080f307d6071455383411242007c55387cd1546333400281c31baa351c0db8d1b1a0e30cc12381071a1e34940df81c101e60fac42282ed188e0a9c15a8ddf0176015458582c107ee0a8c0b682cd000e2a8409f87311de626fc73481c508aa32e457682451576004c01a81bf038203cc553805b0796006c00440359d6e01243238e2b1c6600d471f8eb714a2346c03080331c8e29a4495898900f900d649085710801007e1e98b370c12140429285210225006e02b8024801303cc1f58408800f30cc1238d0707ee37546a382a301762a8c666810700aa2c2c0b68005036e346c6878d25037e070407981c307d621141768c47054e0ad46ef82c1059a39a40e28aa10e62002406b82710026001c76584c312ce38ac719802f12b20b9c32b8cb9000a07140e189671c56130c76581bf038203cc1f58845188e39a40db8d1b1a8e375461982a500ca2c4c775826f05c609342818315013a3b02003cc33048e341c1fb8dd51a8e0a8c05d8aa3199a041c02a8b0b02da00140db8d1b1a1e34940df81c101e6070c1f5884505da311c15382b51bbe0b04166800901ae09c40098aa10e6239a401a8eb7009210a43238e2b005e256400d800719720a94036401b9cd2351c61982471a0e02ec5518ccd020e01545858005036e346c6878d25037e070407981c307d621141768c47054e0ad46ea8ddf0582002406b827115421cc401a8429005e25640248e2b07ee0a8c0b682cd00263adc323812f02aa32e415280651d7e0c941b4838d04de0b8c12685030036164c1fe861b1c7e0ea41d283f50bc63b9c0d585ee80372a8401a8eb71cd200140e181b7009238ac6a38d1b037e0704079801707d62a8c39880091baa21146838c33199a0bb462382a7048e041c6878d2501ae10a465c82a500ca02ec02a8b0b056a377c1608271005e256475f8325071a0fdc151816d059a004c323836904de0b8c12685030372286c6f6845102aa15c45538a7714d629440e2801b048203444dd87e9023e0494193806f02522a942618ee70bde179c183865516ca1d943a74009802e269c00281c5154e0d04373804115462a84398812f002e269461982471a0e0fdc6ea8d47054602ec666810700aa2c2c0b68005036e346c6878d25037e070407981c307d621141768c47054e0ad46ef82c1059a2a9c4df8a7714d639a401a8eb7009238ac0ff80130c8e32e45768abb1c6600bc4ac801f10f6001c29d800900d9007e5518155154e26fc0db8b03038a06e450d801f0e9e1dbc3b2830b078204f402f401f954605540df81c101e60fac55389bf003d01061e98b370a02044a00fc9210ae22944022835f09da209c00f401b87fa16dc2df4017954e006c5548041000a07140e1856b1c56006c5288a0d000e351c61982471a0e02ec5518ccd020e015458582cf000a06dc68d8d0f1a4a262c42282ed188e0a9c15a80e51c6600bc1fb8dd5054605b422e80131cd2256417381c3154232e43988aed044a005a00dc005038a))) (q (ReplayFast.packedGroup 6 0x44005800f14a2289c00d4013809a2a8c002800f003a030c02581550032113c5cc89a5008e0082004caa30012001c002880b15410026002800904ca2a8c0aa82890406040c528803c80130134004400b800a071435a8044801300140008aab0012201419d804702b6004c0058aa280272a8c00280b7001e0062004c005000202dc007826514a2007c2158251038a00240028aab000202dc0098301017e2a8a007c00f10c22aaa007c00f10c20002007c005002a030c43d8873001e004c5518005004a2a9c061826514a202bc2e5401590e60014061889280270014008801505fe2222003c0070025007e00380268033001c00c4009800e002200ec00701cd006e0038a10802f06dc001401380d200060008aa0800724040024001800e000400e8005155629fc5408805018629dc53586cb162a2a8c16f813f0b6e2e64019818c8003007400180051556021c1ce81771456030c13980170002010c0178041005a00c4050802500ee004a001caa7083200d400280c3038a0c7c09f8aa28003000409f8aa28003001402780c315560e74553803104e6021c00e8aa300022a8c0028aab010e0e7402480c3154e007c4df8017006209cc00e80a900a2000c0028aab010e013c1ce8aa301860074029871e8007009400d805514560c8401780a1151e01cc0f78201007e19a4106879b012601ec001802900460a040fd40238ae6025c528803701362e341fc400182ee0d8c20c805500ee071401a8001002a0e440c289250056008a02ac025000a030c1398419006a061420c86bb000a030c0158419000a00dc43f86b910ee290c280820b14e204643634035937e01ac39b84c107f5008e00280c304e610640e28571004600d412c858d0325014e00080c304e6024417a80771552028420c83ef038a04dc0c282590ede00ac56e404f89362a9a00fc031000a007400f403195462a9c4df800502820294554401d800a0074551803104260fcc0a0811d155100c643d804f003a07145558031000a21fc1908326806300145408031108e052c193401d95562a9c027800510f629440138a0d142228ac00e833b066e0c9c3e88269087a1dbc5518a51000a002c0a08aa90ae206343a7835f0f9a26dc46281711046028a027c0c30009013624d8aa68033294400c402f951a00ba024c265127d009e5408026808f00140248047009a07144248aa2809b0d0c43d83371556294442d404b8e3616da024c34310f6039a023c0c3000901160ad89c0802f005c002404180e62dea01fc0b301b500f65138a810705003e0078011060202f201bc76f0ece166201aca5107e62852019caa715521f34090804680632a044e0402f82ee027c050402d838607145288a0c80372aac24f81f1018a0d8200cca0d004e2e62003c01b0032001a015c26504d9006e002864915450066002801703860994555833909320e7404385d500360d84027809f041a006449f804315410066002801704ca2aac2ea81c309320ce41ce808706c2013c00d809f041a03b43088019005a0014015865d0c922a8a016c005002e2aac19c801b06120fc403c839d0932021c1b0809f018600ac59d838f005a0edc16382b8805b0ecc06a88a10f462a8a00cc005002e099455585d50386126419c839d010e0d84027801b013e083407580ed00062c1406280c30056240c00c849b154d006659d838f155203241d983b504720de41bb84930e22006411b402b954614fc550402794a22e72011ca510161007e00b8aab0606139c1598024803b005c0df820e80372aac1ce81a68033296c25782b6802f009c551401390e621ec38f400b95021ee2003c861144e2a044734005800a06dc553800b15521f3400383cf124200140e28a510ae227743898067035e20fc28c85590c1216243b2876d0119002e00281c300162554003400b8016070c002400b8016096c003400b800a070c5508005036e001400582fb05ea0092005ce2b1a8e375461982471546333408382ad051e0a8c1b28b0b02da11745558007000a071400d83eb108a0bb462381f9120e07fc0098ddf1452254443d800b03c2077c0df80170f0e0604118835c802f38fc0028007038a006c55583eb0ae228a44a8887910ee21ec5288aa7137e04fc00580191d960d6c0698ded1bea007c00380d314a200140e28017003639a409f8ef31c562a9c2c982410fd605e439f895905ce0e547238e3315fe007403a8330803f16dc1d6818d0c9e1b3c0f44019800a07040df800703ba0714553868b00b60804185805705761b5436783be80172a84002800b05f60bd4012400b800a06dc7158d471baa30cc1238aa3199a041c156828f05461cc400f8aab07d60bb457e8a6f161605b422e813f000e28a455389bf000a071468d890712a229442b88877014e002c2c985010c7a38fc33f8023154e001c00b8a2912a221ec0718e691d6e375471581ff0026191c6ef89bf1de603dc00c85ad1bda37d457f8e3319722bb402e4023857a1c1c311400b9c56351c6ea8c33048e2a8c6668107055a0a3c1518aab07d60bb457e8a6f161605b422e8007120e07fc0098aa71452005c00281c5137e29442b880a712a221ec6ef8d1b0822172473483cf1de6008c0c08a4b007a38fc1208925005a05e4026873f01fe205400580c10ca200ec015402d954e24143c3860b0105008e75b8647000e) (q (ReplayFast.packedGroup 1 0x1c00b400180120004528800f0006289c00d40038d6a07140018aa28013001400980090186012c180800b15560e740478785007600e4550400b801a) (ReplayFast.packedGroup 0 0x1546001400086ab0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40080000000805000a000000004000000084010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40080000000805000a000000004000000084010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40080000000805000a000000004000000084010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 91, 122, 157, 159, 172, 174, 183, 215, 226, 229, 231, 235, 243] 0x808a40080000000805000a000000004000000084010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
