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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c093844d051d063645f818d11890cc652886f0865b07fc31c866b0c610ca60db8258864f1eb445f4325918e2d8c462431b949a218445f430f93ca0c360ca8aa2860f1c64179430590622d8441a4303942a2dc450842f3908220ec0fb40e9919e03a2178c343068a0792074c8d303ed039e07380e903d10bbe4198aa885db0cec19b81e485d70d0419f81e485d33d747b642938526365a173c2931b290b961498d9285c70a4c6c842df8526363a10ec21d194d0b6e10e8ca485af087465142d1843a3282165c21d193d08fe11f8c98859308fc64b42c7847e3252162c23f19250b0e11f8c9084db09b463d42c184da31e215fc26d18ed0af61368c74857709b463942b9801631aa15bc27118310ac61388c16855709c460a42a984e2304a153c22b17ed09361268be6854b09345f2426184c22f6213bc26117ad089e5e48277044e2eea151c277176d0a8654e82d681172a64045405d953a017214fca4d053b1ebc4b2429b949a283214cc79512ee251a14bcdab0f6236b2149cd8b00023632148c6ff0e021c0c38281f710a6215c55c428f83222a8a143c683165e1a0213fcbef17e202262b08089155509b663781ff18e108fe6468c8f0ca108f663e8aeb18fd08a66548cab0447055c551421d9936082c64e421998ba316c5718c3281bb0374623400b8016315c623821b001609bc1388c570432302460c8c2b001609c41158c570432316461f8c411866309c60b827f180d086e60e8ae1183d08666238bff15ae3002005c287043a09c460d826f181a09b45fe824d17da08fc10d8223045208f410c800b1ed63da45be400b80162e2a10cc219173108f611e8ba2845308a45d8422384462f0210dc21b17a108fe11f8bde843b09c4137822b049a09846178c31183e30646048c0b18022fe45f38bd9051e089c10e8bb917762ed45d480fb174d0a3e5e485ef17890a1e138826f0456310c6228c3304fa30ac60c8c0b04ff2fdc5f78ad317e109f66198c1d15b6307a13bc277174a07e45d34277843a2ea2138cc0f040e3042137c22b04da2fea115c26f04e208ac113821d17962f345e28bb917762ed45d480f9174d09c61308bda84df09345f4426d84da098411f8bdc84db09345f5426197a6000c5ea424d97c207f45f1423f843608ac5e7421b8446086c5df42238452088c5d74229847a08a45d0423d847a08fc7b48f6716f508fe0058b88847b08645cb422b8436089c5de421b8446086c5d642238452088c5cf4229845208ac7b38f6516f108ae0058b86845308645ca4227843608745d5421b8446086c5ce42238446089c7b28f6316ed089e0058b84844708645c9421d84362e6c10e82231ec23d7c5b9422380162e0210ec219171d086e10d821d1ec63d845ba421d80162e0a10dcb9104332a745c6400b95322dfa004c009165a002a10bc0091656002a10ac0091652002a109c009164e002a106c009163e002a003c009161e002a002c0051592001a105c005158e001a103c005158a001a001c0051586001a000c0011582000a0ffc001157e000a0fec001157a000a0fcc0011576000a0fbca9f15362ad20f4ca9d15322aca0f3ca9b153e2ac20f2ca99153a2aba0f1c00b152e00220edca6700150766532800a83a7298c00541d194c2002a0e6c9e70015072e3e2800683931f0c00341b58f82001a0d9c7bf000d06a63de8006833b1eec003418f8f72001a0c6c7b7000d062e3da800683131ecc00341878f0a000a0c2c77f0005060e3bd800283031994003417f8cc6001a0bec661000d05ee32f800682f3197400341778cb6001a0b9c659000d05c632b800682db195400341698ca6001a0b2c62f0005058e315800282c318a4001415f8c4a000a0acc587000d05262c28006828b160c003413b8b02001a09cc57f000d04de2be8006826b15ec00341338aee001a098c575000d04be2a38002825b1504001412b8a7a001a094c53b000d049629c8006823b14dc003411b8a66001a08cc531000d045e2978006822b14b400341138a56001a086c4fd0005040627d800281ff13e400140fd89ee000a07dc4f1000503e6277800281ef001c276800481e3001c275800481df001c274800481db001c273800481d7001c272800481cb001c271800481c3000c270800081bf000c26f800081b3000c26e800081af000c26d800081ab000c26c80008197000c26b80008173130c00440af89820022056c4bf001102ae23180088153118400440a788be0022052c3c50011028e1df800881430bbc002409f85da001204ec2eb00090266172800481270b8c002409185560002047c2a70001020e152800080fb0a8400040798536002203bc299001101d614b800880e704dc002407182660012037c131000901b6097800480d704b4002406982560012033c0fd0001019607d800080c702bc002405f815a001202ac0ab000901460548004809b029c002404b814a0012024c0a10009011e04f8004808b01e4000403780e2001201ac06d000900ce0358004806301a4002402f80ca0012016c037000100ae0178000805300b4000402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e002801d000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x156436f44878b1a141c27f44858b1616340f344838f9a12064df89ae88f7210c5534475825607da231c41d0e360eba22fc89d1555107638e871f05e510065068b6d14290fa65268a0c826717fc09983c38c1607da0ddc1bb00f50e7e3ef87e303cd0e661f283e303c90e1e2188437156d0d9e428885b03ed04ce2ff81330bf50d6e44f8aaa86b312541e78488869f08840f4434b8c42188c55c432992f225d44b9897703ee187430f8ab8864b3b7c4bd8ee085bb26fc3ea89ac851b1a4c3478ab8825b1a4434b8ab881c72a8c554845d08a2101418c8191013200fe03581e8807b21fc1ad403b8fa6079a01ac59111e900ce3878709157100a647288df03ed009e5778196804b1c4c55c401b804e0094071803d154e00ec01a8033007e000c014802b03f2006c4e383b7025a0e1a0c3c7d5100104b65518481030e0c941ac847705ba0a340968328864b120420b816d15460fa41b38aa707320c941d0431d863a2aa21a3cce519f5089669882251a65006e55389c71546038c01a802b004a0d2c1a78033007a00a40138025007600fc0fc802b006a038c1a58187003615c416e401b807e009c015803b154e038c1cc8033007a00a401281f9006a0d2c0c3834707420f0c3b7875f04a21af400d434f95520c841ac831d08b21ec4212432995462a9c1cc840108362a9c1cc827b08f60ca410b839f069e10740f3439f955611a42c887cb14da2a3c4f9839e880311cc1e281850f920d3c55584691236164453f88f4873f246c47a42dd95460b740b6841b06ce0ee4146847685bb1d343af825305121dbc16e43678c9a105c23a4329954e290452583af0f9a200a187c64d06cd061e5518329061e05b420b83e906520c3c20b816d154e0e641d08187073e04b420e81e687d32aa4190831d08b21ec44b5439f88b62484200434b804e0094071802b007600d401f80030052118c240874d0ebe094412986bd0ede006a1a4c5650ded0b762dd85b3083e2cd4302401b804e009407180350006007401581f90022003422d857107d2117c48c839f071211a416e834900360d2a240caa707320c941d04463954e0e6419483a1064b101c526845b064a2cf4098846311910c965268325118624843d8832088ff293443b87ad08fb232459e88c288c710f40fb43a7914e2aaa0c3c9dd08c506165538185030e20020b0c14502721752071caa7138e058401e8029004e00fc00181f901c60e9a23dc60d0d121de223bcaa303362bc41864475949e0efe4b48b6112d90e9e4928a510ae20efc3af825104a607143b786f70de205c432783bb074d0efe2b88a5115460efc0b6841b07721bd414686bd049d0efe55183bf051a11021dfc571124a0e9c528887707760f140b186f0874f29440c688c5117e07dc0ac86f70f5a0f120b1c163074d038e0b086b5007a1d34019803f000600a401281f914a224942c787670ae211cc37886510336038c300860903ee06341df83ba88e705b420d86f888e318ec31843ed9e2a084c78b43298e9a1d7c194829f960e09420b0c02700522a8c0128033061e05845518281053d0586554847115462a9c0198029004a0fb4577816088e30a04220446f85020f02206c7af149a1032187caa3024e0a040cd429f83360c3c328829e876f1d341db446b94222d5c50b4469871a2c6c1c444679c4a38ea22fc45f07d1119674d820d1d39114e79b84528847108c55344638f5625aa230c41702da25aa22fc33114a2245c5af86f707120e340b8887b1636230c0748aaa88bb2aa4228831c87d30fa422dc87310f60e221fbc3f71e81114e1fb8f3e88131024555444992ea25cc55c4443954e06cc0e487fe8883094c581824e887f1d342c785d8887b2a9c0c4818b0ffd10e6527864d0de606044b84425949e19344b24423903a204c401441f8b6616ec30041778cfe05dc33e441d8cd618cc33e44078276101a20dc17d02f219ea203c40703ed100652684008833162c2a5441782fe05ec33d44159552114418f440f922223fc1c54387870e0f0c1db83a0881b0eec45f4407954e101c0da87fe864b2934192818d027607da205caa3061a101422c89c70fae29fc4d9440986c22c441b1440782760e12202caa308a20c32201cedf082e3b82200c7af117d0ffe553880116ca1ffa1fcc8e115710fde79d82151e790fa65288327118a06341f4416d82d205b433d43f38d821afc0f343bb90f20eea1f8c5b70b8e18021f7ca77152905865518161032d0fb6551830d02c3114422c89c7150205821f5c5fb168217f21f4c3c506621bdc0b883e782b207da1e2c6bb0d6e079a1e1c74d0b1e175a0b0c66f1361057e0b0815f0df50f060e7824e870f23fc1c343bf8cd20e9e0af867c868f0e641d3874d068d0eee43b81e68337066c55143b98df62d5437943b78ebe0ed60e18250876305140bc81f6875f20f441f8ab8869f0d3c55343a784a61d7c1d0c5d7168217521cfc32106b20a863d882a08733244447f838c86531d7c1944395829207da1c3c90912222aac19c838a870b06a40fb4383918e2dbc460437f839607da1bec799144e250a1b3ca4f0de10d6e43e81e686b32aa41908b1306390c861908aa886af0eac5544355851209621a8c6b506610d063a6866f06810d1e1a3838d0b1e24442eb434f8f920d363c68800868f23fc2ce85d68683144c4e3867c867f)) (q (ReplayFast.packedGroup 6 0x38522cac2d11bcd0a4e6ab82928b13356414945879a5e350a2c2cd2d1a85160e6978d448b03340c68b400b801633ca2bfc00b19e115f662582ba844f15f41138c248afb308461c42b79e8a0ada16dcf43056d0b267a28f4885833d0c7a440bb8176336a13fc0bb19b1002e05d800b19b9093613f8cc0817715f416082db059202ec1268c888afb09fc662457b84fe330a15bcf47056d0fde79c83f6897b3ca425e45799e4e12f2279cf2509e515de79184f287db3bfc1f645759dfa0fb2265cefb0995158677c84ca85cf3bdc173455d9dea0b9a260c5571d550b9674582e485c73a2417144659d0e11942608e9488cb119475145578aaa155c74084c11d21155e2328e9e8aab39ac2a7ce570a9739042a4ce2d0a8f386c2a2ce0509bf37bc262c2971bb10b466d382d0858f369416342c59b460b12261cd9f05790a5e16f84c3098a367414b8dae898b13146de44c38986372a149cd6b05250aa66b382a8854b359415244c99ac20a8a16fc54305be13246af84df1ae513262648d808a8735242a0cd350a7f347c29ecd090a7733e429ccce30597333c161c22919750aee6308276845312fc11482cb0586320462f82ba845308a465644bf989212ee6108c34832b2ed40ca42e99766065215bc2e9056e12ec7a942b7856e3d6a174c2e9097e12ec7a844bf856e3d621f6c3ed1e2612fc78443ed87da3c72265c4cb1e2212fc78344cb87da3c6a173c2e71e1e12fc78242e787da3c62172c2e509823a62172c4651d4d0b8e17184c11d2d0b8e2328ea485af0b5c2608e9285af119475042d185a20b5c14b8db685af13146e242d18986374a163c2c705a20a5c6da42d1898a370a163c4c31ba10b1616282c7052e36ca163c4c51b810b162618dce857b0af416282971b610b162628dbe857b130c6e6429385260af426f8d7a857b13246c442a985ce0aa426f8d78855313246c342a585ca0a9426f8d76854b13246c242a385c60a8c26f8d74854713246c1427f84fe0b5c05d8c85058d09fe1148cb084ef09dc16882c5057a320a13bc229195d0656154819504fe0a9413b82a30995121e188839f03ce148424343578fae1f743e68357071106ee0fe80950375040e0ff81510242040a03fc263022207ca03dc1fd00fe01ea29bc92511ce0e3a083c1ff079a041c081447183f2121a1a5c1ff08e10ca64b9897506960ca21f7c1ff029e048c081400980120fba29ac1fd08311356227800907521352299c5d91672177a298c25115f60952058c2070161001e003877886bb0d74555452f80021e1a109c21313e114b610a8a68899b20b45544217842e1332295c2070b1114a64508aaa812f15cc54e8096855b00041564527800614fa106c20d125514764048aa68a33201c5534305860a2aa228ac837155114064188aa889ff07fc081435f86be2aaa1b0c36115550d961b28aaa86c70d8c555403983f200e20cbc1971545064e0c98aa289fb07fc31844fb8ffe2a9a278c801154d0c8e10b8a8e8633201455342bf86462aa2155c319155109860048a94843707f42a540bb857e02ec6328c5b0c22317205dc4f10556311c10d82ab188e13c405d826118723084154819504fe0a9413b84cb05462ecc5658bb4843730cc61b821b04c102ee60e80bb183d13e672980291ca910fe289843e8117022404544f787a6079227ac00909a9132e2658bc685570aac62744bd897a3cc2279c4bd1e5d13c61558c5084ff09fc5f94195832a300a277c9d5136113b64018aa689d7033c0e0819089d307c457681f489cf3c2c4ef8f0c832307f419d819089cb34c43838d3289c7394c46a8e5489c334c43868d3287230bb41ce839089bf35c43b78d6e89bb34fc6988d331615136e70088431c0513661c48ad90725135e4e084928333066455144d3944a287c55c44d1872e0e941c944cf829a098c12b43ad8ae20cc218fc451028610b218bc7db0a162002188c66b0ce2079a0ebc26904a107560eb81d503c90ae61d583ad056315c42fd42a7829a094213ecaa7023604a43ff427186de2354555426f863e2aa2136c6730cea079a11fc1f909fd08f618b8311071108ae55387cd137e202210ec64d0e021bd206ece01066a380a005c23d099e087411f824d191609b415882a7001608ac137827118d6316c6368c1d04fa037460f8c5d0b5e2fc206ecbf71816037460f8c5d0bc6300206ecc19180e305c6168c3f01ba314a153c2a7184e0ae410c8c3a85630ae410c82b1187e31540058c6c899f08a465a423d9992331c2678cb70479133e1268c8705920b6c160c2291965093616084cf0556315412682b11881133e63482ab189e311c6338c5d15ca316a155c24d187a30ec13e8261844e308a126c227054e30a2113c2ab099e134412682610996089a268c27f17e9133e0ca8c048997132c5e185251789132e5548aa3178a016c5e144c99afa001c6bf44c59b7200146dd44c39b8e2a9c2618dc705fa3722261caa90fa23722260ce8d124a3a3a25fcaa71e06274c78044bd9e5a28ac79544bb9e9a085c7a742b79eaa00247ab42b1854e30b415b819504de3022153c2b1097609fc15344bb832a301a08fc11f033e06620cacbff0ae630020c8c08100f501ae551819100d6065225cca290d462852259c7030e020bca258c2b306b912760e481f6893729ac4e289ac892726c45b489ac891f) (q (ReplayFast.packedGroup 6 0x28622d2c72112d916862d085a503cd198e0da818b11810cb60f3864f0659010602080388bfb045c09285fc81f7198c55340f981f603e42fd41158c0204542fd4751954e07dc2fb8795039214723a7ca5114211d2e305850f0ca62cdc2ec46698aca19a23a3c60d0c1e2ae23a2cb39074d1026044855f08111d0e0fb851f0265013e30485650c01006e00d804f007115ae226842c8a6b15ac29a473f954e03cc4df86570e3d1cee3ab851307411ce64d38a0c8e6b0554399c28908811cc628989c7062205da397c2b30e511cb6276819d09e11cae5518057154611540938153051d1ca616982ac8e4f06d40c588c2856b0ad44a189bf154d1c964888aa68e4715c41f54721831e2592245c48b09111ace55382f30d6607da38fcaa705e607dc3ca851c8e3b293c312471b865607a238cc4af09111c562178ab68d8f0a04363471394a21c362b888be8057099401544039dd63bb42018ecb1da500ae061802b0a622a8a384c08709b11c1e7698ee6835f337c0d78ce0894334c43888d328693333426242778942085a113c2f309660d2210cc227043209da37dcddf1be91bbe66f868d19c1069e66f81a719c11a6e34d8aa88adb15b40f346ed91a6159c46246bf9d7e3b4a339c2c105b518ce6838d0e89b304440f643bd8512094a1d9c3110c650e8e69887151a6505c637b81710de10a564e389ac81eb0e9c09d835a81e71e644df865e805700ac0798a5101861a2455383a3073a2aac0e181bf0382284405184d9124a0eac2b88697118a1b14449851881e700ac0db80c30d120e745558a51037e070405184d9124a15c436d83c081470bec17a81e4805700ac551402d837e07040f2402b94a21afc00180c3038628441328a2b037e07043398aab0cc20e74043838b06ba0d8403e80a303ca00b4015844101b60a2c144827b15c6017c07983b3077a0a5407a45018a3e1402339caa9154e210433946df9b321e6c6cd46dd8ad223140ac86f68d7f2aa406186ed036e070c5288a11124a2aa436e86df14a21b6c35f46df955628ac36d808706c200a436f46ed871e06dc49086dc826b232409a88be8dcb1e644a646df919223143d1856903ed1b76528839d15561b6c35f46338c6613f236dca510ae20eb40b886f68d9b1bfc36646258e021892369c52106091b4627e81e68d9b1c1455c46cb9c963982364c2890d8f0554127414180ae050216ac2d505591b1608d81130bf91afe35f83c181d22312141c28307811b0e55482f303ee1e8c28a46bf967e15a433246bd873a0e2a359c79506311aae18889ac8d4f055455146a58756136234dc7af13ba145234cc27103d11a5e08c81290bf91a4638181f68d1f0a2c55b4689871e2c541c546839a1e3492339caa70a2219ca33cc9c709d919ce4e384ed16b20c621cac571118a06341ca86008cd31c0c37b422b954e0bcc0fb87950455199e38185690ded199607481f70f462322313caa70a1e13b43138129166e1772331c795109e0c62330c0c3073a0e3a32fc94302f6252a32ec24f15ee095232dc51109da04ac33f45058a0a08fa32cc605167a17fa32bcaa7137e1e6432ac4f1023a1472329c50f0c161772325c9bf040918d630485670c0118c621a831e8c5f2aac3cc8a3b06b518b6553851313a213c2315c56d04351116222842c8c53242428986288763182c1d846298abe1d5c2eb4627825204742ec42098c1215642ed42058bca17da060c20504120a3a05ec0bd01820792312c64d0df1155e179870f0aad188e284823e8c430a0412d461f8cda19a40f3400782920564003461d8a1608fa30dc1050c33048c27f46178cd20d2a30ac55b0c12176a309c1f705e61e9428a45f7929625243ca864303ed17be4a481b3128517b63c7852e8bd719bc3a045e78aca1c0c37d8b490ded17964bb897903ed009e5518027061913de1e884f68283010406081410071178e15982ac8bc3048427f45d387c20f7c0f245d1833e068c0f445cf810e0d722e6c3d70b97125424444d78cde135a1d1c3a312162aaa2bec2ff060207922abc3af0e120bca2aac7a90a5d153e4288aa685cf3b8c173454b9d763b522a4cebb1d9d0b5e7568e8305ad151e72c8e6c8a8b38bc72445439c5e390a2a0ce071c3914fe6ed8df08993376c6fb44c38992130a29ecd371a9512ee25d8d208a77342c69045399a16349a165c2cb19f508a61148cd689bf32f466b44c784523342262ccbd19a1130626084c50aae3aba260c4c11d79131626282d70aaa3a12262c2df0a9e39ba16fc2df0a96396a16fc2bd0a92391215ec2bd0a8e38c215ec2a30a8a387a151c29709be382214bc297098a37ca14bc29705460af416f8da0852f0a5c6ee42a3898e0a8c2a18d62898f12fc2a08d4c897f12f429f8d38897b12ec29e8d22897712ec29d8d0c89770b2c29c8cfc85970b0c1658ce6858708a41618cd284530aec1148cbe876724941d9441990f215440fe86af0ada1062030c29500c10de626383788473131c11c408d898e0232113c2270af909de1138c4b04ee12fc63142bb844e0aec25d8c4c87db0fb425e45758aea12f22bcc3ed0af117162ba85788b873b7477845bf9db63bc22ddcedd1ddd16e676d8eee8b6f3ad476445b59d6a3b1a2d9ce7905c916c67278e668b5f394473245ad9c9e39922d5ce251c7916a66fe8e128b4f37fc70945979bfe) (ReplayFast.packedGroup 6 0x52649283c50d6a071445986bb04a21d7c13189c10622141c33f8177117621cc1c58725033a13b409581f70ad20e0c09d8148917724943894149829217523e9c8770fa6249438947d39de6109c3e988b10faa2a9a45bc6e70dd51f4e1c987d3154d1bae5aa842512ca25bc3758977116b0f0c30248b384ca030c12848b18e4a2a9c3c7862c90a304dc42847f58ab618242ee4791944e17943ce87f50c821e42457c3db07ba1e82453cee7099522964908722914707cc56a81f4914302140f4489f819a1cd244ec31108e1226e698822f1a65225e555836315aa0d9244ac25115ba095a3f4c59b0622141c3f4876f0a0624641ca89c102ed161e51385b68b07161c2c18d311a6634a45858d1a912728a44a147c58fd226b209bc5d9026e175a2dbca0f16aa285a1f7c10907dd0b9609481190c050b1617285b6854b0a94162427f84fe33b205dc0bb19dd16de3e285b685a31f1476242c7858e1b7c1688de891230b1c6f24853858e378a171ce7705c51e86067885288b3116455146138c262aa2071c7f701c5190e07586428f171e843c5488f838a1112446c265005a09523e0c26501860554310472f85ea0cdc39745cf955612942e7415182a21f02435c3cb0e5d0ad615982b48aab21dc2aa461b827a186a18bc317154d0bde17b886a8193038406447d390fa1f4a30cc3dd0c31010605f804089bf15ec26f488b949a285a444c9c70e59221e3cc89bf09e12216492839305f2248455448838d122aa2440c25f070d21d6287851890e3218452687be90db07e40f3486b87b61ca2434ce7505c500e602b803890cf099c12e8ab690c72a9c4e3851309e121764308a2d10b71a8c3a7485990c229444624855865a0344344485381a20792428c72d03ed212e1d483929093030c06d46438bca190c4a248478c7a13f2422c76f0cb9073e0e787188fff1a8c3ff45cd8192079a2dac3d507ae0792196c5cb0b9a0f540f240c981b2035434f832c818b031406481e48b671e6431643338b6616d2197c32f06662ada1bac37509c62aaa024c05b1545011e023804903e11dae75b854b1dda15e41fb876b08a615dc26583251dcd1f1e72e84658f8e39c4232484383622ada41bccdf025a338241accdf0362338202ac05100c607c2025c04b00aa07c2419c5db165e17721bace5306ea3952199ce010666380a3c5c78b0a5d0cbe7018e01065e1f6655484db154d11ee7008b191c050cce23d83331551151e2a382d6888f2adc22381a5061900ee3ec803a90032a8c0aa8800853b277414e4147828e052c0f247d18c8a27044a142fd85fa2aa43e88aa69063144c3af867c814302840f4482f83da01340f9482d9a3613946928d3a8f0f144c3c3481f819e15f208fc11f15450d3e10f834e903b0ce424c8488903719044a1481981861eda407c11502e20e52405c56f0d760cc2404cd311a66138438b8ab88e2b10cc38a44dd9a82137468d8d24900f17944b6480589420e8c0fb40b582e21bdc1f388c2816702cc05a81e490071f14761480188a20a3a30cc1510c311ffe5288a188f371e6c55347fb8ece1bc23fbcaa91546014c228831d006e10123faca270fe725145a2894a8fdf1eb429747ed820a09cc0f647d38fa617b23f5c9c713691d464df87508fcb02141b047e1949a1f761dd8a188f970e7419e86888cab147432a81b503ed11165278a0c885f10bc22243c38c120f0a2ffc5ff1676180a038c1ed00e207c2292c645138219f202dc05b0a4a2aa23b8c5930bb51d1617686bc8cdb168c33685210c3901d603c8075061915d6482890f157114a655587450a51139e273857489831dc475482e9032a1b7c2608ece8b671dc42d942d79d521dc416b42e789ce0b9a2aec4e70ab911963b884648af70ba42bd44c38dbe130a162c6df05890b1e36f82c68b2b1b7c2ca427f85d209fa126c2e9049908a60ca82e9045102ee17480ba857b065436f82e9057a390a14bc2e90dbe065414b44bb85d2065425d44bd85d2065425e42a3832a0ba436f82a31c39131e0ca82e9098d12fe0ca82e9097e352a165c2e9032a0b2a161c2e9032a0b0a15dc2e9032a0aea10cc2e9032a08622c0c00b0b01171627385c487db139c1f6457989ce15e2265c4e70995158627385608b6f3aa42db45b59d5216d2171c77105c50b963b88e7b05c91f1e7548eb08f8b3aa47594323921e0c8a3e1c14f02a607920adc15b02ba07923e0c44d02460a3a3dfca2714211a163428b450cfd1ef669882331a651eee54085308f731ad45288a0c8f6f099429847b5828e075a3d9cc5d0c22316a3cfcc1d0b26307a3cec5e512911e4e0aa828104ad1e463cb81f68f13141c3c3c7570cf91d6e76f875b1dc11e160ca82e9199a0b2a3c1ca7f142d140e28d8503047d1e065518281024e0662384c4a50e111dfe6f68e110efb37d43bdcdd51bbd1de67068dd50a7d1dde1fb857708a61daa3bac6f3169e1bc2355c9c70d551ae638185650de91ac635886b90ee7030c13285308aff1f344d7450b937e26ca005c2e90afe1dcc66585170a16002a3b9c27f0015145e0d38cb685d331f43238c7e832b2a9c0ca851705d11b7e36f8aa68ee339fc3928e7c8ed73d2c15b450b849a02ea0cecaa70a160c5c0ce84ec8ed305343b1c44b08591d8606186bc8083052c020475b931626240fb475382aa055c4d64721949e)))) (q (q (ReplayFast.packedGroup 6 0x380470180dd0e350e963768664870300140fb434f83e607bc3af80890bad0cfe3af83298ede095a193c01500220bc218ec15708dd0c6e70083671c050c2632784fc85c31a8c39042d990f62832167caa30502055419f42a18fea2cbc30a429f9aba1d7c6ad40bb8176333466a426988b22774554423b8b32188a0b2ca2b144e0d82097c12f02ca079a0fac76f08821d9a0eac2cf055906964a28b5b129102c62cf85a303cd012e0d281a1156d011e0f4834f010a012c02a8047016105f60aa825a824b07542da84fe8157030c134829f04a502461d580a308d102360db862081171d9c2c7860081071dbc14086f680cf2a043b3858f0bd50196540826d0ece01862c78740801321dc1934007800e00243ea8aa680bb23641fc4009800e22c400387ad1de60024030859300ba21ec213838d124a1c4a030c5910013001c3d6805d10f6001c297800908f21ad45aa80651de610a435a80070012109c457844111621dbc0308735154501960328ef31546227c2978571024a25944b4899b125a16da032c1a908fd0186391805b92320116492838c8013017443d8009000e17b45534009800e01843d88049000e3bcc21384210f560aaa003c3c503f2017443d809108f22d54779808d008a07941ee80cd0b2615c400389a5133e03fc04585b70f4e2884092896d02921db44918008800f1aec35b8ef30852108402e8311011a02441e281f9008a079403389c107ba121c5548593010621ec5aa84270a060674551805b011e20040cb87b10ede1c4c23e8923122a001c0468ef30852108402e86bb062202441e281f9008a0794033887b084e020c35181c5033a023c3d88713122a248c35b84870b26019423c899b13aa16dc5158a21143602ac55c4007936a25bc53585e512ea11240968755000d05262b8810d0652112448a85fe824b193437388b4821b1d94306860481572aa455185070eaa08fc02d831d055620040cb8099047604b441785d10d0902360418ef3084e116c35a8ef30852071412882630ebe110404183c516aa1aec21380ab0d6a3bcc21481c504a2098c3af83c504ca141c35d8311138205dc342808300ba11e45aa8427144e1e0c234838d0e4a16342998137024a07dc074808c81572aac4648468811b1e5c294408380ba0e0435d8311078a017435a81c516aa1adc7798429088209443b7875f04c6141c5518ef30e6a1b1c242892510f615c40c68601078618343078ef30c9a05dc1dc89bb138a263c38780091571018649288770f5a1c4a02ec05d00c21eb41e240618b1a01743d88ef30d76109c21081f5116e15c40fc80d700ba3bcc21486b5038a1aec4928061019e22bc27b87a71546052412b84cf0ebe27041888507010605dc07f817c8107249403088b700ba3bcc35a88af0f5e2aa455183a507521e9c0fc80cf09ee0dec2b880d70f6210a40e28b550d76109c21089c10622141c28184710a4609bc04184cf0ede0a0402786010bca07dc3268641100e0ee44a489d513b61c3c086408395461ad40e288b3011a1d7c11d8177100210141e18067015614cc2ef87a110ce2aac0448083093e0d72046c2570f261dbc02781f70c9a190404683b883eb023c0ce87db154d067606b889c82fb0f0c2ff414996aa3bcc3b78281009e045430085e503ee193440383b9131e27544ed81790e1e2524086ca210e8d02360be828680c322dc2b8805d0f623bcc21486b5038a109c210844104a21dbc3af82630e46013c07c811501fa03fc2918521138209bc0bb81f70a9e062418c405d9de610a4213888500ba0f441e987a100c2043202ec885011a0434046805d110a0f147798b55084e108406688af0b26022c04781490dce25944d0847082933bcc2108427110a0f1402e808d019a023c2c988af01161bac4d08623154d043645b87e8811f148c29082aa811b22141e28ef308522d542138925033a020c1ed8061019a164c1bd857107060c6c44b88e50116023c373896512d22684046408f822a00a42f2864d12d1023628185e481172d54779899f11761b9c4b24061878a1ad435d86b7088205243b7839f021a03fc15c8aa880bb22140478ef3084e0f140ce805d0b36164c1c4405d878a023c0ce87d301323bcc21486b50d4607144598421116e1fa406788af0f420a84032806705b20b84046806100ba1dbc11d88cd0a46146c0cb8037011607145aa86a31de6081c41785e5145625bc4b4898f0c9a252c0fb8795154d022e0f4807303e607d456a808a80bb07e40cc828f006e0c24291805c910b21dc77987131232221445887d5154d233677988bb0dd626843118aa68fd30f1477984290d6a07145aa86bb084e1104128838908b61d7c13187e8916f3bcc35a80cd0e6a2a8a3e9cef308521ad40e28b550d76109c3e983c5033a23343e98ef3019a22bc2c983c503f22d5435d86b71de6109c2108311090e0c742918471133e22dc4b248cd888209441c4845b0ebe098c464c7e90e6a2a8a463c5230a420c7245dcef3133e03fc375419d878a1ad45aa86bb0d6e3bcc214819d073e267c08680ff15520ae43b786e7088222bc4b2419d924a0f14779842916aa1aec21384210292033445785930f42019c2b88713070627ec0ce88bb0ede04542f2896f12d2263c3268385129522ee779842108522a8c147831100b611c20cec04f0c121dbc2ff8523051d) (q (ReplayFast.packedGroup 6 0x2c62b8892101f202c2470c2190989234670788cc916f38fc2a1469d8d3a109a45ac13f13111a866ea85888b33341c68785391169098652b82608b1313244a088e709b637b429f44539dce114a0c8cd07097a14f445b81908a6b1664773410584c604144a2412586861ca2009c0150026049206fc0df019614d2033c74d00cd0fbe3e7858d0d410f361e681bf07dd0b1e2c482c685270a4c16345958b1216521fbc2930b290b261fb82c885830fdc16045ab91a216aa46ac8d11c7123364688e3684ff09fc47040bb81762382154cd5505511f0667588d48e5f2334555466d92262aaa0cec0cb0339190e077864282870f1c0a184350ad518be0db87c08aef15442bb41298c5e2aaa08dc11b02510f2e1e5872e82a31f3c336412f82a22a8a080c101025d1fee19c839d0d11025604a8090859b15c43fd42ad859a0ab20ddc0810375130e32787ac897f264c2324191897e130a04ac0950321264e72e89919c7e391a4c6c64f07591a7e327869f0de916461318590873f2aa43d7839e93171dbc4c4c2630386095a27fc39d05da1a22099c3c309fe04ca26cc49709b126161a38538806b29fc3eb8919006915767758ee705d315842ae82e891cf3834473475994d6270c3ac832293030f0c24285dc8dc7119477586739d7e158476983ed1dce0fdc33944f38fae29fc285445387da15741fb84f30592114c15b45a585461b8c37085a4843b2cec10e497d8106095a4bdc20b07a11dc63af87708f4b25dc3d2896e92cf0b4476b423f8d3e08fa4acc51f0bfd255e6fa894084b700b412d48b5916a089469d495583860f841ef894492a3354c154494f9dbe25ec77040a1806e02824a4cce911a925163d082509283382c47349359c66391a499c1ef15ce07c2497c3471a2124b61a3853a9193159446446738ce624ae2ae892989e6114a390c7210a81249e723891f9c16239c719432b9c020cac70147798ef2239a466ca27119924763cc8620800b1f4c0028804916b344468d882d1a4a22d248dca2714310a966a782a4897730cc62387b309751cce0668732922f143c27649138f32289c07a49119dbe25ec770423f8c9e211a058c0b103ce148411f441d8cde1faa0fdc1fb03350c1e20e8306921b150c485c53f0a811e363c687ee873f0e7c2664535878a14d2483c9210ae218021edcecb1d820b7c76983da911f070c44744c18982114c17384f28a2b293c28a4903943a2842286c50d0c1614ca3f5c7cd0fd5019e35a80669203144c4e38176874b24841d243db9dda0f6a47ec7a708f91b2606686c891f709ec12e82568507033414148f9838a1ad4131825091ef0564179462f8abe18ba47ac75f0f2523ce068802c91e306dc3c942e987da13cc17448a7937e1f344da4105838e04123bccded1bc237d43bc4261924609823a1c04f0e851dde7758ed3114e1dda1dfc0eb01de0efa477c5530a6923363cc835a919303c407783c30c0a2cd402747d39a6208cc69944ff967a18121dfc5e512de0efc3d2864d03ed041608284fe8f5b296414e479f840e07da3cbc0e911511dae3518a4f1421122e46681f684f312a4245425f84be09e412b45159192079a177caa905de2cd428a46df84be09ec12b46a18a42188a2bbc6a10a690f6e26585790aee0ba61fb84530ce50b7e7658ed307b50b5e2bb8452853f1f4c3b541958f5a1e7c3cb829f05ae1b7c0ca82e905be39b23c2c7970f3e1e12260c7ad0f3e1e5c14f84c08a831eb42a045ab8f5a16aa233c7ad08cd08a63cf8228857b1eb43cf8797053e0af225dc79f0f2e12ea25ec79f0f2e12f2263c79f098d12fe3cf8797097d0b0e3cf82c284331e7c10c43478f2e0d1a2c0c7970b01002e3cb800b1a0634621fbc7d307ed114e3e9845291cf1eb471048e18f2e340246ac79719fd23463d68e22919f09b44da462f921218ba466caa90f4a184c59a82ee9193193c4b244cd9552248429084cc88c71ebc4b7430788c60c1c1d748bb87162b7c1c94691875603341c442a38e021a4214bc7970f5a1e7c14b854108f60a8a3bbc7d30af21dda45bc2251a3522d669e8d070a7522c644283f8913b270433789ac910b289c0438aaa90cb18f444942cb8f2e1e7c26383470a2e0b2a282c51b0a09174e2e984888feb26fc4d647e98222101223dcdeb08f637b23e9cf3314b63cd23d6ce170f5a385c4328e188f5b2aac19e8e188bb734ac26e427d8bb62cc42ef4129954e09f40948b670a3108ce119822f03d11e5e67a81c519ed16667698e5d0b311e0e4018ed68e8325dc4a547218a7e14f629e84c28e1f150c2a346ed92ee1fca081c10902051bae554845105f20aaa373c8ff0e4a0e4a15dc79f057519964298df888bf2aac484855f08bd18ce3ea87db03cd18864df894a85771ecc15d4615924a15c41c145ed92d62d8c4b645eb8c8e04444a145d784c6070c153459f854a34ec6a7459b838622522ccc4651d7d16460db825680a30d7402883648a9f2aac2af854e854b0a7c15244c3853e130a154c29f0551162614f858885270a7c1494297853e0a5a151c29f0545153e5558a2d06b514be4e98aa68a5327744d945238502093a248c491042d11fe0d285ef030207da22cc049051d10a651688611421109e2c787490e81108669f84dd09ca18ca202c4a503d90fe65158a2903d90f7666f869519c10f6e1928ee687a3) (ReplayFast.packedGroup 6 0x8b424f81f0870725fc3a3413b84760fbc02488011551043607188731de6018443b887904de2a8c5b7887b0f5a25944b48aa9131e27544ed82f90d2215c42d18767047614240d98505009204ea071c8731de62a8c0aa806101aa21dc43c826f10c22aac5b7887b03b6038c43b887b10e62dbc4308aab10f209bc03081db01aa254c086839d01861a241cf410d90ee21ec4398b6f10c22aac43c826f00c2076c4a9864d1de62a8c06a8131073d038e3d68965155209a44c789d513b60be434887610ae2121428485050c4601240d9813b0bd217e4071810d0c29038e55482f915460554373845d0bb2038c3af818104ae06dc37a413b95520be455181550dfa060409d81d90bc106ce3b78281066104c6284865102aa035417c8451090a1414311804908b208c409881b30392072c28c86150dcd04c61e181f7139a04c437385dc83b73bcc551815501aa25a44b786510c9a09a44c789d513b6277455482f90d221d842b884850a121414311804908b208c4041813b0dce231c39689810262150209dc9250c2a273430081db03ee18342ba872c821b15c44bc81cb0bca0f0c31a8231027501865b783bb0c9e25a4779887710f214544d083c509fa05ec43984c315520be44ed89d5131e09a41378861155621ec34887610ae207640308571154605540bd864f124a18540e583c3011613742c9853f02b2020c220406196de21dc43c826f0776193c7798515131e25a443d887313aa276c2618aa905f226841e284fd02f61a444308aab0ec215c40ec845d15460554134838900c215c445581cb09b901864ba851513aa276c2618aa90c9e25a477982f913420f1427e817b0ae207645518155131e266c1378383122a04342b88aa3078a17e41988060821b04cc086876f15720f6a2f0c45d01c516a606187ca88bb21340d9851c81c72a8c22e80e3040e15060fb8367122d14fe0bd89310ca913761e1808b0c06012409d81f70a1e0b94276413b9546056409d86f504fa030447a41d98dce103c492861501a6072c0ec83c30aea1d94300406185023bcc0aa83c500c2144c1ed84f10e8e1e6c47884410bbe1d7c069853287b70184289872d0786110406985130eba1762137cef30fb6267c28a409d89f202742bd80bb04de345417c8691188e1d843d98aa3199a30cc1658d111a5613744a888911bf2383c4668e4b1cc2002c2c182c70b52119c2d68e6910d20b142b88ecb0f4e0f0c40281f71baa377c6fa89411c66391c72e846505a23b5c2e183db0a8e150c2a0853f0a7a14ec68382a306cb1564295419384622bd40c9405180a202841b2437f90360dfc4a542958cde0a522efca2b09322852299c5330bbe1764044872506b904260db814f021217824f8c1c3093201c24f7c17f02f60a1a449c8db11c62ae215ec78f0fdd065615e8547032a15262718e2a85cf152417343e79cbe11920c6c18d07cd00fe01b803e909f19144494135826a0bca426c18b039225a2148c84f109a0a42137c57b1546333466a826e8c3b343c6958420809b018c026835e8b43079c2d0861c93db0bf43eb84688713164c1c449eb8fea2a9a4f4c51313a21a1a4c9c7670db5156e484855a928b210443a470b8e16155a48ccdd51325158e2b1821a826304e40988082835f24644a241ab99be338455181af0355111635a844493cf1ad450649e594fe21cc1f4403591fe21cc01a49e3862226d24efc1c10f6d27660e287b693a7068c029802684ef10ec13b452d86720b62269c4d30a591da621a8768939f297c2b8838a939b24941d58634878305c41e0484f8d9a213c14845d59212144c2ea471b8a2619fa19ac3350e3513d61d484ad09e920863d88821055508c63b7823091fb015c0f240618ece1ad4030439588ce16b21c5c115072902f605e838a91cf1bbc1ee81f68d1f09ec347465b8c8e1782195c65b154d03764a088e7065603743e9853c8b672a9c48485b3154d06e607488fd03ed01de091812f00ee065a04ec2190576311c04e8c32820706e408149cb9212144c1ff40618e9a01821bec9d10c760df24e4c155085906ae0d581e8928727044a1492788ca249c72e49c5954e24244dd4233800608ca352c9250756203a296c52d157108c6328828e845b08c411681e8838f071c30d426f8692145c4a4409d85f21a92049c093013a09ba4e1c17303021bca4dec04900b217ea1a4c4df06921f02158c767056126ee5538513138e18cc27848cf8f9a26fc467496b9a760aa2368c96f169225aa31bc6490c6e1b424dcc50f0c161762058c767016126ce2b886f680ab01540f449b18ebe17620bec02d02f9117e5b5845e9353383c2d5499d940e142a25dcc33188e12ec3d98994932f164c46449958a7a13940c84993955237ac26d890a92f70f44103831a92ab098c4aa49458ae22312240c6330901004e06880130f41049617a8124923f37d448f48c38a8214fc29e854f900a000c3e942c99212153a15bc2c9056d1b8e4628b5f1185175e72e86e287cb164c3af827c87c70f941f185d6837b06f440e45d78f42175a07ac0f50caa0e9a309caa905e6184c28f830492271e8423748d3878609f22c8c2810b210b8e72f82e2915325ec18d455b8ab6234c45448e79bc237542c444638c7a069216dca4d08c50b0616082da868f0d1c29d872086b7154c1ad482d905a0a9207cc50903cd))) (q (ReplayFast.packedGroup 6 0x16ec3d8802d037e051475b8ebf1db23bac2bc82c105ae132c7738ed31d96256c0e982f680673bcc43d8861000e22e445e887910ee062c31981e700ce0734066859301860c4431183ef155200fc3d38aa30ebe23c402487b105f21054375837b08a205545b783110c66271c4da87550eba1d7c0f386230092144c4af89db13aa02843b7841f07e2180437989810c1e00ca0bdc76f02f618020e9c79b0fe50286555830d00d6095c0e281c30bbe1bd450a805103a61e6c2ba89ba807f3bcc55183110b26188c02480cd07de1ec455482f9082a1bac1bd845102aa140c06187310f4e01241e181f70c0209f4103876f01121164186806b007e02840498362821b043455441cd800e271c289887910ee21ec4398861155622f40c586331de6059c18881e70f622dbc0ea86410f5e2aa417c87cb081e12140e683c3136107663ab852483ab0c4431981e7138e20c40e6c9c71de612141f7847115522a8c02482f902aa14c447884150dd6103c0fa81c502e227342a0418b86221adc31d830882fb1214300417b8ede0f0c55182810db5059e0c4818b0631051640f80cf01a21e840a1c4f70bc504e631c8786826321e443b8637077504be1e382f90ed1043617c8690800f001c1dd887910ee0c441e2864f069503fe32483b2816302140f74081954e0bcc3e68917045501de15781d480c32cc418c404f9556127c1b887e480971944370828f00921c8a003c8731de621e443d8877000e03340258ef310c2001c55387db00c22dbc17c8aa90a12013c0248aa3051204bc2be80770101012e45d86910e4a2a8c144815508822a9c2848aa90fb62a04136804b137e108c4da40819de6227c540841c80ef3bcc17c8aa9155621ec4cd898f1026108c18c87250f36227c04086b50bbe0d72027c0071de62a9c215887910ee2a8c399804b8fb609b411d403784ca05f2003cef3000e0bf417c8aa9099a2a9c4d083ee800f21cc779806110c221ec43b816710ee03544308aab10f621cc7798761090a15c40308b6f124a03fc13489a1131e267c086861502622a9c28486230a0a01245518155028a076c7798861155621ec439876100c221dc06a8485124a03fc4d0898f133e21e40868615154e2a8c0aa862300920b3c28483a9006e012c3cd82f703b21b6c0e2800711f2186c3d0404b954621cc0a18155059e2a9c43d886115561344134857116de0c6427881cd081e22bc216843700961dbc1228601138602c2025c4771002012c328821502f62dbc30089c306a202c201bcaab01aa3bcc24282691342263c4cf810d154e04c40278ef315561d8406a84850a12188c03381391546055402482cf021a15c436d8731038a001c3af842d0a621e8455181550c460124284812f00ee048c3b78241032e186432382870f1219f434683f1006d076e0fb82070c6a1dbc0ec847705ee076c02741678726116c3928aa70fb609bc55387db15563bcc3b08509115e2a8c22689c90a5e13c43cd815501aa12142b882f70f42048c0b38ef30a121f6c0ec819c82cf0ad402480fd08b201dc0cb828b048218643238167050e1e243468036856b2a9c3ed819c84df2aa426689a107dd076e04985d083b31d9c09c417b8eda1d942ba41458cc606a418c413995460554024876f0bd204bc3d08253081e26c2027caa715463bcc4cf89a10c4601242828509131e15c41e582f705a61e6c20a83170632243c0e6804f0eda1d942ba805d14360dfa027c04f07e224041b3413187de2a9a086caa907de2a9a07fc13901fe21dc43c831081ff249443b80d510c22aac24281f900c221e430a80ff00c23bcc43b80d510c22aac43d88730ec212142b88b6f154e1f6c1f785090c46012455182cf028626fc4da8a81140a27dc0868aa70a12053443b80d5090a15c45b7887b0ede06cc300817102620f0c0d480b0821b2a9c7798143137e01243ed814d089607e422c80e30ca20bdc16986f50f360ad420a815912960c640bd836681ff019c243814510c22dbc5558ef310ee0354242850700ce15c40fc876f0e46013c3008115009203fc1678aa302aa21ec55389c7021a26d450289f702e20e141bf4145828a1f6c55341458a0e3bcc225887b0a060674551804902aa01ac09784410f4222bc1e582f705a627243cd84150a5e0c6419a89b5040e27dc1bf413995521f8c266410d954e271c43583cd005a1e8420782510e5a1d7c48083c281c700b426740b19296251c18c89fb036a16441e183b102d21bd2030c061154d026655489dd073d0186030887710f209bc551887310c22dbc43d8ef302aa02c40e28007140a1ad435189fb0b1a0c4428283ef0c462aa417c8451085a14bc4da89d513b60264077864d12d205ec4f786310f390266551845105f201240aa88b30a121b242c6857101c61dbc13d828b0502026417c895303b20ee408681450bc904362ee813908ba07da04cc9690ca2065c01b86e7121e249430a89cd0c0202640fb40e385f22a8c364815504ae20043af8651064625a40ec81370bb20e0c0fb40b190ee21e418888731de6018406a887710f209bc551886115562dbc43d80e3021a19341ed828901622aa40ed85a902610f6e086865101c6018443b887904de04ec779409991ba1d1a01bc0a915560be42688509006e1cb41e140378c0217742ec892501121d7c1c9808f118e0e6c04c8037156e) (q (ReplayFast.packedGroup 6 0x27443228786883b21e431541a387961e8201fcaa3034600fa166c6b505991056289867c881f1424443408b924a15c404543db96b613b20bfc17f09f6110c23a40d3954e1e6406986af0d5a2712069c861154e28a42d980d3149a2842069c79910c2034c11587cd15521f5c3fd83b087a70ce42e540d38186034c31443c793962a9a1d9c02d11650ec631487570abe2d042ea4285850a113c27a439f90c21f2c55542279552179c3128227091506665518199159e066a1c2c6ef0f3e06aa1c1c1c30ee50dfe53f887d10fe00f418887c486e319bc1118523154502ae0a580aa86cf13e4001805086cb199c1794363945208121a8c9d713c21b321a4c9d1109d0c164208304866b2aa44208500864719144e085ee86431cf439b820485970f14528880e85931f0c23742bf8ede15c42fd42b593ba26aa158c24f0ede2292155ca4d11162d44506429f84ca00b412c42878bca19344b8427f88ca22dc72f426f94a2218448d41278ca2049c3784061954e018428e426184e61c2212ac3bb07d102c625280b080ff125c0e1807e84a71d7c3a48250848b09fc66f80bb049a32dc57f8ce08477297425a417d82fa2a9a01bc0c3006d00ee01d85a080cb1ad4032405387b2014a07fc0d901fd037606e8aa881831d34060409d81c2027204cc0cb0131078e0f1870a84632514553422b85922aaa10ac7670d39083642f878c840b28545b78a0e82070f4c08141db924a20820a0c2fb02810766512875883ab1db4130412587be04920e9c7250a6d01460288e52803b007400b81aa839b008c00f81aa8367277445341a1945628a444287ec831f27744674031857e00c4155418b8a9a158a0c0ca29040905ee3508aa682d729643864169841613e20a1caa906422b3c15f413b8ebe1d3412a4139879e18c2098c4f70c6104361e1853281c72aac04385df06b903063af88f0813b0c444e3813881272104293408f8d2a19fa046c7fd05e61fe409b40778f360d72029c4af0379014672a83750d31012e1e181f70ace180a003c007154d00ce0aa88af0ad5001e551808d10ee001c5b788b9117a00cc06680d3019e0344779814d137e073455482f90316012c0e286b513f60f143ed85090b22133c0b3876f0c020f0c4e181690349012e43b8007011a22e445e80cd00a2012c3b780530365012e0288ef3000e00cc439887710f621e4430808d16de22e445e80d1019e073455482f90316033471f88ad011e01dc0478873011a21dc43d887910c22aac00388b9117a00cc0668c4701861ecc6198ccd0596014477981cd15520be415d857b0452069c4a480d3019e03444df8e3f115a1ec44fe89f714523c7c683859900960334086404b81c6050c75b8c33188e1ecc15d857b0452069c4a480bb1a2a33341658d111a561084005858305520b1c7798aa908a237b40a689bf1caa39a47158d470b220a9468d88910a7637e42cb877f08ce23342d68e4b0666398443488030a26024c29e8d3300960d2c0f386330a0a059c40240939d6e2aa46f6814d1cd21de47198e471cba119475f8ed90b860a7c2a385430126047c6ea813080ef04ec0ea8ef301a2033406980c3155204ec5408d471336269453b8a6b188e1ecc6198ccd05960aec2bd8229034e25240a689bf00ee114417c80cd01a6053404e817b0c02180c0248231108e079c2848505018222bc40385a506c90306228831f02d6095c06086b902ce07da04ec199061a194402488470c46079a03bc59901c61644152818f1a362aa42288aab05f213446f680cd01a605343d88e2b00921bac400830d00d60dec1d48651034606844bd83310eca17a404e814d155622bc2b5807703020e1a04ec5ed013a112417281d2831f17fc1e18189031d05a60bc81690de507565038f1e831713dc0c5418f831e18820e9c9050419060602781e882f7182c1e18609031e17da09dcef3029a26fc50a810d131104c64bd890a81273b2c1928776811f21dc43c831080a321dc43c8311011a21dc43d887910c22aac0038b6f117222f401980cd1de6053404985910db61dbc3d880d101a604ec0a2820b01de03ac0e68aa908a20be44df81310fb6188c024808f04620c3420a837b0dea05e40c0847f128e28ac3cd8050812721dc43d887910c22aac003808d16de22e445e803304c6082c77981cd1552114417c80cd01a605343d88a8104da091412587670562264c2ef8131084e26f404789d3061a10541bd80470126014209dc0f71de607fc00a81e70c6605ec071826d1326048409d41cd8f5e001a0c5c6310315023601982630119062e3d78aa882fb079c31984850a121cb4050c3c30bb10236779803301420232086c08b00ca171c2e0843d078502860a688f8811b00cc00388bd117221cc5b7887b10ee02845518ef3029a0232050cef3029a02843b7876704a50286779833102e21ebc08680538f4e193c1e1817c807f014c1864033996e093405d800b10ee21e4188851303b2341c689858310f621cc4308aab000e22e445e818b03ce07e431988ad1caa38fc7348e2b1de6019c6a381cd019a164c0618c4718662a8c1f787b30a0608643c28155155237b41a485990c3a0aa415282c7112237e42cb877f08ce23342d68e4b1cc221a4162803f0ebe23c468d853b0f4e201429e87791c66391c72e846505a200cc5038a0513ee3c7c0bd82571222) (ReplayFast.packedGroup 6 0x15e477586c3858216ee2b082d685a30b442dd46a985a23b6234ac8030b751a2e4018ed88b8b393473145b19c9616c22c2ce4b1cc514e629c85848b0714e42c1400b8016160a2bccf1f0b89111e78f857885af3c7c16b421b8112086a1c7c72511d20e3a186c4471545009e013830c860b0c14554467b8d162a9a247c48f154d08c61188aa68cdf1bf455346258eae1baa26fc6951555121e24384de842f10dc10b44878576121a2bfc9dd0afd0a367298e5509f2238c146422984522522267caa71baa133a2f4c76f0c010cd619a86c289a7224c269436594b218941b2430d832e0c34328876f0ee915be2b788be8b971aa40b445ad825619ea0f1c51f0c16078a2cecd1b09ca172a07cc63d01f1076e02b81da899b167433784cc899f377c26743818dde0f741c0447b8b5a11ec2f4473d8d52242a384cd330e2234c21e8c02300420f42354c0e501d60c6a07bc0f101ee0c6a00cc01700320f42264c6a90e110e061c081aa823337540bd84c90bd1044e08c811309f515f64ea89b70af91cd627c87c68e5f12a4244431982320c6238fca4d08511c6e0248651032d1bf62478b5b0df91c3647f81788c6f335431b462594b21892385c9250dcd1c26540836283ff07fc05146fd823221d2247c119122d0a763d789dd12de05cc14e42a38546123a37cc12d004d04e617c8138863f0be418f46f38f360182247c48f03ed1bc64a085e88d17241441e84ec84271a2c109467d9bbe19f214ac2f905291bb617c81308cfb165c33e46eb8c8a27a22eac0eb01de03dc2ea45558f921552372c861143118463be8610844b08942cf46e19a0e18e2366c4ab094e2ada357c4451a0e18722bdcddf0af5173e2e78aaa8807100c17446ad92421c4a2b5c1550ad51a863d588770d3b24840b540d781ae1e3c55340d781ae1f7c554431982260c62127c76f0ece093a1dec0b707791a6648588e5115115563c785548d2b242439741938dee064c37a431b86362a9a1e8c3d10fb11a1643b87b88cff26a423d85aa8cfb2344308847b88f637d21adcaab10de0d6a33cc2f908a2272225ec4bd121519564e884148c93095c4798440852b0bf414a42bb85761f0466684c48a230334144824e811f144404746438f2a1bb22a6ca4f0a9918e64c2859f054a089430c45cf873a173a263cc470f66131a31bc9490a2e0862318c53d121918ae4968517094518a609f85908c43274437241b5835206d418c454192a2150230ccd1b1259172e692896a8b0324dc49f83fe843308643e08ccd11c104a60948aaa88bf121c49785cb196d04a63cc8a3b08be04a2149c581052518563a88aa68453183c11446119c2223322f4ce1111a916ae70885aa8b5b383c46a4597912237ea287c8530a1d15ee4298dfa855334f415442a59a7a0a92122c2451a25002e122800a817702ec689453b8176345229cc0bb0015137e3c2853889471e1429d44878f0a344215dc2bb09bd0e7e15d857a8433086426f434d924a128a184c1c30b590afe1a68aa6841b289c243408b8756022a0ddc873073d03fe14482be81c3038407f413d8d6e0c2206ec0dd154d041e09e8106818f031c0dd40d781ae17a20c3c187154d0366437859681ab1f54106409981aa026204ec0d90139147630888488527160c28e82928c1b1f8c306460f843215ea26bca8109ad1836290819c888b346c27284fc81cf2a0422240db81ce036a113c21d044d0ed613183b48247277428541078246041a25ec4bd1329181e48c8aa683770cec0dd419395461dbc3288192852b0a545534233846607da2fdc89b06cd17e604387ec8bdb07ac11786f885cf0b9c49445e981c20eec3f745e1816e1cd22eaca29030207dc5ad8642826f144c09b45cb834e2a8a2e1caa70c6619e22d6c1c50e9d03d632f80f48b53021c20245a7893216961ec84888b4714f400e83dd00090fb61f682c08b432194319459990f21ee22cbc6bb11dd0166551828900b211022bec9730425158e55389d10d65128e2b888c0842f128c13a839b042d155e528854d878a2832200ca51080115062878dd510a514fe08881ed011220ca29bc13f0e6514be4438aa68a4f29444d94037851200da1aac13f06a9149652089028a3b18744a84187937e1e3c0c3447f8faa0af2226c7c30a4505e63928688818b11fc0bc844d129501665518059018905a60b480508a0f141c34241c787c2071a05ec39d0179143e2cb85a708f637e2262c2bb0989078e2b889210c0d009641f883d03c600942ab442388462a9a250caa709420e8c211c2f3122e1c7a1edc79512ee108a118c2311082143c1ed451999aa25220e7c3c9039d140e0e286b504ad140655385131111133655387d7154e271c26644fd9a5234fa27ac983130e2ae226ec9c70e35133e5548deb09b6255a266caa711fe144c480832b10a10e161ee8384896b2a0444e448b8d6a2852243ca2b110a0d7223bc795137511d62f286d088e3289c48e43f98c8e251a14cc79505321d0432383f888df17940fb87950c410c1628f830483930724030445988b22a8a232c7670ae205c222ec64d12f225a202cc0591546048c22cc455051d113e289867a855f0bf417f89ea855b0abc156436b9ca60dac72a444d8f2a07da225caa90887248434d443d8ca20662213c60f122a1802211c94b168e251a1a6c909069910862ac827c883f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c1db82570b261dbc07f81690e85065652d84150c1a19ac4d383c50fb905a629080ad878a1b6a026caa713a2144c3108aa71546019c0aa88fb05f20f3c2178679086617d41fd83fd092e0ce41e984d1009a2424392884b112e02b455b404d809a1d7c12b81f3015e1a3a026caa300ce055447d83cf07a60be4217867908662a9c28985f5067213443668ecb064a375465b8c33199a131468382bb1a1e346c6928d47064e377c1cf80bb0c3a1ecc26085cb0552165c1c780dd08f6007471a8e3f1c8e17143c285950a1e19fc2d88e6910d20b142dc8ded14b60fec1fe8c47092e0e8404481ef015e1c5434783a90fee0e2406a89b9026e38ac0268169000a22a41c087c7032a259c7608eeb07d91886555835b10c21e644848a270c7619ac336817e8beb00d455344c19546019c44f4195996e37546838c330a8e06542a18ded078e38aa1f6c2df099613041f64021886600820bfc62102fe1a021adcaa7155616cc3cc8909144e0d6c31944039d9602c41f38ec112ce100a1abcaa706ae05e4316434586860d143e185108be7271c2bf45cb9866311c263862a839f125c16481ce889b1e84226415d85020572200c1c503861002229c8691282114a2b2c019045a0cba2a9c66b0279143649088770e9113de43c8556899b0c4406c44bd938e15fc33583bb0a2d12ee3608879141910ee619843a88e7227c3e689dd06dd05163d88155113e248428981c3067205141db82b1049e11cc41186dd066912464ee85170d4221e438f4479954e0f2c3d084410e1a1dbc2768817114910fe503851688771ecc150440782f2205427643ab827e22d41da876f132d0dde490837705b615942c685210c12180a16dca4f0f9a277449087af05b60a742b884c305e620e4290851f077607dc0e588ca871f0ddc30640938c16024a1bcc60b12b10dde35084c30ad9024e28f809286df271c3998157135d058617c846882bf29fc37e40c786f200a41bb4091954e271c2898035019a0eac1448733012227b40ab81c10676031c2758a510f7604ec1c7857310620e8419581770a02101c1e181f70bb205842c685f30bea057c1dd88c485871d3426642a19a0e32dc15d8d0f090e0b0c19341b99372194c3af836e81ab218448482a101aa144c28681b881bf21e406f43278b3e1ef468386390b3e0e8c1c042c988f2042419383450f420b22212c0190b950dbe04484d885e31f6c35542bf82061e84363429785e21cca13ac733075603344f68752835737545538ded1552394c72a837506de239425e40f7928205ec1e880f7070a0642058cdd5154e37b45548d070a8e394c72a837506de23940d588a90eee065200ecdd5154e37b455480b1003a073437783dd000a25ec39040b1988e37b425d8296808f09d421d80218736124200fcaa70faa0afa00bc021003e005c25280b1008e191c41841b9874206e42a9873086e7055417c8a4d019e03443d082ed09ee0acc16a84d10cf210bc4b284250866193c55385130b261e8400082b305aa05ac23e8925036a1b9c1e184f1130210fc1af83730d1d19ce3c18eeb07ce19ca06ecded054a1bec06e436b85661e82186c26306a901ae7298e5506d601441b9806b08ae0c323c3c19112150bc60668153029e1d4c17883568f0b02ec2c1443f8a2610fc4d8825686bf1e6c044889906bd1dee06683ab08d10a5e6198d0712160f4400c87d3052d1846468861107a200643e9859e852f1ecc14b44c79866131a1a3c8a9068d12f60d588a90979159e3bd867e88a724d422943eb83ee012c2b38593108a0faa3bfcebf0a960c94773415d82ba034422045d394fe223a257c499095e0ce42e94221878a1d3a058c22101611cfe55387cd0e7d0f1e553879913a20f1a375cec10d520c9416886ea8efb21a43e386c28eb71f1c3ad45fb8bf61f1a3adc967064a1d4221ec4f90eb610f2361cebf0d5215a43618779864a3baa2d3c6cd0b4d0ade16882b68ad30c9434a40b581e2039452883bb0ad21b745af80b48d3b3b9c34e440385be100a153c263054d1bf673486fc8eef1c242fd46d39c7e16c472385c50df916ee43482c505a2259c2bc8eeb0b760b02206c57115522484327840d0f9e1b4a214ca5108511dd64e089e28abb1a5475f854b0d5215723b9c98d01332aa428b809907750cd6554892106691d5618884928e3f0c443f5469d89960b5c16044d58d1e1352309c75709b916be41488250e2503263aa80670186276438f8aab0556184c064875500ce030c4ec871f15560aac2d7461395521f2c514876a8b5f1ebc350869d0ada1f2c04c456f90f221dc31986aa887b1f1c4b38750855721cc53f82aa86d329442b741ad99be338441a81ab035a0da2103c2070d72174421e4227860a089c30944538f063bac2b085af0f8e0ccc75f82d11da6114a173c4cb05ce0fb2114c22905751da677985608ebb37b448f475982aa055c4d6470f8eca1db455c4535922205a429a45ad82da1bd20b9c1730de9047608e85ac86db375471f8deb0946065429e801d0c0e05a4387436986d20db455b473d8e7a150a3aac0670705161671f8584856f15e415b45178f5e1a72114c5170a31086610c8517045115b6490856d08191d462df86ea8d8715e436147498f521c4a2c2c5b11c8e0ccc2c285b910d215e43c182b7856e3bac2dd46fd866621a42dc87830dd7) (q (ReplayFast.packedGroup 6 0x25438c83df07c21e843868371030e2a8c140844d0a6204ec0fe88310e62042206bcaa901ad050e555837d06b504d676583250e0d042631d817c812b351c553800900b200d404a8c471c7e013406b8ded1baa30cc3d982a11bbe37d41cf8d070f0a02ec65b82bb0c3a16544a8850f0cca159c1928ecb090e2a9c01a8e691de63adc0298e2b199a184407b85b11c660ccc72385b90b8a028443485430f0606ac2eb4095812a0a0a06ac3c50776062a00ecc47196e341c61984a3003901660048aa700b2042455440599a8e002471f8059154e00d47348c33073e341c05d8cb7057618744a88dd5009a014c71587b3188e0a8433e80a91c66391c2e288691d6e346c7798ccd01aa04263e689dd133a145a06acdd518660e7c6838785017632dc15d861d0b2a25442878467188e0a8433e85b10666128c00e8543064a02c41f3855c80b3042455380350672274434882f51546035402c4109954e00d4734804d00a638ac75b89d1154604d428880d5852e053c04840a99baa0a846ef817b199a029a029caa70b660df406c863280130024054805315520e3a054c04d1d6e04247348c331a8e1ecc06a8c47054200242678aa9078e38ac7198e3f1c8e333405386070a860f9c75f8d071a3637541cf8785017632dc15d861d0b2a25442878ddf0b2e19fc23d85b10666171443486a90ad21de455387cd1552248455384db1d6e32dc28b8305000e27f417486430efe20141b640a79a0e32dc68d84a30b460642004c10906720be42688aa302aa002414286c702ba033c1cc8679037a12a4140820f02a10026551815511f6114419c810905f2134473480d5009a2a9c4e8851300122a9c053843f0921029e19c810905f213445518155019e03441cc8679093212240268eb701aa39a40a28e2b026a129c2558d470b26104c0a8876f08220c946668dd518660e7c6838785017632dc15d861d0b2a254428787b3188e0a846ef85970cfe38fc33e85b1066615c45288d1b094623ec2438aa713a2037400e8e330a86151405883e70b8a3b042a588690d523bb4773869505d2001c053892502d6256c4b186a5139a045406240a786720e4c0a1839b014e169a004c5310e1a05841db824f04ce2494391800907b215ac2d3818701521c6c1d6880b0d6e1cc40be4009876e15c4528800902c6163424283c51319058e55389d11d6e26e409b87911c5604d2070c60d12422a9c4e88513030e1cb42768231078a205c408804b0d5a03841dd40c5877227fc062415184ae06640548866826b3754619839f1a0e1e1405d8cb7057618742ca8d4712a2143c3d98c470542377c2cb867f1c7e19f42d883331a36128c2438ecb071e0c9406e8ccd0b7238cc00e8e470a86171417180b107ce1e0c76082df0ef20b9a084c035154d035644f8aa2812b033404a814f1545028672385c505c619ca026c04d154e05440268aa7014212d41a08a810faa1f6c49e863b07e61f82050caa713a2144c09a8aa3014201341648aa713a203540e78a4d050200d42b8814502c61c94487870d120a164c06780d110aa16d410781090f42028c15982d50dce178c44b845d124a0c4c1a68315117e238c014828f140e045411184ef0e1d058e55180a105922a9c0e78a4d050200d424b851302c61d7c09d82570b26033c068814f014611342da832d05660b54101845d09d20d3c04486470bba037c2a984770785058e24b89d10a260e84044816307ea0f5c1ea81ef089a080427541638502125c244810904f212b41018211041e07bc27484eb0c8e097413388310146113c11184d11086066209acaab06b621843cc8909144e007c2ad84cd0269054655480d78c1a12f206acaa301aa019a050c04d154e05440a28aab154e035c026803500ce2a8c4e88513067202841c787cd079a0f2c23c87a10446101c24140a19baa30cc1cf8d070f0a02ec65b82bb0c3a16546878d1b1a4a2a8c06b8c47199a13143d9862b0552143c0338d47054a377c2cb867f1c7e0514715867d0b6229442b880dd003a38cc2a285430b8a0b8c162804d06722a9c01a8e691c7e351c3d98ef3199a2a8c24b832513a2144c65b8c3307ce0b4420183c9079a0f2c22a84890f42129c25584130a621c34344875f030e0e5c4338163127e18ec32084fb062e0eec24287270141058e22784150362088c188819703fa23f20a8caa90c1a12f20a2caa713a2144c43087991212289c00f80d90ab613344dd81358c7605fa07fc63b0aa5035e0268aa3154e274428980d7009a2a8c55380d5096a0b0c1a082fd0c761dec1ad40d79552135c3e683450a220a5c1b78289019a088c5038a01027605dc20a893f0b0201840e9880d0269035655389d1068a144414b8289019a088c53f8357027624fc20a404d9546125c55389d10a260f3c02680c101ae01345538aa300ce0be406083cf05921b1c3c98679050a09e42c9825d0e2a00d452680d509a22aaa06bcaa901ae0f1c555833907a6014c52d87af01fe05441f9856d02c6185a07fc0c1057e1b1c4ee82b30b261e94230810c809b019c1e7804d15520f1c55583d314b6035c2608aa3154e27440aa8571124203fc30687cd06ee0f141e6814510f20eec188863b1062105412b876f07e1051655481450d5903fe0268aa912422a8c0aa83cf078e2aac1e980d709822a9c4e8851307fe160449d8795032a) (ReplayFast.packedGroup 6 0x8c5518aab06720024553841900ea28a414280670d8e1e4c06780d1073219e403c8881020a107a03cc48d0e5d01d65518451067200245538359079e04e425684a9013a18cc14081550cf21c54033879300ea01e40248199033a04840f380011225009e2c9858f0d8d008e55380350012106452886a3154e28a450c8877027638ac6ea800918660e7c5518ccd045214ec3578aab067203ec17c8691098e1ecc623845f0b3a10643518a511452286443b81251a8e20b433e8ddf000e11445538155137e07642728d1b0a721654287846709a239a42b88e3f02721b7c75b81331d960ddc19285d507b637b41e18df50226008c0cf8027009205142428311047d05162b885ff0c0a2494491876f0dce0524103874b0bed04ee188841e8267055417c833907b21d8c21884370d9a169424684d5156d0496136821482371f34294411386ce25ec3658452821307dc2ac83a081f7002455380fb0fea1064319823e820b1f443c7831081f7002451487ff10ee21e418840f58796041c3d040ed954e34c469984e109421c5c2ba40d78cea1f6c4d640c58a8a09fa057c9910b8902b671f85b081432a9c4848799137e195c24e8060809b01341e140998a6a1cf41f340098012019a03fc9dd0f5e15541dd818b0a2901de55489210ae21ebc46087670d6a0b34187852711ee103202ccaab10c2137a023c633081d00260048047027e2a8a023caa7137e0024131859b00fe00244c4876f076a0344067859304c6166c0238aa7137e12bc03b8b31013201dc00483b5019e011c06884af12aa207419c89890ede164c131859b154e26fc55181c70f42028c1e581250dce1e6c49289cd00b215c408a8aa7137e07dc4e789fd0e8102665548aa30f9a0eac452855503c6148405686b280ff2aac3cc890910c2289c26f866d074e022426c847101e6072c0fb83c3022603b203bc0090212011c1da80cf01a212bc4c4876f00ee26244aa8aa7076a033c06884af103a104c0828001154609ec25384ab06721dbc2c989bf0796051409281430f3613c428483c5075a25744b0894b13f2142a03bc7730d6e026202cc6db13fe197a023c109154e26fc004826301ea0024023813f1545011e00480470b222a8a023cc33073e341c3c28dd51a8e0fdc05d800904c6166c04a85db12a2143c3d989890ede0ed406880cf0b2638fc19c8499064a3b2c0848e69154e26fc68d83770ae234945518ccd155237b40d3827b0516131c2e586650c7203746ef856708f616c402382630b362a9c1bb8aa918660e7c68387851baa351c1fb80bb012a176c4a8850f1bda199455181a7199a131c31c85671c7e377c68d8d250f66172c06e847b0b620ed406880cf064a3b2c1f185b51de63adc02983331c8e16e42e280a110d21e0c77582e9026a3afc3e38e531caa0dd4271827111ca237c715816a808f12240a28059121238ac7198e470b8a21a416285b900ee2a9c4848e2b1662243c2b8842706ee37b45548aa31c7e0ce424c83251d9626fc1318dd5022201fc26c80470dda20bc0578089065e3bcc11d80df096e08e40bb80c5154e26fc69984e10746201438b87a701f62ae44ed8474818b14f4485854307ce259c77582e9026a3b042a3816309f101de75b87831dd601dc06b80ef0189035e2b88a4d09f21f1c75f813505d23bcc00382f90e160e2a02ccdd51a0e0024131859b012a2a9c55181a71a8e333426386391bbe30cc1cf80bb0bb625441bb8ded0cca346c69287b30b96037423d8989051609ec55485710ede0ed42c98e3f067212641928ecb021239a44df8489028a01645538009137e0ed42c989890ede098c2cd83771552051424c8339091230cc1cf8d070f0a37546a383f7017602542ed89510a1e37b43328aa3034e333426386390ace38fc6ef8d1b1a4a1ecc2e580dd08f616c4145827b021239a4088807f09b206e4023811b00122a9c1da85930372126419c848914b626fc131853f01ae182417c813b1551046e41780af01123bcc11d832f096e08e40a88e351c8e058c0ae40599d6e05a40298e470b8a21a43c18eeb00b2394c72a84f911ca031202cc3251d9630cc1cf8d070f0a37541fb80bb012a176c4a8850f1bda19940d384c70c72159c6ef8d250f66172c06e847b0b6239a419985b900b22aa418f8143015e228c0ba40598f8e3bcc02c40f595561e644848861144e17ac26f866d011213640f680f50e7e03cc237846d05fa2aa408d81130d2203b409f8aa281db0ed44c485930ede196203bc725154e24242b880eb01da05dc09986bb10f20c6410d807682ef2a9c07580ed022a04cc49283190a361b9c3c781ff03cd05ae454854f0c6103164bc864d018a1b6a029ce331c56014a0b4c0eb01da19bc099416384161c4411b415d9c7e0c9476584f90d9621a416285b90f8e259c77582e9026a3b042a385431c561e644308a270f2d05466f68dd5121614f42808804828b098c2b8833909320bf43ea87db078a1b6c1d685270ca2193c082863307760ab40c5821b0fd20a64119893282870be42688387063d04ee4ee83bf0101042601a8aa681af12642448a5b076a164c131853f086a182421685e504d21b4440387b10ca2178c08240958f66311c6198d0f04322a8a02cc2e91d7e04d2026caa70f2a198c27d400980ce01345538143154e002406b80590672126455389d10a26))) (q (ReplayFast.packedGroup 6 0x1aa049caa90f9a024a03ac1330d46094c127817900e9024e2b886a3154e04e409981230249020655387cd154604ec4df81d90d4604e428983110cf6120c131835112f901d64c6817c8043008455380348043024c010402390d21b0a010caa700422a8c09c8511155224842b880090d4629445148a1110f22a9c4df87cd02ba03ac040816280432a9c55181391a8e37542728c33073e346c29c83f7199a08a429d844512a2143c00486a3145226fc102842914a2216c715800710f214442338c47098e1ecc2b8845f105a377c06980ad01d600840778e691d6e00245518d471baa1394619839f1a3614e41fb8ccd045214ec22289510a1e1a8c2148e2b08ce2a9c514885b10f204e42888c470f66131c22f882d01a602b41998ddf000e21ec52880210e1a01642c980751c7e008a077c0590026048c057812506361d72075c0eb01de1c040b985f68273055c09f841e81a70e7c5518ccd045214ec22289511baa19f471580d28243293451486a30ae2284443d8393124a18042ff876d0eca146c22484630775043675b8e35015e391c43486c301f71f1c2a480c481f328a40ae8757064615442c588d281272a8c55384190c520572046caa7137e08244dc861503ee18cc31e85ee8103023433385f100eb15643048667067e09f202cc9bf0fe21682011c31b154611545538a2910b621ec38680cf0b2621e40ae813f0a2215c442e8e2b137e39a475b812502d637b40bb8df50ede250408f8e3306ce02bc723877c804339a475b800910ba38ac6a38dd509ca30cc1cf8d1b0a720fdc5518ccd045214ec2228aa71452216c43c815d034e04fc28884c7125e16742878467105a19f405683331bbe29443518e3f0042156430486670ede093c3b88256804315c455380091452216c43c815d10ba38ac43b86a3137e3adc18d80811bda37d44a08e33015e391c43486c30f8e395445587570c8a0c8c1888625054617f4131832880273adc765832502bd00260048023150100260108013004628044fc8009154e01640098629154501663ab85130c7e271c480807902da105c5518999039e25b2013c9a7120100860118093154e002401089a7083d00860498013004600245538059140e01d4010802680b3016407c40218672008417c8a7f09a101d655587990455009e5548aa30f26009c3af81490f9a051202cc0930026008c553800900b229fc03a8aa281f30024049801315461e4c013813881272a9c4e381210446059c55180930242088c5538009004603e45008a0701f6054c0a78aab092a0bac55389c70a261d5c04e84190c6604ac38685930f420acc0a8810c82cf15fc554412b954e271c3ab832b021104865518023154e024c004801307622aac19c80f9092a027420c8633138e144c3ab8a01140e148c2c980d1019e05442da83c304fa14cc2ac82b30de607dc489865b023903e620c815c8127004c3148aa280f306944e8841680272a9c00480f900f22a9c07c89c70a2600243ab8023140228242b88013083616b2009caa70012008c07c8a070aee05741d88aab092a29fc19c809d0c6615c44e385130eae29dc0ec8a011412024c3b281210e4a05441e1816704fa14cc2ac82b30de607dc148811d02560b9437a86470c26074c32882230025059e2c984850d1214345544151836a059c23e4121954e0ec45558633138e144c3ab886309da0484084817d10ae224c0c1847c81272a9c2b885130eae1bdc33387050dfe0a4403084ed0de605443928575078607dc34985330126164c441415d86921e3c09d40f981f2033432e8289154505460d4818908f903e607c813f154503e655380090046281c2bb817b01f2268c11f863281f3002401189f9141228040c081690ae22a9c02c8339092a26fc503857714ee07640b1815101f21c94598890502ba033c0c3860b02ee1dbc3b2825708921d7c13e853308121bcc148885709a5061e0bf81f6830319a43b7898882ff2a9c3ca872700c103e6553862703ee17943ca872d0f1603e44a6417b82f604fc551417b8012008c5038577154e26fc504847f0246060407f83110b9a18cc242850482d72a9c2fb81f70f2a07220b4c98b0db5058e55389bf155204920aecaa71662093c38681d31552045435941518b260ed203cc41f00f22a8a084caa70a261d5c280810882432a9c431835f0e7503961cd826b04ed008e0118066811b039407883ea80472a9c0118aa900122a8c090808d02a217540e7805906720d6452d829c811b0484551802315520024553808d0f261b1c3af859302921f340a241518236271a0a4c83b05e60f0c210414595521ebc4ee82ee82731d7c5548aa70f9a26fc4ee83db078609f42ac8334811b2a8c0908023154e2aa43e6828102360ad418e81570b26095c3af808d088504ce3518a4f043a1c72092c921154e0bcc211806116621e5435983c30a3e180c2c982b0824718242ac85e70ede093c1f282568243048455380231552002420c8571124229443e681d90a1a079c4ee869b0d3e0754183412180462aa430640599556157c02c4113812a1b2455141058f9a048a07dcaa700120ec203cc2230a21008e0048023145a21841704021829a097c0a6828505f20ce41ac83cf085e12a455b826b004101d60a6825f050a0ce436380cf01a20e6403c814280472a9c01a80fb05f22aac19c84d101f6) (q (ReplayFast.packedGroup 6 0xc400f8e2b0cfa02b407f8aa700d612141928ded1bea2aa400b87b314a239a44e88513154633340aa845101ee38cc0578869058a38fc72380951552005c551845102aa002400c80ff154e01ac2428a5113a2144c06580c1059e1e04024804707760f142ab80890e722694013808f0141032e71f80210032351c65b8c33188e10ec6ea839f1a0e02ec15d861d12a2002400f8e2b0cfa00c43d98ddf1bda37d466680f71c6602bc2cb878507ee143c33f80ad1cd221a416280171546055407f8aa700d612141928aa905f215c45288d1b003a03142a182d101623b0437586a9000e3bac22382c105ae132c773854b1d6e0f2c1e687a10a62093c234875f124a0ae41c582cb01fa240204acecb0b72025402780071a36030436380cb14ee269c4d28a6b1336009c26e815107861764482828d0f8e259c775844705820b5c26581351d7e3adc252810306e5032e07f806b090a15c42a6829b1116032c3ed8671008e141c3748a2114361dd4024842713b61be2050c15103ed013e65b8c33188e10ec6ea839f1a0e02ec15d861d12a2007c715867d00621ecc6ef8ded1bea03dc71980af0b2e1e141fb850f0cfe02b443482c50b720074062854312ce02c47758ec1088e3b4c34e40478fb6067200bcaa7019e00640668aa300122a9c00c802100d603fc0238a6b14ee12141928e3f1baa351c65b8c33188e10ec6ef8ded1bea0e7c68380bb057618744a885970f0a0fdc287867f0062007c715867d015a3bcc3d98e6913a2333407b8e33012a02bc7658869058a02841e583cd0f4214c43af80d5003a346c140872b06e2005c176804f02f204da06ac0210032351c65b8c33188e10ec6ea839f1a0e02ec15d861d12a219f43d98ddf1bda37d407b8e33015e165c3c283f70a1e19fc0568869058a002455380c50a861bac05885471a36394c72a837111b6240414684dc819f2aa42aa860d01fe15b2066c60d154e15541e289210f9a033c553866b019a120c43d85ae819f12140f383bb01c210741b485bd104e17fa066caa70f9a2744289863b0cd6120c32a88151056101c27685930b8e17fa050ce471d6e043401181ab0f8d007e55389d10a2624244308a270f32007c18b8220812b38cc0578e4710d20b14069875b03560312044c0d503cd013e6ea8aa7070203ba023c56f07d2153435d82f080632aac1ad8861144e1adc3a74019954e00d400c8aa304c604fc12b82890c521dbc0504019803218a455140198042341c04481131a363494131814d112a351c6ea8c33073e1e141fb80bb0bb6254428787b300122a8c66685cb054a377c2cb867f1baa351c1528ddf054e033c06882f902623adc0a68aa7137e098c12b828b11f622543b78593064a39a409180471bda03745558e2b08f638cc10b80ad015e0ccc434869500322aac06780d105f204c422885710b26053413188af0c360bb40f2814305a60bdc156879b0062249415c837b139a045402785e50ba20fe438d88a3046a0ee2018c49f072600c41a9822d1265006676587831dd6111c16082d7099604d475f80c50032242c29e870911360d9c25f401987a200641978565093e228c499810b1141022604486291545008e057802281130224066830d154502266ea80211a8e2a9c004806b1546069c6838095199a131c3708ddf0f66346c2e580ed18660e7c05d85db12a2165c23d8047155638ac71980af0f0a0fdc287867f015a39a443482c504c604fc12b828b04f61dbc2b88ef3064a14c42c98427024637b4044800900422a9c551813f04c6095c3b785310b26048c6f68dd51a8e069c6838095199a131c3708ddf0f66346c2e580ed18660e7c05d85db12a2165c23d878507ee143c33f8ef3064a39a406c80f3012503665558e2b01ea02b47198eb7015e0ccc43486950af20b0416b85611dd61a2c75f80c51c7e391c3e38e531caa0dd413888df11ca22a446140899d961b4c75b80d30222039420280c51146022406f831101fe120431989db13aa126c404853d01b2242a094ce3f024b150c05840d987a21592023caa700d624244308a2710e2036411086b7008d048e5538571137e1ebc4ee87cd119210e4092410781fe26ea076cdd51a0e025426386e11bbe346c6928aa7137e03742c4811b0afe1f3429e8a7714d634cc07680250cee15f2050caa7155215544528521078a1b6c2b88aa9154e1f34490825102c6164c31a4093954e21843cc80a10fb6024a079ca2710c22a9c4848263020e03642c3874f0f761adc3d08633000214bc28483c481df22a43c340d392ce1d42050caa710c2289c3cc82210faa024e5538a270ab611c407980a08043008400482aa81030c942dd4075954e0ec4555875702ae2404553815702a6053c09587a105da1c32010caa3154e008420c806b0c5204ea035c87708fd00865538aa3027214444df8093154e00243518a2914a2284443c8877027638fc6ea8d47154630cc1cf8ccd045204e428887b3098e311c22f882d1bbe15c42148e2b004201ac6fa8ded010204bc1bb406b95462a9c09c800910f221dc09d86df0252008407289bf1a8e3754619839f199a08a429d858307ee11144a8850f08ce14443d984c7188e117c416867d015a15c4003887b0d4639a409981230636250471980af1c8e21a416280750b2603d4765875b087a3954001860b11561804301876f0092) (ReplayFast.packedGroup 6 0x2a8c66682290c3a254400481b71a36343c69281bf0382028c3bd87b3098e311c31582a51baa377c2cb83090f0a0fdc287867f08aa001c00e813f0ae229440e28031004e0f2c0fa802d024e0202018cd4718660e7c68380bb15463334114861d12a200240db8d1b1a1e34940df81c10146070c3bd87b3098e311c31582a51baa377c2cb801f01ba11ec5138e2b1c6602bc3c283f70a1e19fc0568e6910d20b140038ef300473adc06e8e331c7e00c40118e470e1217ea00fc009037e0704051877b004100767798009037e0704051877b0f66311c73481b71a36070c6a38c33196e029c054801f023238ac0568e33015e21a416280cd003a03143758e3f0249001e619839f1a0e1e146ea8d4707ee02ec5518ccd045218744a8850f001206dc68d8d0f1a4a06fc0e080a3038600143bd87b3098e311c31582a51bbe165c33f81c5009e00e406e847b015a00cc4388e2b1c6602bc07f80470776001c0fc81310025011e00481c300660c947658d4718660e7c68380bb15463334114861d12a206dc68d8d0f1a4a06fc0e080a30ef61ecc2638c470c560a946ea8ddf0b2e00e406e847b038a21c47158e33015e1e141fb850f0cfe02b47348869058a16e4553806b0ae237b4027845102aa294407f848501220904068803f02623adc3c18eeb088e0b0416b84cb026a3afc71f8e470f8e0264028889b0a7900ce619839f1a0e1e146ea8d4707ee02ec5518ccd045218744a8850f001206dc68d8d0f1a4a06fc0e080a3038600143bd87b3098e311c31582a51bbe165c33f803901ba013c4d389a51cd204bc0298033054a37546ef859701ba11ec09780ad1d6e0ccc07f800710ee024c7158eb71baa2a9c1dd84850a0a38fc01880231c8e1c2439a40338012001402789a7134a0c2451581c3036e04bc0498aa302aa06fc0e080a30ef615c455389bf14a207142898047154611440aa81bf0382028c581824101a222bc01987a1023e00fc1768729055a05d43cd81e910c6021439281eb00c60d82023c16103ea05fc49286db0e461b740fb848f0632045c1f889390d0d00e600289a700120714553855507de01fc0278005001204bc4d38aa7037e070405183ef13362694551845102aa29dc53581c5012a21ec4fb83bb0c760d2c4a186510f36011c3d0802d047a00e204acaa7137e144c33d81bf0382028c3bd8155036e07141848a1b012a028203fc2db0986121403f40a1924215c4528817f0d5a0f0c41380a0812b1b6c3b2870f075e13d4109404f9a8e333400481b71a3606fc0e080a303861dec734804f1baa351c00481b71a36341c5518c33073e33341148d0f1a4a06fc0e080a3038600143bd87b3098e311c31582a51bbe02ec30e89510b2e029c08c8aa70b1226942d98e2b1c6602bc3c283f70a1e19fc0568e6910d20b1465b8021003a031404a800702521baa04ace691baa351c00481b71a36341c5518c33073e33341148d0f1a4a06fc0e080a3038600143bd87b3098e311c31582a51bbe02ec30e89510b2e029c08c8aa70b1226942d98e2b1c6602bc43481550f0a0fdc287867f015a008400e80c5058a0c9416880ff196e15c452881c5057a121471f854301623b043548eeb088e0b0416b84cb1dce152c75b80270121013e7658325004238fc027409182c207d43524005954e0014554810515460014554889f004100160028009038a070c5288a0d154e03fc2b7408180ae00e601c816f032d001600481c118660e7c68387851baa351c1fb80bb15463334114861d12a2143c0e281b7038609bc715846714a2283443c800710ee081450d8a211cd2346c6878d25154e227c0aa8c47098e1ecc31582a50cfa02b404a80c101ba38cc0578081001207140db81c304de38ac6ea8d4718660e7c68380bb15463334114861d12a2346c6878d25113e1ecc2638c470c562a9c52882051442286c0aa809501821e141fb850f08ce283443b8091025e001407f8484800b2944506887910ee2a9c0658e6904de38ac6ea82a50cfa02b475b8333154611445288a0d10f2001c43b8aa7133e03fc4b081e7075a14143b7803f000a00c2065c77501fe18ca048c09518660e7c68387851baa351c1fb80bb15463334114861d12a2143c00481c5036e070c1378e2b08ce2aac68d8d0f1a4a227c3d984c7188e18ac152867d015a377c5288a0d10f2001c10282d9154e39a405385891c6602bc04880c5003a06cc55340919cd221a41628aa701223adc013893b0e1a041a040cecb064a02042c280c51d6e007449e86ed027a21b2060c921114e275c4f0882b0e8e028645285ff0b2607d204ac009038a070c5288a0d10f221dc18840919d7e1aa419282b6806337b471f853d01ba38cc018408f949a289c430846a811329342aa8a810976063a004c06700122a9c01a4047866e0bda018ce471d6e0434011890b084a1f1a013c3cd0345005e6f68aa91baa2a9c3ad80d31ca639541ba86990189002600b8aa7001211cc55140199bda2aa46ea8aa71c8e02bc43482c501a61f1c0628e531caa0dd413888df11ca06b42a7834680132a8c5548017001200640188aa713a209d4288814f0121005e00b80218c1a2a9c3e685551242294428989dd0f5e03fc242808906f20a1c2b14017804200646a38cb71866311c21d839f1a0e02ec15d861d12a237546ef85970f0a0fdc287867f0012)))) (q (q (ReplayFast.packedGroup 6 0x337a02cc03f14a2071400280c307ba338466f868d0802081416c8a0d155628ac043839d01c60d8404f83850cc206ec01087a31551014e48a89230259012e02c800510c22aac5b7887310f6055413280c30c5e1f2c3b0804b06020bfc3b7828900a60eca031ca5100b9016601f800500b10176506803113b1016644780e71031015e132851c808b15c40d780451189014e553851315521ad42c784651242241c3a185c9138e1f34396403f800a2a8c1c180668077028c348403194a2279a00eca510915002e061803b04ca002c2988aa2801700e4132808713e229440e28059017e017401d80391a0e3334122889b036e346c27e800b1a8e25441638aa300b237542878aa702a6015c05f81c1037e253c1328087039a00c4029819b032e1dbc144826908aa311c2798ecb006639a43e58683073a028c0a085170b3e0e3465b8e3f1bda15ec18588e1007e1bec700892d1d6e007202eca2b06061f2c5084059807206fc0e28265010e27c4528805d0062014c02c81990482279427f405d837e07145158303018613fa02cc1bf048e13fc07f89c106fe174a01fc03904ca021c08784a50b5207ac0e281b7007d014e036806903d5013e01c80048077001435a8039010e013c5418a510bbe1ad43b38a8304ca014c018807114a20924447824310fa21fc30f803b027a193c02c403b954e00ec024840a80b3191c2f64053843e06dc0f8404f95020a5435a8a510a5a1d8201fc22f0a4d00c6037803e8047259c2df802300620b02026c0391556173c13082b30059012e18082ff0856096a023c039037e17e201fc07303d500e60648aa2804f21cc013403185ae0c94018401d8a7a0072014ca110606009e43d86bc804300a41a640138072004a005c2450015007e11286190549007648586f1003a02bc43487830062007c72383330b72008416080271dce03ec35f403991ae20da019caa30c1e18da018ceeb0ed1009e779892a80473bcc2bc40219de6139a00fc5ab0b6100764a08e3480332a043994013906e2364473400993821d52002c009036e2a9c0098aa90f9a00140ec892100120714528857113ba1a6c1138365107e12cc2ac86090a561d943b6805c802700240e1801310ba0012009c01303860022009c01309920012009c0090386004a00bc0a30ef5004e00481b7003a005c553800514a22a8c04e8013001210642b8863300322aac0028009154e01d412383370e19007600b8aa7000a29444e387570a26027400481c508321cec31985c30266042400e811d030a1b6450840198e4a2aac0f081dd03be00640e2824101061c3436b833d1421006632483370961005e00481b70012005c17d82f50059005e7158d471baa30cc1cf8aa3199a08a429d858307ee1abc4a8850f08ce2aac0028009038a00643bd87b3098e311c22f882d0cfa02b46ef8a2910b621ec00981e103be06fc00b872502f20dac1ae40179c7e002400281c500322aac3bd85711452216c43c887710f6294455389bf027e004c00f8ecb06ee04cc6f68df5004200140998a510012071400b80191cd204fc7798e2b154e164c120874b09f21b2c43482c50eb6391c719894107a2081c18d402183ea0eb4293864f0d9e05f200fc009000a07740e28aa710d6192428980830daa1b3c1d04013800a2a9c51480130a261d5c322807901f1004e004801305f60bd40164013801206dc55181a7003e04fc009858d000a28a442d887708321732009ce2b1a8e3754619839f15463334114853b0b060fdc555877b098e24bc2ed89510a1e119c002882d0cfa02b45538a29002e00240e289bf14a215c4075885b10f610641b181d91de600840bc86e700b238fc1208925004613e40b586cb01e21ae4009804b0ca2012422c4023954e2414392860b024100860028a29083202343ab401f800a00240e28018802f005c0e18008803b2a9c4e380050eae144c1d0855102f9006653f8362802f2a8c00b8aa7000a00240e081b7145207143b58a4f097226944d3823f149e11442b88877077612140fc86230a0a1bb4024864b0e06064a00bcaa7000a107c5148009038a269c1024005801200140e18017155202245534017836e07040df824b0386071405189930ae229445538a81137e1ee42cc868505b2116c032870d124a022c2e0804c800b00240e18a51038a0014439800794fe2832002c00515522a9c3e68aa3000e227c4ee836e800f00145548020800b002401980050012070c0df81c1014639a4619839f1a0e1e146ea8d4707ee02ec5518ccd045218744a8850f036e346c6878d25038a1dec62384c70f6618ac1528ddf0b2e19fc0038ef3003a007c06e847b015a005c619839f1a0e1e146ea8d4707ee02ec5518ccd045218744a8850f001206dc68d8d0f1a4a06fc0e080a30ef61ecc2638c470c560a946ef85970cfe001c00e813f038a00c400c8027079607d401683ad03f2193c1dd40199a8e30cc1cf8d0701762a8c66682290c3a254400481b71a36343c69281bf0382028c0e1877b0f66131c623862b054a37546ef8597003e037423d803110c238ac71980af0f0a0fdc287867f015a39a443482c5000e3bcc01140179d960c944388e2b1c6602bc00980e51c7e02bc43482c5154604fc72380190eb6005c14584571ca6395429e803f04e21f4a019caab10c2289c18440319a8e30cc1cf8d070176) (q (ReplayFast.packedGroup 5 0x834016807d004d000e55382050042001406181c503ae04fc5514001800204fc5514001800a00d40618aab073a2a9c0338273010e011c5518001154600145558087073a01fc0618aa7009a26fc01c806704e6011c052805f000600145558087006a0e7455180c3008e020c35e4003805a00f40428a2b0342016410688b100e224cc0f280530ba207a43cd83f900f6000c017801d050207ea00ec573012e2944014809b1386031a000c165112e0814042807d038a0084000801507220d544928057003902160168005018609cc102802106aa081435d80050186015c1028005005216dc35888770c6612140f387f501fa1962010c9bf01ae1cdc16e83f2803b00140618273040a07142b8801d004209642c685e8810700040618273055e0bd403e8aa9041a081419081c502020d5412c876f00ae241a01ac035154d01360338005008e0132033caa3154e26fc002814102362aa2023c005008e2a8c03381f9078a05042868aa880cf21ec0418047038a2aac03380050b6e06841764067800a2a0403387b502960bb2023caab154e020c002887b14a200c45068a111456011c19d833705da051c05584410ede2a8c52880050032050455485710a4e1b6c35687cd114a1b8c0ac88230669020e0618004810300d4553405d94a2017202cc88500b101fe132884880632a04018400b800a002a03cc61d05261502039c7cd138e26ba037c00500e601bc03c81c50f6e2a8a03cc34310f60cdc5558a510f7d01d635381f480e70d0c43d80e680df030c002406d924a23ac1c6406982b622ca031cccd009e341c12240398072001202ac07100a9014e05980da8067289c54086e4801f003c0088301017900a63b78767053d008652883c51429004e00480330a32311c1268537196d0026551800500122a0440c8a51038a00fc6708cdf0d1a01a400280091502206452881c5007e338466f868d002621840298a10802700140048a8110320e7452881bf038a030c4ef803f14ee29ac13285710042004403186490106009405181bb008a00a40e88012804300140048a8114fe20641ee839d14a206fc0618ce119be1a3401684ff0e8a0bb403e8aa90cc2225c3d7802080d32aac4308053142100965538aa90f9a00942254067950222ca031c153154500260048aa280b3059404f820c8097070c0e28a51141900f6555849f03e202e41b04009807e00140618009009619c4335803d00c5012e004804b138200fc4d688ed0fce1f142ab400980b2002401f8aa9000a019c3dc881880cf001406181ba801300fc025850d1382124c004867109ed019643083a480a715c41ee80e90a4a288c42c8ce100a6) (ReplayFast.packedGroup 4 0x3c1328a51004610ac12881c5000e00145558001016e009418080371545003e00788611555003e00788610001003e0028027018621ec439800f004a2a8c002802d154e030c1328a5100ee14c2013c873000a030c3e54025800a004400a82ff0e89000e01f8002804700fc0184021807e017200fc03f1419001e01f8006803700fc0734017807e1ce2009c03f1421002e01f8a10801306dc00e4003811e00060008cb7000a38ac555803f15463334031804f1a0e00845548ded154e00945408a7f003a351c73481c5038206dc0df8009002e0e7406180131a36028c27f8c4700da1f2c30e807900161a0c0a9801b1c7e15c4470871312a237540fa80510662007c37d867d0db60e54365800310d20b1401189631d95009601f8025154e27044d6866b0ce2095403583c4804b2aac0028aa70fae1f543ed82fd14a20f14296876080432a9c2f984d71546008400281570cd619c406180251346266400c89d908821dbc4908aa7016a0eec36d83350d5a209c39140258ce219ac1dd803f0ce22944506850d078900860db801d90320012001c97b06ce249a000c03f0002011c0028aab14fe2a043b080c314ee29ac3308b15154618a409f81f513b200942934001808e000c0028aab010e0e740b28a2b018609cc01c80010086016402a804b00ce))) (q (ReplayFast.packedGroup 3 0x29445138012802b02045518005001e006c061807502aa00841d989d9134a01bc0154007800e000c00280231552009c55387d7016e009400a802905122a8a014c441111a054c5514027954e271c0028aa3004a008c5548265004e0ef43e1802914fe0052014c7591545009e0038002802b0054037803a804b001c0018005016e277c55140239546001c0018005154e001c13283bd02ae27740394007800a001c1328aa302aa0a242f0850314a200ca003c081000d002e0078a511272002a00cc005038a1ad40344007800a000455580070ec20cec037815b0046006455140239546001405b800f0041001e0028001016e) (q (ReplayFast.packedGroup 2 0x15c400a800d002200640b885270602003c0108005002a00340088019000e030c03a85710602006c555839d00b61c8c2fe86c50d2e01240208aa7138e003c528801f002e2694340800b00c10086010839d15562a8c03283c101d22aa423e845103b500862b8800f14a2011402d818c803700340088019001e) (ReplayFast.packedGroup 1 0x15460014000862f0002000c0044001800e0004528800f0016289c009400b8d6a071400e8aa2800f0014061807514a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40080000000806000a000000004000000084010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40080000000806000a000000004000000084010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40080000000806000a000000004000000084010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 91, 122, 157, 159, 173, 174, 183, 215, 226, 229, 231, 235, 243] 0x808a40080000000806000a000000004000000084010000820000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
