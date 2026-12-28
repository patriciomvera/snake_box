import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c718a7)) (.fork (leaf 0x20220438861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb6565234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722d44a835) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc6d8623e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x111197) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbf57723a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d239c728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10218428821) (leaf 0xce595242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c53867)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba56d236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161f5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d638c5586b)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1141df)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc59833) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2744888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10815d) (leaf 0xc357f23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x112a23)) (.fork (leaf 0x14227c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f89d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb8569236)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c23827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x10616f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc8589310)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f43a85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122894)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1d239434865)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234467851)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbd5732e4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x121812)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc4d82302)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4561234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1101c7)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x11b806)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ea2d452895) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1111d3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc758730c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf61d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12e25449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee1cc33863)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbc5712e0)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcb58f240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1a433847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x18620c21803)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x115195) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1422744d88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e42c839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a16f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x120890)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xf21dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762dc59893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11e88c)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239462865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39833) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd159b244)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11d80a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da39471865)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcd593242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xee19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x106a0b) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b4758ab)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2022043c861) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10f1d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc758723e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a432829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3ac728e3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c69897)) (.fork (leaf 0xf61d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcad8e240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c23827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722844c889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10914b) (leaf 0x14620c11803)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c6786f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8d6a236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1540e815)) (.fork (leaf 0x15229c52889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x120810)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1a433827) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021f43683d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd0d9a244)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1b235c6a8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121892)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15222414809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1101e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e25c4781f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4d62234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19426845)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1111c7)) (.fork (leaf 0xda19431845) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb7d68236)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ea2d44a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x10116f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc7d8830e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d63346588b)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1de3ac738e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x122814)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863)) (.fork (leaf 0x10e1b1) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436869) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12222408809)) (.fork (leaf 0x10e1a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f871) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11a804)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c658ab)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc9d8c240)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1101df)) (.fork (leaf 0xf21dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10215d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11d88a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d452835) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239c718c7)) (.fork (leaf 0x2022043c841) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3a11dc23b153d11263978a630ead10f64f68a050873207c4ec443585ea2c04178442f8e5e2a82215c2830a9d10a62818aa0852f0a5c1488258884f106421080af08aa09b2212c2790d561a8a20ac35d06b209b2209c1b5153110164aa895704b90fee445888504dd0f861f3850887bf23c41ef423b8476236c1efc8f304dd0f76084810b04d90f6e45688b104b908ee54f88d90476236a1ecc2fb060209b21ebcf491eb10b861708d8887ab0b846c343d385c236121e8c2e11b050f261708d8085170a2c65043c78516327a1e0c28b19390ef61458c9a876b0a2c64c429b8536324a1d9c29b19210ec614d8c8e875f0a6c64643ad8536322a158c2b118e90eae1588c7287530ac46384399856231ba1c5c2b118d90dae0058c6486cb0b0460843638582303a1a1c2c118190cfe1608c0a867b06845f742b5856a2f7a19dc2b517b90ae615c8bd085a30ae45e7429997820b4414c8bb286430b445d7431f952e200218dca930d650c6653083158ffa264a189c3cb01f50bae1df838685cf09c417642e59b36367413942e19afa00046bf42df8ec61d943b3876904de228c4538aac85bb06c454c4151952a1b240a842d993fe2a6402b42bb92b2256c12e42b397ce2fa4047c609011e2a7a158cc6904f231aa14dcc870d923222146cc7715ce31e2145cc9504fa325a144c64515350a1e62a8c5315be30aa077c0eb187d002e0058c4f187e069400582ab0582313c0778c011822308c00582c10342313c0778c51186e30e46158c1f181e0b645ff41a5982a2b7460b40ef987e2fdc5698bf880170b7407782c118260aac60282bb17ea0ad45f281a505120a2c146829b050e002c7ab8f5516e9002e0058b82850f0a1c5c8429b85622e6a146c29b17510a2e1468bb885130a245e441a585662f5a077c2c10556068415a82b9184e30a460a8c17182230046018bf717e22f7c5e880ef05320a2c5d88bb3175a2e840d28b9e81df2f040778bba85bb0b0415581a1187630f461582d31846304460182d997de2f9c5668be885a730ac60a8ad9182d0b461688b9d04ea2e7a168c28b17410b06603827b18110aae0d082bb17e5068616082d105560a641458bc3178a2ef45d88bb3175a2e840d08b9e85a30ae45e942c1856a2f8215dc2bb05720acc5ea42bb856a2f8a15ccbcb00062f3215acbd904ee2f6a159c28905562f1a144c28d05122eda146c29b051a2e9a14dc2b105362e62158c2b105663d547a98b728567002c5c042b1850e2e3a155c28905322ed2144c28d05122e92146c29b051a2e5a14dc29b05563d4c7a88b708557002c5bf429b850e2e3214cc28905162e8a144c28d05122e52146c28d05323d447a78b6e8533002c5be428d850e2e2a145c28917260a2c1468f4d1e962daa146c00b16f10a2e1438b8685130a241458f4f1e9a2db2145c00b16f50a265c48287952a2e12005ca9116ed00260048b2100150a160048b1f00150a0e0048b1d00150a060048b1b001509fe0048b0f0015001e0048af7001500160028abd000d09f60028abb000d09ee0028ab9000d000e0028ab7000d00060008ab5000509e60008ab3000509de0008ab1000509d60008aaf000509be54b8a93155109b654a8a91154d09765498a97154909665488a951545095e53a800a847f2064003423d902a001a11dc813000d08e64078006846f202c00342358fa2000a119c7cf0005088e3e68002843f1f2c001421d8f92000a105c6d3000d07f6368800683f71b3400341f98c6e001a0fbc633000d07be317800683d718b400341e98c56001a0f3c5f10005078e2f7800283bf17b400141db8bd6000a0ecc5e1000d075e2ef800683a7176c00341d18b4a000a0d7c5a1000506962cf800283431674001419d800e166c002419b800e16640024197800e165c0024187800e16540024183800e164c002417b800e164400241738006163c00041698006163400041678006162c00041658006162400041638006161c000416180061614000415f80121604005415d801215fc005415b801215f400541598ae600220abc56f0011051e2b180088267153400441318a960022097c543001104b626d80088257133c004412987c20022093c3df001104961ec800882470f5c0044113851a0012088c28b000903e6144800481ef0a1c00240f5850a0012079c283000903c6140800481db09fc00240e184fa001206dc27b0009036611e8000819b08ec00040c7846e0022062c169000902ce0b380048163059400240af82c60012056c161000902ae0af80048153057400240a782b60012052c1590009028e0ab8004814304bc000409f825a000204bc12b0001024e09480008123049c0004089824a0002041c123000101fe058800480f702bc0024077815a001203ac0ab000901ce054800480df029c002406d814a0012035c0a3000901a6050800480cf027c002406580ee0002031c07500010186039800080bf01bc002405d80da001202cc06b0009011e0348004808b019c002404180ca0012016c063000900ae03080048053017c002402780ba0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa14540407984ee020403c463993ba12ea2d0c0010b4104d613c83eb027204d22cdc2770b35165601c85948a5b09e4296457388ae15ca2b5c6410ad5132e13b84ca8c6f0d3c5818350869b0d4c568834c8c6b03cc088841c82d709f422b814b037e04fc0b54633831a2b8c0c746318a062a8227fc4ff1541141e2838aa08c5f1c2c54c432b86562a7a316c0010fa515b6142856c8c571e5454d46298f222a6a313c8dd153d053e3648a95029d090600082408c4b09fc49c462384f204d2196c32d153d0cbe1978a9e86670ccc54f43e384fe0f8a198c331153d188613b8078805f09d401741b7836e2a62147c005051d06ce0d98a9880e3000c038461f84f21a8a30cc285150118565138aa0801300245424613943e2a82308c797153517ce5128aa08bdb288455045018a022a822bac2770be50ea63cc8a9a86871e4c54d42b98f1e2a6a0d2c0090ae902ee1d480bb18ba0a1c6298c5518be1a2c61f8c43185e0ae460a8289182d02ee2f68343187e06942f680bb057230c460c833f0b6e0acc19d82d10b9e0c845d58ac1175906966158c2f034a0ae205dcc150176305a2aece3d0aba38fa306ca9b0f21159654d87a70ac9182e5508a630e5e164a304c0c3018209622ffccd70e1a33622fec3f104b117de17682f104c2017413645f593fe17c64ee8b5713a9173e2e78bbe86870d0c62344bd897a3c722f7c4bd1e3517b61a18c4885670acc5f545b78b6e2fea2f5c9f513b917a677b8a011df1179e0a080c5040d0c0e6f783031be106c613b81b08bcb349c3b58d288bc738f447a8e3e8bc3349c3b88d288bbf1c440ee826f0bbb001413645db9ac608c46b045d99bde22346f84089870e2b5c1c840838112020c16e45d793d216722eaca9f082a174e54f839b066506e60dc8a988ba308c43d98a990972015c16e45a9829a1ecc54c44d1871a2c1c1c3404d85260f0c0264377940a161c4ea436b84a6149c20c436384a6145c20c435b944a22bc54f4349896a05c42464231953608c43dd8a98867b134455042d395321b1c2b842c186ee23d454f42b187da124c20c42ab84ea16a214dc3491c510a3640f89e710b10a2e36087650eb5041607f8ad1020906861ad8357155503be6f783111be1002e14685d105160a6c15a8c8505620d8c19e800b03420aac1608c6518a6319c60a82d301de305c62a864b17d103be5f78c0301de305462980e717ed03be6088bff181e309461b80ef18950cf619e8c1f06d60a1c619436386d60a1c1b18c37189a002c63345d1994a32ba146ccc1197e17441468cb08ba30ad464083b3078e0eae6528cac856b0eac2e88343189a0ad41b18c388ba3318c1a18c47187e318462a8ae118a50d0e15a8c3518660b4c15cc29918350ad614c833d18410a661a185d10ba60ad415c85cf0531174e1598bec8ba316dc5fe45cf9776016c5de40079ade001c6b845cd9b5200146d545cb9b6e0aa46dc43cf9cf20f3c73b451b9dda27bc77744bd897a3c6428d8f16897b12f455045c99e720a1479d43659e8200247a14363867a30941b285b70556300219ec3630b920acc19e45c98b6e2ffa2e3c3e5084d17160a581bf037116f654c81c30096104a2ddcd27043634a22dbcbf7013a2fe22d6cc5318aa1a5c348826e8b4f37a46fe8def1be22c32224c86710be267201fc5b5152200fa0dac6c70f6611220d8c08500f1029654c81b1014a06d22d2c27b04d9168e5508a3b0e3e289a2d0c267054609022cfc91112162ab22cec9dd16b2275a22fcecb08be3b322cdc8b50bf617ca2ccc81f13ce276a2cbc8d7153d16560ee81888b272a8450f8b5d144d1646033806b0405163e03f8075040514162828aa0809b0f64136804d086916365508a61129a287a189c2d90625162e4a2894704b916260b8813d037e06422c3c82b105a09722c2c49507de106222ac45508ae09b22c1c40107fe09622c0c8a1115609ba2bfc8d9153d15f676589a91d9915ee482890904dd15e64f3882513ad15de1018ac9040d15ce09f846a8ae31c2454c456f8d321a6c556456b8bf619922b4ca9909b612d425f82ed036203842b3c0a504d9159654d87370f2112f678b8f19097a28fc54f4545895e15122b1ca9b0f6a1cbc3ca45618f4e1e422aec8fb11f209ba2a7c82512b2275a2a6c527065512864fe84a08a9725444a7825c8a930fec429454799ba33ca2a2c27105f1134e1f384d283ef1fec12e41ef83ee07bc331454388ca2aaa2a0ca9903762bac209453f932e2d444cd453388da214a296c6ad0d4514a65308405132d0a0678082811e050d7e71e835f1c7d148e7658ecd136626d4137450b84de1f7c46f44f39c223892274ce8504fe3a1a271ca0513c1136679184d889bf146428144dd87da140226dc4b505e10a0e1418f2c89b30a0c79544c5898a2a7a26bc9a313422ab226ac9af1559134e28b850689a3141c57a84fe899f08f411f884e899b21b44328852899718ec2f944c78a3a1412247ca6d091d13161978afd066112fe54c84b50825116676584591d9912f678b85291e3112a64288b55109d0a0e79382831e5112864f6881f08fd12764f6881f13b1125e39c873704b912462028a1e891f1b1c3ab4471917211c2245c7350e660972243c7a70c7e199223fc94d13bd11c645b825c837706ec54c446d910e2224556446b883a2bf420f445b9236) (ReplayFast.packedGroup 6 0x92c3dfc269048108e611c89928f7b0a943ddc3bb01111ee6059826c8f630c1c13647ab9d8a1b343a487a59dae3b6422c8eb71d7d1e7604687848f333afc76947978d921d7a28fcd270eea34a2215c51f08550b4670e8e311c8d0a6630b8756850f0a6414382d08f2b37346f141c799ae071c66c436f9c7a0dbc71f479384da1b8c01b818c8f233aac75f478d8ef209ba3c5ca1713ad1e264f7878083a7074c54c478799fe341a3c2c14304011e0e69387791a5115ee71e857b1c7d1e060a1841e83f71d740fd87568eff27b44eb477d8fb218b23bbc2a7054209623b9ce151c391c3e66b870f19b11db66c582551b191d9612582588e8b362c3f28d8c88a7114c3a246a58d4a187a0e9c6c713fe0b4c0e9862e8ec71d8c3b647158eca1c523b8c7e305191dbe30f825c8edb1da4556476b9c6a392a3b0c0550ddd09ae13582408eab27fc16947539d5e1d467618ed68e9b0f0c04442c1858209b23a4c6610b6e0a0c33783ab09b20f1a3a2c45115551d064f689ff13b11cde1c68b0907111cd66838d1a8e6727b44298b4910a918161fd826f0fc20a322fcc5f90ae9142e4f689d883b3279c3f1885103b2216211dca9f04760f7c302850a8e5316c4342866a8e4f14742804723892a0d2238bc5b313e6214205fc9130b66181c3d58664817b02f405f82588e2b1b043af471393ca277a0c6c18d15ca064a388ca9f04a20d64199470d83ca078436c470b8b5e0aaa384c2290c551c1e1f583e904b11c0609b814d0c451bf609b816d0c451bee30186830cd1073649f894104b907260e481cd08291be64d289a704dd1bde0e180390c651bd64f489e08bfb0fbc2fe46f382861294129836b1622105a378c24704811bbe01980bf02de00ba269c4d315411bb609f81908dd72a8428c81e10a011ba60df81c308291b9e25281430dcb0624576818a8dc706fc0e1826c8dc3023419546df87ea145c28446dd8452158a36dc0390386063a36cc2ad055e096236bc9491296097211ac7f70c5908ce10e82331325087e11a821f13251b567258e4d06be38c47098e1c8da73a9c75d43d19d3239b41e846d19c86395a367c3af1c651ade70c8e328cef3864716465f9bea3822003c0071bbd19766e48dde8b9737246f243c98792172a32dcd2d1a8119163228d168cb3340c68b46559a0634722efc5df19e50e2e1c58cce8ca732d4667465187163322327ccb51991176e2e6865f1c8917361d7865d1c5d0ebe1d7865b1c350ebe19d86591c150cee17285db1bed0b9600385cd1bc1001e172833b075e001c6c942e585ca372a19dc64f067619546ac464f8c9a194c6a1464d8c961944697464b8c8a193c68c46458c8a193468246458bbe192c67a45df876a191466f43b587160ed4665438b875a0e2c65b45c98e1e07542ef455f95361ee4324878e8a7b29fc4dd451b94fe201225eca7d0d6d055629e815482a7157c0a94299853219da168c29918860b442e48c5a875b0a641d6851b18890a0614084bc8ce70a0433946618cc219ca366cec91db91b2e7638edc8d873b2476d46bf9d8e3b6a35ecea11d691ad67508eb28d67398c1ea46b19c763942356ce391ca11aae71d8e4e8d4738e472746a19c22389a34fcdeb1c011a766f68e008d3737b4701469987823752170cd4d05c11a266a782e08d0f348c69c46819a4a34ea33fccfb1a1d19ee67e8d108017002c6754679801633a233bcc4307590a6633b8299183919de60c8c3086cb3cc41b243c79e5e0d921d9cf311e690eae7978f34817702ec669432181763342005c0bb0016335215ac321197102ee33b83ab078e0ecc05d82b5190519de1908cbc8ceb0c8465d43659e660d92141cf25050512f678a84bc8ce73c4c25e45ef9e2217ba337cf0f0bdd0a0677582808cc33ba414045cf9dce173a2dbcee50b9d13a677085b687ab39d41ea43d39ce60f4a1e7ce7109d20f3c73f44e989d23a3232fce2b0cbb385c32dce070cb337cc2edcddd0b9b0b946e343c19b320f021decd9707790ec66ca83b08b9736441d742e5800e172c2e68d8f05ca367a2e6c5cd1b59172e2e58dba85c3357c17043999aba0e6219fcd5b067d0f266ab833a800f19541e480071aaa176c6b24007800e35ca32acd3f0ca734ac328cd150c9f3404326ccf10c97336c322ccc7076b0e2c65943ad98b20b421c5c5c90c8a0ed41d68c7b18ae0e2a322cca5194d1726620851b983230b2159cbad05650f5e5d582b286cb0f5c1b285c91e7d0d961b28f4687af0f5c28d85c91e79146e1b28f4485030a0477f851b1de90a061408f088b9f173c77e851b1de5173e1408f068b6f16dc77d851b1de116de1408f0487ab0f541e78e8287ab13a474843d387a60f3c74043d389d23a3a1e8c3d1079e39f21e8c4e91d150f061e083d105ca369a1e8c5cd1b690f062e58dc2877b0ef41e082e51b490f062e68db2877b172c6e043b187620ef41728da2877b17346d843b18b9636fa1d7c3af07620b946d043b18b9a36ba1d7c5cb1b790b8617083af0bb635b21d7c0071af50e661ea83990bb635aa1ccc0071af10cfe1e9833f0bb635a219fc0071aed0cee1e8833b0bb6359a19dc0071ae90c8619083c1017631fc1d84321994a32aa168c2d1077a0ebc1cc8c7c85a3329465442b3867e16dc159833b05a20c842e7435b8a3214ac293835a8c7720a41e18386850b))) (q (ReplayFast.packedGroup 6 0x81c56782088397072c0e784149257349c10a8d2886632a7c1988acf066524a63da82b8924f2a8428c85008d031a046898d1e83d7199c0f58664911f191c32482ba8d7b0a2431446b59bde22a46f843d587aa1af21d8c3d50d690cfe19f83b086430c84672483b8176339a35ec83b0d7920f641d8eb087830f3c7218e5c877b0ef43a283c11bad20761de8dd28f9f0ef46e843cf879e20f21e9ce6107a513064ff84c1153115a644785688f8f27fc4a687c68f830a843e046e1953e149c37040b7816e1f3a3bec81d0ef9208e1dd8293071d1efe0bb8822862f033418b83528e0305b438042a385461efa2dfc8270b7d10960b98424910311a4440492587de092c2d046538cea194a491ca3d0be5248653285f2923f2a842c18500923b01541764915828607fa3dfc3f90f7d243e72f83d2920f254c4a685008f9b1f34550490393da16cc42847cd915e28f438f87cc8d5f1abc30f482f929a2a822dfc5bf105d240652486188b570fcc1fa8258855716ac15548ff87860e4a212c16702c61c6c21247178fc61c5a47ec101158a040a359c6b30d690c3e471830f1555177e1da85df0a8e071c66148f99c8e23de41e8e5b079d23d647882b891e701d403f820491e31cb4395825c91df315408b8c5291b301bc46c48ed953608a4475c343168a18a2187cdef061e37c2471cdf11bde0c2a46fcdef161a37c2368c30b061e2aaa1e8c6d107a123761e580570205236e55584ad038a104a418c8311be1236603b82028f3f2a6c3d7879f0c55235e4a889d491ab0e6c54f471d95360ae459986108bf31c7430d85f8862b27f418a48d381f209b2468c20100e6081a467cd130bca346c69847538b6e20ec3a948cd9dae16da2d3c5a7100d17162e28a98919700dc0e181948ba3147428445a98b521742464cd271a5217843bd8aac8b8f149c12885c6918f34dc6898d1a918b0bcc57f82f09183147c3c1826e8a873b2c766845f0a8522f604d86209103119c13689b3110122ce7258ed71cbe3b0c1e988ab90763aba453c2710699038e25a82dc81bb038c06e820091472be4197489b8e5e2994515489981ee09b244bc0f3061209b244ac25104d9224e3da87569123015c26d4879953221e4447ca99009e12d4178805f097d222e3d186070cc922263928a3d1455221e3978a631455220e001836904d906d604e81b49103000c137462d8ff618b243fca99036e2b140dc487d826e21ee112820090f3015c2b44877861a2aaa43ac9ed13c121c654d82310e5e0ae2076c0ed04d921b649e8a611455219602c8041031d218e07f806901f5217e1cf8736909b298c309484b82120264080484992360e420eaccd719b207540ee826c815b08040568204821b04340878aaa908f044c13644dd9542145c26e484580ee01bc0ff44919542298c24848439532052c0df81b6902309f413747e985120ea23d5c7ff161620423b6c90f12322ab22f4c5e90f550ad61eb8cc5153232c40e382b5199a33823a4c5e90e911ace3f486b287a31db43f483d089d317a427443cf8fd20f3a33ac3d70ce90f263a283c887631d141d8464d87ae0acc3268d46877b1d141de46998e8a1a62190c3d7064121061eb82b487170acc1eb838a81770f5c05d43af85661d141eb83af1c590b961eb874505660b92003c2b307ae1d14003464587ae0acc322464b87ae0acc32545cd85661d141eb85cc86770acc1eb874506763822328c2b307ae194241fc2b307ae19346a045df87ae0acc2ef43b587ae0acc1da43ad87ae0acc1d6428787ae0acc143467f801619fa33dc00b0cf51b3e1eb874505661b3a330c5e90cc10a062f482808ce717a433945cf8bd2173a2dbc5e90b6d1af63b686bc8d6b1db435a43d38fd20f4a1eac7e91cca0f5241ec76d1d3920ee3b68e9e90731904321825c8fcb246430c42558fca095454f48378c82190c15d483584da1154128841a808b062c0228190906709b422a824f083520be31e870a8ff30f2c08080ff0136014c12c42338e561cb454c87b30d8e08cc12e81d105a51df63fc877c905322cc45a825c904712c40a682dc903703d41364819807608943734817953e105426248159a4e0864694481395421cbc532861290230e7c1c6480f953e0e7c262480d98aa1a2c62942d1953e38541af82d08f1f2a6c3978a9b0f6a1e3a405c2fd05fe2aaa404c3d904c60bda3cec5270f39201e6ed8dfd1bfe20161818de3100337146e647ff873e0e3a3fbc76d0fd23a8c6ed8dcf1bc637fc7078e211c6a392c72f83d31d3e3abc3f88eab1d3a0f3c72d8e471c62387470687f39bf237ec1818dc50cb91fc62f48ec50f4a1b3433985b70fdf0a0c33784d90fcd1fb63ac8b410ead0a663da872d05311fae40f89da8cf3279c4ef400b87ae19e400581c71985002e190800a8edb3a4c4a98e9487af31dc0a28c7885670acc2da83d68e8b1d143b68a9e8fd339a448d8e668fcf3cdc1b247d78286062a269caa10a6e134a376c1bf0dd91f56531894d14551f4e1328359069908e611c899a8fa309c41dd83528eab1d5454c442584ba152c36284248f9f014c019802e8f9b2a8453285f28a77299429d83528f972a7c3f286070afd01260188049005d1f26258848c8f13279c3c4461790ae21642da89ef0315132e30b84ca8f8f27b44f047c58ffa267a3e1c9ef10a50a164f582848f83) (q (ReplayFast.packedGroup 6 0x290e55085ab124d1bd64a186f49267387c71889331486391a56bc6c50d5d2b5604c88fc95a324ec5684875929a21d2353c6a70d76187a569c6c1136a265238fca3d0e3d2b4651c8886959b209c24b4007800e0b9432f8acb86063712444c94d14c22222564c13f07b92b161878ac38cba197a55cc7d90c591fd63fa8ab895832a6c3928628957b298c52c4abb8276188a43ac81f10e924d63978934957326cc4ca4ab78e5a2ac255ac27b0df1075e0eb866895671ff45444ab18c362552162c2c50c6508d63ee8234955f173c3f74aa992261f8c4284aa783c21822548c36f04da0da671e83691c7d299e4f3881f13c1220e0f089b090db22bc43647f39bb6373c6f187f284133aac76b8ebf04121fba2bdce3d1c7e0dbc441857a899717ec265457f8fba15fa2dccd27043234a2155c5b9055609724d8c1370c450c5653683148e4f1c9c55049ad935a26c45564a5995220972237c46f153517062e0870a94870d7c70946d39d6e3afc369466f8cde13624b6c607017e2a4c0c5446f88de12d44b68a98942b08a4314446f8e5e11ba41dca5914851f9e53387e68bd3299c2f445df94b228542ef42b39c0a296450a82b28fe3299c3f847f794ce38143fb474994ce1d2232fce050cbd193650a8a590c991a8670286a089e73814279438b942a0e2a1d7ce05142a296441d83ae800f285452c80068c8b285452c86448c97285452c864a8b9b381452c8a1510761732328ca150ca120fe50a8a59107d0ed650a83b4850f2854143454794b2151a33fca590cfd002e52c800b19f63442367ce0514b2285441d86ce8507299c14144d994ce1362552ce051c192a8e52c8cf8953b296467b4a979c0a383a54ac22103820642271c9e71286207c2714a93922616d43324a918a9611e6362899288df11e4237847d08f6130455081430a322a0c19e86eb084624ec29b8a6f163226741398241077e18241c34a8f8ffa2672546c3c3070d0e261c48adb07212a2e09c8622951329b44984a87851218aa542c035138d2a0e0a1851908312a06304838686770efc1c342e594b2381450a82e50cbe237c19d47ef94ce19cc3f74a7f808e01041f14a7d9a6633fc32c4a7b84222aaa53cc94d0be929de4a6860a94eb27bc4eb4a7393ce250c4eb4059822603141364029805201642a04a7180f601744694a6b928619e2534c1431349237e46f8dda94cf3c7c5378f208cf7296467c867a918f34844634a5f846218aa0e5caa1129a18520e4c1c903960682336c669164a19b252ec28907860e1a10cc219042a09b252dc2a905120efc1c34a5999da1cc46774a579542145c28047318e622a6a26ecaa10ab61372500ca01124d22866f788a11be1281e5508a0709fd24164898904933f391c4cf4a5587462892529c26704b129464558ec2949f196c1e44a4d84a6145c2104a498cee0f4219ac4150669291e13382ec948728540ea88ef0bbd290628c8206947f0e3c585838c944f04fc0c74a258786288e05c838e91ab22bc46a838e944312d415282ec943f20a454f4a1987e2182250bc91b07210eb61d68a15982a0a2460b4a138f9e379a3c0c4950f01284605c838c941f2094413825c9417023c1004a0796261412501c3ed124d28063988a9a93b70f64107880a901b156c4a443ad875a0a1c4068c3e920b16bc42b489593fe24ec4ed481186d22414408442784da0944213428f912a1054147826c93f30d7404c863693e72a6c3d1860c851f115414749e595361c9430649d3867e34c46a2499f91ee3aaa3a2c2d111ed176e20a87d3069e026413643d78d8e267a1e7c32b00ea0cca159c83b079e0f5c3a282b30bb6397219fc83b067d0f2641d83c8873320ec1cc468990761a22170c83b05c10b9641d82e4800f20ec003433b90760cea4e8c5270286105c5888418939f298c49849cd84b204e44e64811902209b24e6c70708aa11aa4e4c94d13fa277a2f4ceb7107a3b0c2f486cd1d561d24751857d1dad271e0618051005d1436286851312ad2716289856c9383029c136406d86a601b41a545a79bd2169a4dec63f0f461e6a03cc1e5013601e24ddc14108ae107a3f3ce1d1c6e1ac435986bf0cc20a0c3f384d90cde16dc76b8ec31156243c4dcce4b0daa26be2f18e288f0f34d446385e50f0d26ae02b8104934b149c100495d93de25744a984188a2b14542b649a393262d844ca46d39da63b542be8ea30da52686765898f9d9a26d44bc498d9bde37c407787b090db28e4436498b815e10824c4ca9b0e5e25924c3cdef0b0237c24c2c4b91303015c17647d58d8a187a38fc71f0fa925fe260846f13b925f64a689d48d2714ac28b86148d1b1a3434985228ed3295c3b4875a9077354c1148d50817720ec05d897b199902ee05d8ce492f7335c66c8cc515e6330a4bccecb11023b323b7c6430e151b5e36b876e92e31ecc54d496d8f661c724b5c52b14720cba015c02b004f009c0c9496595361ecc15c464981ea0caa12fc25f0481191e323864904b9258e02b83c305d9255e0e281c1155525562fd8574929700a402c81b292930eec49649479962194c6708ce3038e330c327493987861ddc1c3492d852624b2004ca69001124de5378537132524d63da863f0f3524ce7238e490bc638a433b49318d8e27fc4c9492f85b20b72496c39b07211a0e30186830cd5082676985ce839f) (ReplayFast.packedGroup 6 0x47462944d9850213a414185ef076613641b24421879601f21d3c42115ca106a115c4a30a220e9c115856c95c71e8c41c86289253191c4944885838601c23efc7df110a215a56bcc53023e2c02568c54b0be1295e12e81af0ae1172615485c8948309f44c645a59d963b34291846908ce169244ac9e71129288e2d6800694231b244cd496d877e288a4b2cec30fe21b347558ea30afa2c1a4aac3bf142122f641e8ec289a30a241df84d09077150c1168862900716ac52b47e78fce387436a8ecb1d9a38c44878469136a22ac2bd899f0fe1199638d8ad6883b1074589841685d330ac65882e90a8e001441d41d783ae19923f9c52f08511eee4da8880824732c454c8cc5038e048a171c31b13b227bc171405980b213044a685f08eaf13ec27382008e1f0a2415c4059954201641f385370a3218c45958a990971055611281548ddf1b8c0c6466d904e23c21a9c3bf00f900c65508537067900be0d08352805700c4015802e8c47182419d45fb9a920e622e4c3bb070d145638c87a30c5514262a883a10a29140e47887b50e3913c60a18a4089971ecc478871c89930efc1c744c38b1627721a8cce115390c6e4ec8b6313a90ba66158cb10a8e177c38785ac85c70f9c54142998a3a140a0fec5c919b1069e6fc8aa480b30164550894d0c162a6a0accaa114c6122c2c941558f260f7456a41238c9e151a02cca9b00b21304091815502b2050c28c867a8247130409182a90a32050c33d415985521eea0aac5f112a624ec4a78951150627bc4ec88270552283c13b8af702b2253c0b78a9902aa2cac26f415995fe096426f816d1532055647887b30d8e29bc4b281db0ead04ae0f081e504b1048e02c87bb0982048c0a185190cf5048e02c8a9b02462b1c3778aff0982209c2f8854b0256137a0a7c1490df904ae13b8551095a055c297814f0d9206b45378299017204aa0a7c4ed09d62bdc37e8258825704344d5412382ae130454c85f512a624ec4a88a83028614644f7812b083627642618a0f099209dc0aa8af7016e09640f086230152053a01ec1e115f900ee01e803b10a1016654d81590bf601640918953129a0cf20accaa1129a182a091c0590bf614640a184c1024614240f081e50fe61ddc31d8af70c11048e1dd83f307ea18241c382e30eee01f604d834a80b32a6c2fd805900fa254c4a686eb05d2254c1dd8af70c120e1a03ec81f15a213044ef89ef15060fcc1fa83bf0c120e1c174405995362d042fd8ad10a3213040fe82a9054e0b8c02c89ef13be254c4a689070dd612f202cc4ad158e0eec29781590a32050c541841709e216ac060809b071a22f41a8807d0226048c37184cb117a01f404d835102261b8c04789130c7e01640d381070d1619b433582290b6a062202cca9506360162265c751034e08b418d819083fb0eec2fd838703fa254c4a68af70dd618220fec5fb07760e1c1448b41158e2a6c56885190286130406080c30b56106457b89ef0c12277c13c81e10dd61bf4412882703fa283c24b86c9035a05244aa8937013a09cc07e82f514e20d4225ec1e50eed0c6e1138aaa80b301144b6820111a2081c030805883fb1ed45378825104e23c42658a0f14b21b143ea82730ebe08e439f81fd063e0c6c25e880295a313045798ad105520eec1c380c1018616ac57b86eb0c112b6640f8ad8954f2b747664a7d877e1824268498f8e5e1c72418c609117908161018ae30409201e2a38d088bf72a6c2fd8aa1129a182a2fdc4c1028614642fd881f0cf717c4307c95d13b117ee2608e5315362d0428c81431a7a30ac1d68947153a32c442080bb154634346898d1f0f0e35241cc81c7167e331432785471a1229f46a2833f103a19ec34082e1077a244c76f8ddb07762b1c6f3869b100e2a5c35085f11276253c4a88ae712ba20e46e289d911da37341548827141e378c47884cb12aa1c743148c3f013a183c11887a30bf603ec55288311d463adc27784ed09d63c3420d88d1131e2c7a418c95309be2bdc55347f38cf2277c4f784188bf71fcc6fc83c901de20c42fd4b438a8e19625a0cb4115350dde3d9871d0e561cb42a583769683130410e8b3f15311ad66f78df10d6a22945564b3f8f6617d438e8953127625443968a83141e25f64f789d8902338f471f836f1021087654c87b3154208744be4a7794ee2a8259ec4e9167717bc26c4b399b9e378a408c90910212cd66fc8aa51c390c1e6f783071be1273e3f98aa4843b2a844a68a99139e087453186c70b26122c0e885708cb7098417d82f48bf717ec61583ad0c9e151c2b5866b0f4633fc41f865918a6196c34b8b318b7200144604b2d9a1229f2595c73116532a6c593c7b30e392c8e00285ac961b22ac7868b0c96430cfc6848d4514fb344c4678d1b14f92c7e7148e23161d2c766a2833e963701f43104b1986a601b44234b1184ce0d2a587ce350d621b54359890f0d7e22ac586cec3160f3b5c581c5b70fdd2c060908aaa95ff078457ec1e509ee2be657b825889bf254c4a684de808f070c023863295ef099c120496d8f4625b2579c93b0cf12bbe297850f0a091456113851495d314640a184a50b561062573c95312762b862528a828ea3030404d80fa8e931afc45587510e91016602c835095bf27bc5414add88ce11a413645999276166256dc5b110a52b6649d89fd0cf1)))) (q (q (ReplayFast.packedGroup 6 0x130454d81c70286207c6ed802b098201642ad8ae70be100ae6e2860f104e2b442f883b31e1a23c40b3827703be078c4a9893b12520ae447682eb1d4630fc11887b3050e331409186530cb20d443c38b2d0bf62c743e78dcd1bce169c6f1869b0d421de40b780b7018600ac6158863154e1b5c57c477992763a8c28c8953074e050c01e825909be234427885e702da220c537898d0d92069c3ad8b0f0ef21dd44bc4af996fe2c3a2e4c0590b92156c21d846109822a6c38c8223104e2b440b38ae28b932a6c21d8aa116ba22ea230c5c90982079c25a8519028608e208ecc5518a60474230499992a6275249bc2870cca30fa3f9c50f0fe51186477846115ad1b5e5278af909751ae64ce8b371331172621d8aa116ba22ec54d443b9676016635c80590b9210ec45888270a961f02322ca6d16a9172623786b913de13044ec4059898224dc23780590c8a183c2e480c101861b5a57cc5bb15ad191649b846f00b21ae44f784c10c8a277c4a982eb124e1bac0f287770c451ae6260893708de1ae45c98af30b92030c06086d7968216ac0f08af88d7311bc49b843b0982183a354c6b90d521b5a5cac9e7103e277a5c9c93715060fd41f98b930552188a5c9c46f126e1304541895313a91a161dd82310f6a1d445ca46678b621a14333488b8c86222a5c6c8d104d92b7e31f8514821b0434555822d020d2ade30e875c941b255c319493795362a8421d8b5d11772a843978a630395191650d89d48c1f286c2f8451b9bfa1a8225dca4f0bca0f2221dc46f08c50c7e55083e70a6e10a2171c3c90c8a1794527421d8fc62a0a0f3ca99171a0b8c506843b03ce11ec54d87b3043a0b4c18f831b13aa27644a98ade863f088c55b42398c1e27520f3cb8d0876079c3988a9905c62834363846f15361ecc397821d05a6281c28c8a6f120e264c4738a990d8e29bc4c9821f154222ec461851b10e629bc49b8239063d10ee54c8b2715350bae1508af685c72e3454c84bb15361ecc5c982eb0876156c171822311e207443aa443b95322c9c54d41fd8f0620540fe42eb85d610ec5c94b97941e18ec13c8608887714dc21d833c972b1ddc31142eb971a2e4c54c8a9b0f6612ec50e8a1b0be20ae4144847d05d52e4e5508a9915361cbc3d9871c9723263413d89868953244c2d784a8971f1d4412c4b8d88de118a5c5c3bf0f552a1654282588faf08943eb4b89987e0ba25c3c8c10c6f000c2dc4365813618da141c28306c92e1604c810295af2b5c62a45c38b861dba1e9ce4707a52e0e49983d28a3f147c2d64b81903a379a5bece4907a529065208986926b2df454c42e99a2633fc6618cb118560eb43278a9905d2196449a4b7f9bb6373c5898de31b8a0c0c0d34b7d84ba170c3d982d28fbb1f743164a8f867a29bc36389a2878f298454743ab87560f1a5b1c6c716c50ea654d87190f660ea2467c8cf1639222e48985af11152c563938b15098d23fe14988fe926b293c28f8815126a315462985ad023a00142dc4b7b82522aaa5bcc94504692dde143864e96eb37f45514b7387360e225b8ce130d6d26f638c89bc96df14dc27f4b3b88f6118a274cead1d7e3b642db828105060d9459d84e908b23b4a5b6cdc516252dae0d0834e96c729b43fe89a2961f2ac45874b2f9c6e392a589c5cb034e2a942ec8ddb0cb92c1e75f8b1289b33b4c26c43c999fe344c1e44aef8e322c9a313cb2f0c4d2ade0e888f093b7276c106880a952f190455b4a7b9a4e34a42dd8a7a926b32c452783c90f0607f60fe8cd68d4f0eec1c342ab8c86058415546898f4e24d231ec9510e421a9a2e0c8210c7a17021dec68907790b8617083bc8d331a2434c43b385c21a62141c28307650eae14183aa8d432a5c3504ab1952e388a551ca971c410c861908aa2817702ec55143999a960e6254ecce31539200e4018aa0925324a454d44cb89962a6a281c50315352a361448a8c94bf2bbc550429985322a8228ac515153525fe4588ab090eb27f443a4235915a08d22e3c021003a171a4a0c3e502e212543e44665960e2a6a115c551045514264a08664894f129c28440b58512297a03cc0b500f11f064f7897e87d30fa43e047bf8f7e2a625b0c72b12821b14296431f84e60c7a499c93305a12c7e2a58b1e96b32a642e187b30ea92be63bb8af896af283c4ec448f8e5a186c3d9848e96ab1b1444944639536118c32086430a9613042f84b538c1203ea4d6c9ad1d99224e30e889296a3197432f8e1e8cf7146428044639536016426084630cf6209c2f88ab70a9519ee0a185190cf5118e550894d0be1096e12d8240853f0a7c2314b4f8d8a0c525a6caa71dad2c6e0608a85812a2c6a41fc16f02da09621e4c83f079129561498a5488c705bc542446188c611841364b4b84621c72553caa71d952c0e76b8f0d16052d264988838858b1ecc38c879a85870b0c16243a5874a0e3a326c7b30e320ae219fc64d067d2d1e42b8b57109d1c6e362871b0eb52d0628c8b3f8b5614023c2c5190f092c7e5078ab904b91eb648989eb0f5924062d58a828cab151c32a47ad8f5a2402589ced3157f16dc26c493194da1fec4a78930831f064455f818e856b0ad454e4947928e2a72552cdfb15492c1e31f87b50a292c06118861095ff1ecc38e4afd953233140e382e495cb0e6c1c747e593d61eb43f245ef98aa) (q (ReplayFast.packedGroup 6 0x1efc12e883900b61c2a0c2ca9902e209645cd8051030a15022d4c08b153d14ce0428edf153212c40b88a9b0e5e1c7411885bd160a14cc15d894304ea171a299cedf153212c40b88a9b0e5e1c7411885bd160a1ebc3db8acf172616a41fcc9e71dbe1b640b8864912360a141fc839b12363b7c36c84b10ab612041be861504be28b412c8b9b00a216d429986fe87f31f241fc85c88c933b7c36c83890902097c5404605915e2a7c05c8edf073e0efc51f45c7939a0f94156825e8b470f94229846a8adb154c2b64569953e3b7c2e38943176a192419744d595361cbc57f42038116080a1fdc3fb103e2b6c302425f8486097a183cb2510a9009e371826d004e104a11ec8270edd08de30a85a30a56109a105c94d15122a644578a9f11722d7c45b8edf1396082c0b18a9b0e5e24a411b855b161611ec24481cb0a561c743b786431766016c314830704521e8c18a8963078615a44318383012108de45b820b1172272c4578a9f16be2a6c397894d15122a6476f871d0ede190c2d78bb30f5e1edc02d862902e21ea45448a991dbe0a9425a83c3060e24b450b83151326265c4488569137e27d413d823710a626dc45284d4841725344578a9f16be22dc24584710d8a187c4cb8b65129a2d7c23886c5132e3b7c45b88b9157a122c30f820b028a2d3c4fd89f5137e272c544823d0ab6120423a8489039614ac4b38257083e26cc54d82a515321c7411887af00ae0f0c3b68af8847b0a9454c871d046205c402b83c3142e08f25b2c39b1dbe0a942458389028a3b7c2ad848108ea072c4b3836a847b2be411bc237047a216257cca9909b615a413d89b784de160456d453d8a7a26da4e5cedf104e272c55e4adf95be2a6a540c3c315011f5e11281430fae2bb40c4423f847e2762479c30711cb2bb40d948e185120e3a1aec08b06ba0cba048c08b079e0cbc066807f11e6182404881fe8fc30e7c5124625953208c43da85a90786015c2b48baf15f116c65508a9b050a250c3978a651242185445b88b911c22394516871d14ce1ebc3db89f7155a14cc23685af0b620a3431284710fc21a3c354826e92432a844908b6510252eee1e580fc90d709cc43582ec97730f644ed808b04092ede71b86b10d661afc33082830cde16dc76b8ec31156243c1af8e4a976b14ac28e8614976708c454d872f0e392ec64f389d68fb71f6c316451f85c6147c5274baf895e09a417645679c9223da02fc05f0acd2e160458baf04092c1654c86e304da052c43f410982122e124c0c3cb13012afe371887e8ec70884103458582861612369ceb71d5a3afc3698ed9157d091e26082d905da2c14177423f96ce275a03dc24700f508de11b823f132d0b7e3b1889d05bd01ee14b8af680eb01d4033834e80d301ec034834e91472a7c451832c975f2a7c03f88a3175d1e1e6838d210f0d2d8e00f8019013210541a74a0994122d8a5d7c07f00e60cb25d6c289070d014e12c860900a6218a5d5c9ef13da06425d4c2710776261404d8776974f0eec036c27100d9169e1548a728a4314842d34ba59dae1fbe2db87ee9747156c2c94ba1954214641f38500973f026c47e415782ae0e6256ac10915a926b64d68eca973b020443d4b9b84b21b644e34b99922615aa5c9c3e508aa1e0233ec09d0cfa03ea5bfc7a30a4e022c48ac22912292136550872f1099028e05180ab10fd062e114814303152cb6397861294671cbc5804a27882a1ba451342858f5228cc1424a8d903e27bc24a89c88a8f0a9452e433f875a19d466683510c9e151c5968cff1a260cfa44fc2a515191d8e3b1889f05bd2da607882ee96330eec0278b1896bb050422b841a911b2294446487b828621ea546ca8d154225343054a7b94f60c141084a8d8ab61e9c54688ea8e9b156c3a647b186221ec258fc3db163d2d5605480a30839262e4c584188dff1bfc4484b0180ae2c0407f4b4585e21bfe07082ec8a67207c299430784621bfa17dc2fb060d2cee27986a2960f1cc431449db85f60c044ed4877845e06922ddc8ab1c8e3b0c47b8ed71d562c1a184c26305f60be2108cd271a5216ec2dc8211061221da4edc8a913b50c1e13082f681df069c5bf830701de16e452747dd927e1f7259bc12b0cf51c5e4898716947b09cc3fe896281bf037c59b41e395421c9451e81e2966f035c0ff4b0f8f4e2b9a57cc60910c52486550872f12412b9e41c86289577013c1784a818c120e3a491caa10e4a248a4f0c0af03fd189e58080fa8b4f22a40ff40d181a202b21efc26d07b2013c17c423b84760f7c313417982f2169a4bcc0a9016621fa37fc6c90dfe0b72474c6c50c3d22a610b821304d91c060f08700911b22a455641bd829606f23bcc759168a1d6a3a6c2a50e991b5e29a8aaa8d77126c1a44177828215dc062841e81e705dc0f0814d1575036e06d80f305dd1a9635d86a48be7013c18088c48b930f0c54045a782ee09621c9c3bb0725118602b83c312c6223417c443b9286226a0f3c81f13ce24ec4f041e38be62da42f641df954224f4305402b953610ec0158aa116ba22ea0abc123165902de698839880b3209c568402b83ce12e421d84610446130401588b111d2239c4138a58805738a41dd81e709723adc2568ac700b2156c76f8d3d0aa210ec2308e531962210405d800b0b9233fc68586811a26347c154822302ae) (ReplayFast.packedGroup 6 0x1ddc1c341078132041a0f9c2730d7107c60f981f10dc92d066668350966f34f42fd4b219a7a2c82577c02100462bba596c0210046007428b892c964f25342fa4995932e2d9c4ca4b2595361ed43154b159a3e34d2587c5ef16612bfe035807f069d0c6e17a82ef09820c6a57cc02b05d9266e27f86c714de24ec4ff899a957b0a9455e4af1941e29ca577c3bb0b5106ee0a481ba848f0f2c12343d793fe0f5a573c6f90d712b6e4f489dc86370aa414a831a8ba314dc2e849a7898212d44ee46f184ce1bc2134c2691309096e12d8a9883f71ed430e81fa8d831b044d3893b132d2aee54c805714eb2a640a6825b89720b72121c24304b511ce4a9847314e920261ec84b915762022567ca6d158f1bfc52c4abd85522bca55ccddb131a1a7a4e1c9c3154124be260892e955f161c4de44878b66121a2d4c2930b5106e64ff89d4816702cc05481b8936f3c2c4db4a978dc6104a0c2ca9903860612449c72f1125174e12985d2948b092c175484987762122249c49308de1232122c24504b526a61dd83908847234410543638a2e0d8c12989a9084528de26089fd1189158654d85608b0728dc2ad82a50c2a030406185830e4528de54c8a1d165128a636684e8926f24dc0914a1f9d861b0c5d2413b8276005c095851911a128362d5825913ef092457b43e18a6e0f8247ac7b311e9114e1f38453083d217e457885f153d1ee64a787b883732a640dc8ac7037515d6047808d143e15d24f8c94d13fe2772096c12d16f5270e4a189c28abb157400182ba939b0efc57249cb95ce2a6a4e1ca3b0bd915ce2b982c08c2b0a9435344e78a56139c30a49bf879609c44c24809901209b24dec94d13fa27524ddc94d13fa27524dbce1d176d264e47b835f1c8d263e39887250dad25ae4158b78925b0f9c160c26d08aa0b0248cca6f0a6e1b1429f47a98d1a26b230cca6f0a6e268a10ec913148a27c43d486188227095410e40f581ea044c20b403195420fdc2ad8030922b12542b94307860e21623e4c289077e28fa3cec3bf11c11b5e112879c831f14bc36b413f827e06fc0c74049809209623acc1710f91080e29382028cf726ec57d8b5c83f319ec55041e983f207a43ac435b8a320d6c55043218642335c05d884119622bc466c409181222a7a11dc23b153d0dde1bb8a9a82f305e45cd48eb95fe2a6a458c8eb1535229659b8aa091472c3c54d488996822a82155c16505550d761ae8a9e90d71e8c48a45a7854a169a0c5c7a703151f6e49f87da848f27f4123428592320a123f9c7f3154103ce1fe80f28d770a5435d44c7898e2a8242dcb15154121562638aa08da72dbc55044e989d21b4a428c7b5137919363268a9a8fcb2bbc54d47b9915a2ae23b7c8af111117b6550861516be17b23b6ca2915411d86154886a8cfb08c433e474791d62a6a389c2a70ec11c2e51b87e48dff22c454b42bb857638f2354c08b114519262ad829d16e5189600e801903a90d66011801f03a9093654f824d06b20cc2310c9f50e250bde4fe8a6683cf27f40f3420b883e082c0c8402d85ee00b4176436b828612941b54617965a2a822b2ca9b0aca125c5874605898227722e3c09f04b116c626082f08b530f642c2c2f5158e0bda2b4caa102561c9a299c5270496161226aced31e162aba266c2a50fc111de2ad846d87da1c8a213c5fd0e450dee042832c86f30e741ca895686ab0e741ca8452858309441d342bb9c7e0dbc160425f8e4a28ec30a420b808a1ee203bc2a500ed06160278412822f2a6c593871d046216f2028c8e700a104063978b0e812b263c54d4077896a258a028c8af041622e454d84d51532061423b825f06aa0de476f872f0e3a05c42998a9f103e01444e182bb0b5e214412a89d080a32a6c39788b9116e181438e84d5153222bc1058edf04be05c425882310b8a16f423b8b5f0a66207c2e3818506f22a7c76f83e515361cbc3498427103e05c438e87b50f5e1edc11889d1028609541258609102e0e741ca805100ee083c03585a3078a0402028cb7f099a0dec431805104b2025431081e5020207c430a81170e8e28c451b866308da16cc30b44cd828612c40ff82210b4615641e2853903490dee1bd837d12810fe61e1805710c50de676f8a9b0e5e1c7454c8171096208c42e285bd1236205a1aaca9f04a6274212fcedf04162a6c26a872f117222dc38e8a9902e214cc23b84b1046217142de8185115e2a7c5af894304be246c1aa891b12863b7c54d872f0e3a2a640b88533046212c42de87af0f6e0aa415682af14ce171c4fb860904b21db4516861506f20254095862086f315a458243558712156c30a841512d5097e4a184771dbe135454c817115361cbc38e8231041612c42de81850f5e1edc4578a9f16be279c1428a67103e27dc12f839b053a2dcc2ac85530ab618542958a2d12d60cac2368aad0ad20954167827f160a216c1bc85b31419097e76f88b71172082c54d84d50e5e1c74118881f0b8e250c53389e708ee2a640b884b10b7a1ebc3db88af153e2d7c266825f07f609ec58283f90b620d641df809b04ca14dc1aa4533854a1892266c6430e1616bc2664477892a3b7a12fc8b9116e1aa4238418595361cbc45c88b70e3a08c476f820b09aa2a6425888af153e2d7c0b885bd0b522c14299847708ea11cc12f8b970b8e02140c245c784f2))) (q (q (ReplayFast.packedGroup 6 0x275c15489dd13e22a6444382d913da25344eb88270a9e095a16cc96305b22ecc1a380fa84af2a6c31f856482b305644f6894d13ae209c154854f0bd627744f884a109162a6c12b82890ac1095e531848b153e0eec4a68a9913da221c572838f12361e9c2d986891466258c16c8bb3137e228c3a38273118a218c0b386a516c21b140da899500ba124445f88bb15ba133c12b853d118505664f6894d13ae209c2a78a9b129a05640da8564910f130425a89dc86cf28e4029888686c31b8c1b0836712ad072654c81c910fd2efe02b8570884314dc138842085332a8429b8298977b17ec5d74b9d8c9e2d0a03ec14d089a01f412c4afb9a262d0a40bc8170e2201bc136441b883e2bec20d4a4d953606d439782b8908f29344c58846971f04ac5014287850e0d4454e897b16ed1f6e3078c3e8cff19fc3ed499b8016194c3408ac117a11b4e369899a87172f1c1c54aa39bfe2a8a558cdff15611a866ff86a0903b37f4558469b903a1a6a58ec81d1bd11f3e3e7869a95d71f3c6f443999a660e6254bcd3316390c861908d0a8cb30c8468640bb8176342a329c0bb1a19002e05d800a8bbf177c32c43ad875a194a33ac3ad0ce90a1e1438652804f009c54c409381262a6231cc63917892a163048a848d531aa454f457582c215d2506caeb05ce05343bb44838902120a03dc01500f524d6396872b126923d647a8a9a852f0a5c5064371929e0dc2497c9ff125d06961e681a481c7038c54c49b1977e2a620bac1751361097e12f8aa093ef0a444fb4a1d929a221a501ca0315410bde49d82f68557058c155482990522a8209ac16d0269208654b8a9a8a9b2ef454c40118022153209dc00f02751ee641287b88fbb22b43ee45c39042170a1dec9ed047d055e6628321056a343450e8ac1173a055c1de4937998a0c8415a8a1d1a7a0b842fd8937171d17e645c85f88fb71a043ed4bd18bf60b823edc7db05c12f1e1438674973b0a1c4288c3e971f343468488c695bf0fdc3ac4ac19a26179458a4a1d801634343404a1b88e2204a414c94d1099197e54d860f8f6a2b7a2c1c32119fe002c685868080a7014c2c144e181ee082a029c053103e26ea049c3bf0b7a012c0b6816f171d020e11486e480a72a6c50e88af0cbe0efc50d88b50c1e130416c85f5125e2a6402982790126027c0418097029220a45078af1030a275c4f7898104da2b5404c8069111603f427088d89303098431a82ee80d3026403480fc80a72a641df87510eee260413380530c122f4407f4a1d943a08c454d81b50571197e54d81b5143a1ed415c465d93fa2bca09ac14d0269192e32f82e30cb912ee32584ba909f16044274a978f422b02316c71b0e7a1f521b8c82b0c59038654f86e304a203841b8837f066524be16c84c1153206cc576892e91e72a6411886c911e525863d98094927f0a4c572421980ba086207ac25101ea0cb243ec08d0a3a0f723e2c9610f890f760f0887c81a3283c3bf40c987ba0324068400d802a00340958b9c8cd30aa43f041b5851224fc5e38a970c7e2ccc41c8669129a1cbc13c83cb00ae28cc5d9862707f21d440da877700ae0f2c5e884c10be119a63348a9897a30bb42fb8267014a05bc12c41a5845e14d42ab81a4871b15441ce838c979f08b40c745dd91de17bc2ee85ac952f2f1c5e88057179e13041e5893f129a27fc2a789ef0af22f5417782ed054e015c1e582890c7e2ecc1fc87510eee16ac0b681390c6a2a5a5eac05700020f2c14482610c7e2ecc1fc87510dc62f4e41f84128aef03142bb4bd195321ecc04a4bcf82d205cc507893f129a27525e6c8d90b2223f25e3c93f103e26ea588c13f07b912ce25983cd034924fe2ad82890c291df61dd87aa846b38a41684223927e08d4111877c83d716cc0f54af7813201a447e4aa59532255c0b8887e92ff069c55288df0cb9166e27d82a9178e0f0c31d80c3175a0e242cd82a909f60f0c5d68731178e18ec06184fd12fe04ac54f824b05d5166e13b84f509fa1cc40f0812b16222bdc04e83170b362a7a5e3c2a9178e13ec0f085c8979712e41734bc9953629743d18628978f2f245e38a990552099c507895b103e17c4260896297932f2454c8bc6979313ec27e82a90e452f1e39888ea978b16744eb82a905cd2f0e55088b912412f065508519063d153600a854c8adb0794095854d84922ba21baca9f010a15321b8c37506e2255a292c525044e0e742b6448d853a156c2464831802a004c4184bbf80ae12fa5dec1710046007c00d84b1160926c620089b08cd31cbc3d9871c8103023c040866895ab0efc05c8ad491cb0aa41c742dd91ca0b725dbc7770b912ebe6ed869b0d3e2b2c3e744838802120c3114ba5849e09b250fc8ab143d2de67618ba485cf0eec1734b21821600dc0724ab794ca2ada070c96301c20bc24a3c9430b3909a61e1826889b701dc15283c300ae038426d45ff9532330c2ff8b408fb71e1c2fd4717904a1f6a071c17101c51c06295851d11751aa620a86a904d91a762d987a70e2e2e6450743fd87fa1c0234dc69b0d3a237c6f3412396f230fc143894716422dbc0914acf903e1ff43dc8ace97371bfc58f4b97878602e45ae4b7b80ae12d41764b7995361ed431f87310571213e12a884e96232c4412c464f875a193a5b7c73116512d96398862a96bf15442ab8aaa96bb) (ReplayFast.packedGroup 6 0x1c564bf8e1c89173334245470b94da1c52381c83b13411ba6144825680f71c843084017802e0fcc03d40298e3200a2236c2a50ab611b235ac71900511ac632186410b150b5e54f8517094a094c1cd84bf04fe0a4c4c583d9108e00e416b468595c6253c2f846599b8a07e2222c44b088a0b7230dc2a5069118564fe8ad08a770f0c3bb80c10a7517de40f8a728a83095412983068a77018c07d41f785161b0430d81f689cf111c4c24139834e273c450813889af1e8c31486410c86152c2ad85090af22b8a24bc2a5092d12ce144862888fb279c2c589d688e71d3c30f444d878624fa1c0c0c716bd0dc653684d70ff62674147c9950d9224ba13fc2530a2e0f3a132cb81100907e66e688b4820b15b40fc40e1915a0dc204bc8070ca900a60148097154228ec45d4097812e156c01487a30c52190c320858b0a1215e457140298f6a025c38182310f46016c0148aa1020a2a7c28b85570aa2156c1df87510d7a18a443186430c82152c2f884c113fa03842098be3107d041604b802915421c0c02d810484b7376c6e789cf0f2e378c5588e350d6226e450f41058f5a156c2ab855104620efc3a887a30d7a18a4082867d10c6190c32087af0f6e152c2f884c113fa27d44798769155a09fc132816d04b620fa132c4c1077e17dc2de80a5082609e413681c503820d8458f826117a9096e3bb8a4682af27b44518825047d00a602d8703012e027c54f835f1c2a331461f8bc7199a122c32c8159038e32c45bb8807118e25343858231077e1d447518e530f461af433e88631a26055c2f287af0f6e298c68d80b704ca016c11883bf0d7a218c082894d0e06096c40f8bdf0051099675b826514c60efc3d186bd0cfa253440f89fd137a11ec2ad88f3105222ec10f862d139509966ed8baf04ae13cc6e28a1302223c2c45d8829146218b435a8b750d561acc3a38ddb0462190c41c84711a7a000471488cf107e38d46e68bbf1c96378c76f84b2822306d43144029953e0efc3a88541005206fc37486e304ca0944147853b09ce0ccc160837f0e0e11cc08889c6813f1c7c53b40978f6a016c1188703141a2a7c04f838108fa025c4f387a3047e296c3a343b991de263204bcaa1077e1d440b88bbf1442113430a80e30772099c0618097123d11f604f893b13fa299a1c0c7a3013e0efc2d38bac813f016c11883bf0ea2283454f809f15422f8c342800f0256200a09cc5ad05c5027e02d8231077e1d443d1809f02da1ddc5d6409f8e061e8c506847d129a2f8402d8231077e1d445f28be7175a17c415482a10eee130449788bb047e024c09c81bb013e14ac4f7898104da026443180fd0702205a5f3cbbf054a218c061842697cb2eb43dfc2a51185096e02d82310e06096a23ecbe10e0608c43d1805b103e1efc4fe8231077e1d444de882914c62eb423e86d911e609e410f89ca975b2eb431447bf877e1d444dd89410f7e1b625f0c7a317c12f8e1f98a4497c306d4314425b877e1d4412d8015107d2f7e0b889bc96f32a7c09c84bf0db61052506c7b5141a2de25c7c2a5084d2de63d186288e3f014c38f4a0d80b608c41df828914ee0cec0da87511419141e29b83e70a0d283625e82a70b5522d658e8866902f219440b41bb837e06ea459c55b0675155630489cc8a271afc45941e3916a078a202c4050c15096e506825a8a1b27f446b44cf9a7a274a259c1a7046a243c267425f954224f412f43b98a2607040e281150a1a063c2aa84b2822b026408a83b901f912fe54f82530a2e0cca16fc7b705bd025e04b8258889b05c425f4447888e113416e4aa39e1a06d478545f793fa1ddc2fb40f581ea2a7a242c953090a275221cc9ef087128ae5c78aa086cf24f41b381de935b164c0298a2a8d2b1b0c75b8b788d1b1a342918695135920165ba8805154522ce45987ee943f1acc4878a1e97bb33fc2504bdb84a60b5a499c933099d2f666e78ddb139e378c70e8ab11c6e1ac41d88e4b1c9a2f5e2f18e291c612f560c7834c97a3070c0278070978b2b0467f8786977f0a9443c4b9f877617243048b9f0eed2bae6e68aea897b2a841c386eb097a07e25a8c05b177d232e1128143092a05c4465466384ba1f5230ac55b0c29180634886010cc5152636c89408923124454f41eb83d615225a5c09b03612c266e785ca94530f4441e8ec31451278606289e0861312e402b83c306112a760b8849b0ded123624d848c85b70b6c08487b093e338a4499406d8a6e01b24bdc2a5137d259655088b710251e5e28d82f30d410de654c85bd038608c43cb887e86e72a7c4ab837906e60cba2ffc3ad0bfe32c2433cb7515460bce46f8de285df0bcc58482ee84d3059c0b487391145005600b80150eee09a20c0c86f10ce2162088c6e30302094408884168bef13044ff80a50bed230e154877e917f1cc411882b88f8f2d2c3a845eb92a60f9c5a743ad875a0d4454e897b0c9d0b7616e8a988acb2d447184497878617aa0acc159153621d41dd84891616125c54c809504621f1c1c187b50ac91f1e54d87a70f921d1a2f5ca990acb0fe443c449795361f1c4128827092e1c743d98a9a8a7b293c0ea8b42899f23dc16c44a18caa2bec54b4491873e1b82245c1c706a10b6641e896484af0eec1498ae482b327b44a689d7104e153c0ac8a9b092e0a242b0415989420eec0ac89ed129a)) (q (ReplayFast.packedGroup 6 0x1b643ac432b8cca2a7c1e180b90e9a19a428b839f0e320ef43d180cb953e08fc58089ef0196033c069832b0dca0944564435187160d42288c9ff13b9135e49d89e313ea277a269c4f30d5513262528bda88f71f6c5bb43cd80b60b721d0c52d11e618421c8c8b515850b461498ae484bf1e8c11e86b51005087e3908209847a152a0abc7a90d1e1a3204fc8ef0bde24b200bc157002e08241df80b90f56027c54f420984122a840ab8017017222cc15682af14550826550855b002d078e1e6887682af078c00b8157092a0f9410481b502ae253400b81e302e20efc258872514c6027c12f8961153e24544fc82370b7a08c438e420982ae1c943d1860c83c7078c04f815683c7005c0f1829d153e0efc57280c1018617f4324825f06d5078e0f1820902ae005c2a388208413078c0ac815683c7183c00b81e3153e0e8400b855908f6078c54f84c90f920e541ce86410512394c1c8815704be3a8c1af8e291c2a34f46e28c2b0cea002c65883ad0ca61a041d981c712c233143278807118e17ec3e784f30d461acc45d8721047a20a44a683bf1e16298c75b872500ae233c6e681f91c6a392c48788ab1d861b3410489fd0e3a23cc33e821f0c5a0972104ccc5187e05c40e38cb11bb6125c6f1822d0272150c168820889931e8c3a343a1892a1d3c4928a190c350e4600b846c83c7055c44581e30e3e055e550846d002f005c212871902ad096e714825a85e70e842a8839085b725142bc40178c1e005a12dc6d502aa38d211ace290d5a1a8c71a835f1c2607e20aac81d05e62ac20a7cc550d2e314a03ecb910c95005e0aa8aa1029e01f454f80170e321e8c5948257018202d441f893e829f01f454f835f1c5238546e28cb1108230fc1438653158234f42fd81c70e322ca46628b77100e233c0fc8e351c961a146ed8dcd1bc6284c4cd8baf09e61a8c729890f07aa053c49d89e7046a04e4615825b13ad08d638c815515423b7c11a84d6829f2a7c0aa8aa117c6394c0e38cb1187e0a1c5bb8807119e0d7c70a83cb1a263c3476f8e291d461fdc45587f11d5623dc28982d105c6069c6158def1be21f8405c871300f21ddc16d85ab0256053a09ccd13139e069c09c82e3032e134a03ec07d0d0a1e8c02b86e905121d1a0ddc16d037501f603e825b079602e43d18719047e2c044f780cf0fad096e05c87a307961c64154837901aa2c0203ece530e321a1459487a31a7a01f4284825b141e19043a3425b9a7a1a1438c8b291ca601f44f3893b13ad01f6615891302aa2a846ed8cb1108230fc1438653158217ec0e38cc516ee201c4678b810c0e1e8c4cd8baf0796015c38c8d131e1a3b7c7148ea300fa0064477806d01320b8c75b825b0b4a075c144862680fb05545508cc509923adc4df8507054e01f2264cea31962210461f82871336194c56085fb175e376c0e38b77100e233c5c08dc51b9a1e5c6f181551e1a3b7c71484c906be1a8c35987a106be3a8c61f8cb10796344c0e38e2905c6315462986910a26290428888aa8f43273c2e5825b1c6a2a9c36a88b5121e2b0c4994511834e243c40e876a80fb0f2c25c853708421f4400a81a500fa0d843d044c99b8a373461f8d131c52384c0fc8e350fa61ab45b686b305c631542648c528a0f2a842a885110a0d1a5639886308a2705547868edf11de17bc2894685903e27f438c850d0d09144e553869515420f9c4fc81431542145c5e0851310691f9e0608b4a87470e8c4b644c98bde1a5c55384c88fa738a471a86ad0d66384c3f38a9e8f8f04ac31847a1907e21fa289c1ed02d513264088512887f09845774379817213220aac15507961c944a687a1118605645d642d987761ffa0aac3bb00ae05543328a63129a1e8c392871d02de05b43e38629036a096414488bb000219f4316883882ab298c04f8a9f129a1c943498e5306be38a470a8d3d196221043f282b50ca62b042fd8937038e33143328c3f16ee201c467869b09e61a8c1dd8d131dbe0b643e98289036a2a8c12b825f1176371475181f90d6638d4725890f11561d0c0aa8057097227e421f884306f20b020aaceb71d861b343f78ed71d963b342338469136a26cc2d681548fa71c943d1860c85b3394c04f8a9f06be38a470a8d3d196221043f282b50ca62b042fd8937038e33143328c3f16ee201c467869b09e61a8c1dd872514c6344c76f8b6312fe3a8c35982d9051206d45518257117637140fc8e351c96243c4558743130212e43e983791609260675b8ec30d9a1fbc76b8ecb1d9a2a9c23384690bde055216cc7250f4618320aac2d902aa30aa4bfc7250f46097c0da8628927f2a7c5f18057052612941cd8a8103762de2024c777009105ee0bd8ac2918b34a43ba8d26833b008c010898c82f705ec0c189868337066c0ce8986916b006400d898c915b2a8439289c284bf2a84531825e8e172d0c658864e8b9737145b685cb15610a2e385867d051522864f888f68bd32a7c70a835f1491134e4778a40846b3c3454f823511ee134c2f44749921e3c343a4484789620fdc246483b968a1b8a401c1af0f35082647b8208891b05c424646e98526208c16382cd005623120f1c1e308090b667148e530c7e30fc7858e15153e3adc1718dcf116a38d4725890f05b223dc11a8b6d0dd11da614e8b728e9f0eec15283868e431c6401487a30c21) (ReplayFast.packedGroup 6 0x2e645ab4007987e1a445508519185619d467f80bb0bfe1e1c69e85fb0cfe12ec54d8ea319862a64689848f0fe21ecc3638a6d0d36156c76f85f513fe204c3aa8b2b03a6152c02c89d90c5e376c0d789ef13da1e245c088ed19622e242f387f510021e1427881431506373c4e788c100e603dc0aa898d04da07542f78595000e371470f86cf0ba622ac751831d065238f470a86ab07a617341d8874291572a7c70985e317b217341e987438e86183a291c9a10a46234411486668f9b08a43d3819089930c042644663916a1f3232ccea31d96105c33982530cb1157670a8a9f1d46198c76689b508d2157435586b30c5b3a8c59786b7121e23e45288eab0d961e94316469185222a6213ecc3f19fe37146e68de30b9605541e483b9034e3154629827d0d22261a447cd131856193c70a8a9f1bb630fc67f84a1030e2e0440289cf136d1dce58981a707721dcc1e446f3987e1bca43bcea304ca37343b58de3121e183c5288eab0d9623e42898e310506387426681a70b6e22d45a6485f8a9617d21dccdc51b9a378c1dc4637972218dc561484d87360dd231bca4f0c6e14f2420c3c30c120e1a25dc4bb10822132211c1430845213654c8a030e6225c438e43b987722db2379c1870de512ee1488a988773069c1dc84ba8de733fc6158ac30de6066c13e892b14451dce13e819b0b59065e0cb8a40800f18942f780068cdf3adc71e836f0bc61dcc3374197832e16b2420ca99108221342fa8953124d21365958a9890871a9c06180c1111121061488a988de733fc561819d116a26342dc86f2907b2dd4402819d116a16e44e9411b82362aaa41ac23116a1132601c84c88de723bc17244438a4e1bca21bc4370886107a3e6c53d15851b361af8821153d14f667f85a50a4618943e6436999fe0dbc1b488210a7915965c08e531d461b341af89490d4637143598dcd1bc6055434b85650f06148a366cea3153e384c1328e1d0b7a38c435985d3121e1ab452888f90d960eae71e8e3f06de144c48486cd0755200628d8797060620020c3ccff1856193c5a1818690432314495857a8fe333fc61585ff1a0e344c68d8cc30fe22a62409ca9915662d642a5480396b20dda3ffceab121e183a3fbcafb07311fc63f881fc829f0acc0a787a9987e1ea23f8c65113a61fbe0a78b0e8f530f0415985ef1021147e2f784ba830f147c0c387a889ab3b5c26a47db927a21323e9c72f11d51f365a18783149d191e2be8ed68c3b187432347c993d227723e1c5ad0bbd1eb625089d30ca21eae2f785b889d31b2c27447a999fe293c58784ba83fb344c68d89d303fa12822ffc6750bfd1e8602e82ee89ab186c26a46739c520d7c339470780f62a6a1f5c3eb09721c1c3bb891c8ebb10fc13646738d4619ca316c5750c59103629282828813103420486e48d0b1aac47c86b31d561b2c75f8ed90d09115e0a58457089d1d661e984d994a23b5c2db86ab11f21acc755861d1d7e136239dcb2f0d6e243c39d45659d461a5c3b585a5121e189445a86ad1686069c2b24567965e0f4c2b347539dbe16da3a6c9911d6d1d2628b8b3e8de31afc378474387823aaa19ac51706691cee4cf860e8d6b387c35a468d9702373411a8de30d66069c35f825b0d191596527856511f117662ec881c8d1f144c47c868e8e3f243c45e83d50d962c0a378c51311f20a0c45e86868d1f22f434746ad9d461ab2307cea30c1d19ce35986728c6b036c31a8b6908391ba61188610837b1b8c0de826c8d031afc70e85131c620a0c1e986808db3254c1f388128b771aac70e86b3165e1adc35f890f0b75198e1af864b8d562cbc1d8864a8c8f15d4323462d8c5a0a0a2b3cea30b7a19dc35985670d59183e30787a50b6e133433182828dab071c5a0466f9d4638c42e9890f0cde294475586cb11f2144c71f83ab11f61b3626689a111991b0e26682828d0b144c34246b58b7a38c435985d30d690d460e383508d6b1afc4878b0c8d5b3aac33746978d461dac35987488d1f3b5c342c68507551a36289890f0d020eaa343c8cd09991a162db84cc8d031d4c26646738ed6192a337cea30c1e1e942db84cd0756198e14086618d96186c22c8eb68caf3aac307464b8d7e243c2ba8a510c8f0a0c76b862d8b6e1492159c5cd1c920aca1e0ce470781187641e86c28c3722ac361460f91563b122e9ce371c9916f671a86ac8017002c343458d80161a022bacf0b0cc114b678586728a4b3c2c33745139e1a1982266cf0d0cdd0dc64a283708933236c54c4105820a2a82241c54b0cc510162028aa088f7286c550443982ce15d21dec47b15350cae2e98a9e84ff09fc54f40098f6e0022184c495087109a61348a9a85bf0a4c18442ab87fe120a148c9611535097e24c852482eb07840ba421f85221bc2065c82d055501ee00b807b01962a8453287250c3a1ed43ae8aa10e4a1d0c39d85ed111e2c92065c01700f61f3454f839f15421c9405c858d0a4e0f0c42f84cd11ca05643d180ca81a727f43f5407b802e0cac03d87190f6a19143dc86470571033e1de818912f901ee05c832b002e1c6452a8a6d0f72144c1e180570f461eb412f89130dfe087c296866300f61d1c58081450cfa195c06a80d3019e1c6c51286e505be0aa43e1452d8e32005c12f8b9a8a270cac00b8425113e0ef44138b9a851729b4145438b892a))))) (q (q (q (ReplayFast.packedGroup 6 0x2142e34045800e015c013886300862c9c4a689ef047e1f0415480a5030a2d1413640438522125c5d9403f804e2a6c3978143000e015c28c81b50796011454d81b5000e0f2c28c80270e5e050c531805702de05c40b68aed057226244768bb30cfa25342b080ff0be2130449788f30ef200fc154859b168a0bc410c8206807f08fc4f78189008200fc021815302a202a4053841f09fa13c2022c04510c60a06118870900cf21140338102808b2ecc0038a9b008a009c0da846d129a0f2c28c872f0286298c02b80ff0502244c4d68a35145e22c447680950be21f340c587b7098227d437185b50ade18d433584fd14150a0667f800700ae071c54d8027036a11b45938d3d0e5e15846588c2b0cea33142458d070c9e12840a18045079603fc4328aa71bb6371405d87870bf6284c13e8edf1d6e2a7c70a8e5302f7376c67f8007187e30ac33a848b1a0e193c2508dcd1bc610c405d87870d3217ec3e78a1310023a8c1af8d1302721bcc2dd40459766376c6e28007153606d469e81c719fe30fc615867508da2c9c662848b1a0e1cbc2b08cb10c9e12846e68de3086202ec3c386990bf61f3c50988011dbe3adc751804513de001c54d846d164e25341e5872f14c6015c0bd89ad0f161f043a182a9107505ee0038a9b036a11b47298c2b164e33146ed8dc50cea33fc05d8c3f09161e1c69e85fb1426071c39785611962341c32784a104fa10c434c87cf100227bc76f80571d6e3a8c70a8743038606fc55382bb07723874597890f09b21adc68986f2808b38a411a8d1302721bcc12d8e1f17060ec47188a510d9601140298e5311423aac75f87a50b6e0a041418b3d1da63b2c553840f08c60612022cedf153e38541af8677078213a472983d0804f371454d872f000e071c61f8ddb185619d467f843101760a2469e83b3052215846628cb1056a193c6838787094217ec34d8b81100209f472980c10186009c53b88bb1c2a14ac0228019003e0dbc47783b9079238740bd8edf092a0a942fe834907060d72022c0c1129a001c022817102da20fc2f887770982099c4b140459536009c45d852b14ee030c0608e531a7a30ac33a8cff01760a4439782890ac20ad43c385fb086237141d98007038e341c6628cb10c9e128434d8ddb170220041e581431d6e3a8c17484c51dbe16441188709111e01145534591800e2a6c3978289052215841e580c10186009c45d852b05d2131476f8a771c2a2a7c7298c2b198a376c69e867519fe02ec15a87870bf6071c6838cb10c9e12845c0827d086237141d9869b1002050c61f8eb71d4616440038a9b0e5e0a241488561079603040618027117614ac17484c514ee394c69e8cb11b8a15722c8c2350ce619641af86b3154e02cc45a85ef07720f2470e859082f73a8c35586b31d6e192c316817b0b491646561862c898b050c5df84db0bfa08c4384820a85d32a6c0138a771c2a2a7c7298ddb1b8a34f400381c719fe0a4439782890ac20ad46838cc5185632c432784a11b9a378c33a80bb0f0e17ec5c0827d08620ecc34d8801187e3adc75184951dbe0ba424a8a9b004e29dc729872f051215846588d3d1b8a1572174c2350ce60d7c3598aa7116a17bc1e48ac3034e0ba2013c0c301820f2c4a68143000e015c28c846d004e2ecc07e859b0256078429d84c5019a258c26085f0898b24044f7823e804f001c23680c1129a009c0b6883f0be21ddc260826712c5009e06180c10b56146454d872f0512050c00380271202107c07b86e30f9a183207ec59111b203f2033c06b00ce07fa013c9ef000e11b454d828907961cbc2b08291129a050c02b84c517661f044eb80a5004e0aa45a24743929a104c44344c5851223b204cc84501322eea1e7ca9f079e022c12584c50256163a367c6871749157670a8ddb1a2633fc61f82871a0e346c615867501761e1c2fd8a13107a10c41d987cf09e63b7c00381c71d6e3a8c53c8cc50c9e061c379888f0942373c5898e1f0aba3b2a348c2d1153d1a1e0a085e70835165654d8803153112ee54d87b30f4e1c741a1872b16910dae54f825307360dac1ba85fc886302ec2c642e99c3a18b2003ca99000e0ba425d86910ab62a82174c5bf03aa132a0fec5bf0a0607564a785f480e73adc75182650ed6243c52886cb1542146443b851304f60a0c2918686800f30ac33a8cff017617fc3c38d3d0bf619fc54c8d07153612ec21885f512a2253c4ff86cf00e6330c658864f03fa1a6c0a188390d222a845958edf187e001c714831d0a323a8c68982e90f661b1c59488ed03a6132c49a8dcf139e18bc396878511a2209c6ed8b1d0f2e096c0aa8b57047216f44f7878901ee0ca41d885e703aa384c4c6826d1c3a16547188dc50de619dc5c1860f1d560f0441087a88d9f10c454c8a9b097617d44a8894f107227fc3488aa116563b7c61f80071c520c7428c8c2b0cea33fc05d85ff0f0e34f42fd867f1d46330c54f8e1506be344c3f88b2911da1d1c49a869b0e5a1e9c6ed84f316ae32c417482650d4627bc3c4814306d6273c3b58a8311a2371470e83b101ee07543798e310cee2e0c3a1443189761a442ad8aa080eb01d44354007953212ec3488aa1063a001c2ad8430800f1a4455085191532001c595831e886316fc2fa894f0a050c764a98b170be906be2188789047d01ce2d987a713da) (q (ReplayFast.packedGroup 6 0x1c1e18293025a1d1c47687a70dce0b541c7412f953e0b5c129839b06ea16aa096caa1053e0044252828901822ba441f82cf03161d1a020c0f5000e2a6c1e18057025a0e1409787b9008208a44768643107223c413c862701361dda020c12d0552009c55080f50ab604bc11f89ef0bc60a9c150812b070a05fc6588007038e050c7298dc51dbe34f41e1851900ae019c10c86e51c2607bc66285f5063a25743c480f70bce082c13681a9008203fa097c027154204b415382a1025603d41bf82a902fe050c6e2855b153614640038a9f1c2a0f3c0a88cc50bea27fc18e8931091e132c4a88b570472190c4f7825111da082c0a98784825b05fc6588007038e050c7298dc5004e2a8407a855b1dbe34f454d83c3025e05ec2f187b905362a6c0138aa101ea05ec3dc83c3025e0e3c0bf80070aae154402b8327064a00ac4b182f1025a2ccc32188f1068e189a096c1430a321d1c476886b134a13dc45f83a701fe04c4063812c8537384c0f78cc509960a6c32188ec85372cac28c805700ce1ee437f85190bea27fc18e84cb12a201645ab823913de1e2412a80f70bce241410587b103560bc20f7cea3185619d467f8431076602ec61f82870f0e17ec5d784f31a0e344c68d8ddb142620f435586b30c9e061c37984a1057505ee1e18027154203d4097838f0286156c54d8519153e38541ca817b198a17d44ff8b2b1262123c4a8805904720c8c41c88ed14d105ee67f8c3f02fe32c41438d071a26346c6ed8027154203d469e8dc5185619d405d87870bf6284c41e8007038e394c2ad8edf0aae15441e180571d6e054413d870302f504be67f8c3f02fe32c41438d071a26346c6ed8dc5004e2a8407a8d3d185619d405d87870bf6284c21883b3175e001c0e38e530ab63b7c75181ef0bc60a6c70984f3107a1aac359812f1656048c66281870de60aea097ca9b03de1bfc0138aa101ea156c14488ed0182030c2d5817f0286155c2a883c30a32001c02b863111a213c4097834512c60bd4260802b15a2016412a89050da208343d842bb939e387c39d429b953607bc37f8027154203d42ad828911da030c10c89ef047e283c13c8be30c1107be0138aa101ea2a6c14488ed0182030c2d5838302fe050c6e2855b0a32001c54f8e15079e054466285f513fe123c4a8805916ae08e44f78251049620fc105417f804e2a8407a8a9b000e017e2ad89ed047e209441382a90b661e9c1e1805714da12ec3a388f10c820a2447088390c221ba45808ad10a960fe448d86c50d4a19f4260892f0ef20bc45a2805f03de017413684130b0205fc5a3825516a908660c48a6909ee04ac1258a8283130214194890082a7021441f415199fe30fc65882871a0e344c68d8ddb004e2a8407a8d3d185619d405d87870bf6284c41e843107662ebc2798007038e156c76f85570aa23adc751864f0de6061c25089cf1c3a1adc2e9835f0d560f4c1d88a510c1e1b2c755851307820a0c26685b71dae3b2c22f8aa71342047445a87830b9903d60a880f505260cea07ac151004e2a8400381891a7a11b40e38cb101ea178c10c82a1054e04ac72981528433054419d40f5831234f407a4207926223d20a8c0271542030406181510ada290a0a8ce53040e178c6ed80271542001c0c48d3d185619d467f80bb187e32c414387870bf6371450980c30182344c33f8baf08da3b7c0e38eb71d460544595812b02463314400827d0de6061c4e78e1f165e243c5288be316e21a12103c0c3004e030455085ab153e2f8c2b441ad941e08fa0c4c18905520a943df8b670a15062619d8a9b0f4e0a2406080c3160e054207ec2f1035a03f20a9cddb1b8a30ac33a8cff017630fc14387870bf6284c21883b3175e341c76f80271542146475b8ea31a26054428289070bea331432786f3030e12844e78dcf0b96200470f8b2f121e29443428e310d6e0a6c0d88e1282a3009c52140f599fe30fc65882871a0e001c0138aa108da3b7c0e38e531b8a30ac54f8e1502a20a8415385690256254c1fa85ab098e18240d8829b0bea331407a4151804e2a8454f83c3070e0304061874917c604aa07ac64f09423a8c615867519fe10c41d980bb187e0a1c3c385fb175e13cc6ed82650b7a1acc6e68de31a26009c37981391c3e1adc337856681e333fc32a87f6808b0a1c6838c2b1a36274c54b88c50f8500fe1ec826d01e21612013ca9b004e00fc3218641051206d420283cb0d2100fe0038a9b004e2534252872f0286015c1e5803f02e22bb42b088ed0086062201fc871000e2a6c01384a5007e29dc54f82530e5e22ec2958143082e158414886db01661752021c0430be100fe01f894d094a1cbc0a180570796011457685610be223b40218188808b21c401f8b270796004428c84a50e5e050c02b829f087e1d442b0856d04b21b6c07e81bb04d9010e26082c9057a0bc201fc29508ed009e0038a9b038e30fc75b8ddb1d4630ac33a8cff086202ec6e28027007e010c0b88d3d1dbe2c9c1d98a77198a2a7c70a848b1a0e1e1c2fd87cf142613cc7298d131a3620f40228cb10c9e15740c386f3094238a411a8dcf1626387c1af876b076218b2022c94d0efe056431d404397662a6c1e18007004e00fc02188bb0a5629dc02b8863008a2c9c54f894d028617c4260892f014a061413680db168a03d420c82a1054e) (ReplayFast.packedGroup 6 0xad44768503038e193c683878704ea209c078865509422d0c11f8baf14263734400803f13de055410c8e1302b506762568b6a82b733fc5a1803f1c3a056a020ce15153e03d455080251b8a009c75b8ddb000e3a8c615867519fe10c405d8d130ab62a6c69e8edf0c7e0ecc0bd8cb1038e0eb468387871a3617ec5d78a1309e620f40208e151bb6344c67f8c2b01ea2a840128a9b004e18fc0bd8cb1075a341c68d8d3d1b8a19d405d87870bf6284c41e843107662ebc2798007038e156c76f8a9f1ca604c4662864f168600fc70e835f02b50106714835f0b7a1dac1d881fd198a193c5a1803f1c3a38c41e98a510c1e1b2c755851307820a0c02086768313000c331415b9d6e376c75186ab0d662cbc4878a510c1e1b2c755851311f20a0c35b8041899a16dc0208ed682632a6c31f85bf040d03d654d80270e5e1ed438e408f953e050c293841904a218fc36e85630322082c0458373042e2dfa041ca9f0a4e0d74388826c80833b2c766846708d226d431b4025804e00943988a9b0f6a1c72012cdc5004e3adc6ed80071d4630ac33a8cff086202ec0ad8e29153618fc0a181c703122a8450189270a323b7c4a985f5198a1b5468387870d3204c448980251c2601043c2808f090e1ca465880830c9e03c432a8baf142613cc6898b431a7a128401f8dcd046a096c70e83b11c621afc2898283099a16dc76b8a5107a62e0c4088369072101060128e130262244c6e28c2b0cea33fc21880bb000e2a6c0ad81891406249c4a985f5198a1b543c386991a0e3b7c55085190286009c31f8eb71bb63a8c114822704421bec69e85230bf62ebc50984f3140e14d42978d13061e346c5ba8e53008100960988913000e2a6c0c4892715420fd41f985190286009c0128cff000e30ac33a8a9b02b60624501892712a617d466286d51a0e2a846898d1b004e215429a8a5f0262244c6e2843101761e1c34c8edf038e18fc7148eb71bb608a411382210cce34f40bd830f0bf632c434f8a130c9e03d45a184a1007e1592012ca6911a2023c1938329010a121c0158a43107e01541dd877707262d1401286ee826304c40c4c027153618fc39787b50571053e4a6814e82bb023c3c2415b804e056c5508a9b02ba1ee4489863f11da140c3c285af047a023c338866a82ff23c4322415d8262056e0138a9b0e5e1ed438e41518e5e1ed415c414f8f4e27b43df877f0a9e2b345d640f589e6146c4008e131bde06744e980f5042101067148dc51bb61a5c71e8e3f06de1b344848a410081020e48980071d96148c20186830df616d40414131953e04b207ac22709460e744e2404193a61a3201fcddb152e1e540774027800e009c55085190796050c01f8041053e15b45e6812f15360a4c236805701ea208c16382cd00560bc2082c67519fe02ec3c38b150f560d4207ec56d094a094c0c48831120101060038027154211b401f8a9b020a1cc402087a701ea1ba41fc40419bb637140138aa1000e34f4615867519fe02ec61f846d020a2cac662848b0f0e17ec509843107662ebc76f80411a26071c7148eb71d4632c409186f3030e20046e68235139e096c70f83b1170638c4528860f0d963aac2898283099a16dc76b8ecb1d9a26d44d984690b5a2e4407e88150f062682082ce531bb637140038041007e344c0138aa11a7a2a6c23685190796050c5e680f5196201146e68de3185619d467f8431076604c45d78a13100208d476f81c71c5230fc75b8ea302a21acc2a8855702fe07bc0ad815d063a150c66286f304fa04e435a40fd85660ebc709835f078103d61e580570f4e05ec4f686430c8208fc2a582a9104a17d444388f1168a0bb437486e304ce1d445e9403f9536050c1e580271542146400380570512030406185ab01ea129c2528011052615b414b841b020a20fc0bd87f31106155c36d8a95029200fc40580fc81eb009c55080070082030406185ab1a2611b476f8a9b1a7a0a240e38e29187e376c7518c2b0cea33fc2188dc5076605ec6588131008a2ebc50988011b9a08d46f180f50aa2155c72986b303de2cac0958cc517c61bcc09c8e131142387c35b867704b63aac5be860e81eb376c55085190182030c2d58d131a7a01146e68de3185619d467f8431076604c45d78a13100238a461f8ea301ea14045f18b2b153e384c66286f3030e04e470f86b70cee2f6412d8b7d0d5a0f0471e8e3f06de1b344848a41029d07be6ed8dcd1bc62a8428c8d1302863a8c67f87f302fe23bc40a88d10bbe088452780ef061e2b0c12d88a10ffd05fe0a18aa10a3206a46f18eb71d46069c12d890f14a2183c3658eab0a2622841418ac3099a16dc76b845f154e2b5c001817e83532634187820d0ec505fe1da853c82f71e9c3a3415380721b9c47641519dbe2a8428c8151198a17d4595890682a33a8c689804502623714615867519fe10c41d98baf1bb6284c40082350d6637346f18c3f0de604e4450825b121e1ab2098ccff187e0a1c6838d131a3630ac33a80bb0f0e02dc1cc87ef0bbd046e7658ecd08be2a9c23281190235011667f8c3f050e341c68d8c2b008a274c54b80050b7217bc2ef412d87962a845f180f5070e12f415385ab02561f9a07acaa10182030c0958888808301041498027154203d42ad8a9b0786001c02b829f025e1bfc096864311c20b1c2d88ad0825b))) (q (ReplayFast.packedGroup 6 0x7440f89ba80e3001c54d80710e5e298c1528477129a164a038c00708da25341e184b500ae2a7c12f8171003a2a340e381430a4e385461f8eb71b8a3a8c615867519fe10c468980610d3201cc2ac8d3d0bf61f3c2798875196201146e68b1d09020a443c08419198a25e40c38b131c3a0214714823504b60d7c71883b107a6294404a8a9f04a2050c54a852708be150c0d0839506ba020c40b86e3112e29fc038409589aa3afc7558e530e890216148831511e60252039c2a50a662a341a483f11081018661f8c2b0cea33fc05d8787162a04141a88049918a2c8a012caa10a320c7a00ec007004a12e40308aa10a320f9c1fe801d04e214dc1dd863103ca1ddc173802d00e50076012801d00c22a8428c83e70092001c2368a9b0f6a0154413871d035e1a5202ac7b902fe2e6a024c007004a01845508015009205bc0958bc0809301540038061004a2a841fe80150c1201240f28bc080eb0954183405580c200940038aa107ce0ff400a860909720f0c02b81430a32021422a807502960152042c3c307f22f3411887310e3901d622a808504d9009e6ed8dc5008a37346f18c3f19fe30ac077802711de177a039c3bb04e212e41f38457163201b43e8881b074d01860308a9b025d018600380250972015c00a8061038601d4304827117521e8446e4061800e009400e8a9b002a0184021807314ed01d60b680fc80e70ff4210825880c32a6c1e1801500ae050c25c88af00ea01cc41f8bb307f203ec39786d914ca1154030806306b6107c0be820080e712e402b801500ea01cc5d983c300ae12e41fc80fb037a2d1404d8776810b036c1d340758c1201ce0398bb280bb16cc399402799fe30ac1d68d071a36371401f81a70bbe066c0cb401d804a2a7c221801d1542001c0128a9f07d20f9c03a401d800e009c54f80251536007454d8025153e0fa40038027038604a40b686890201007600e812f07d220fc042816d0286013c25c83c30c122ecc07f80fb052201744a5806305de11042198a6902fa11aa00eca9f00320074371814307d2013c25c80fd020618fc07a86dd175503d625c804f003200743718a9f07d203f4081863f02861b740c985b501e904be3da80948207013c25c83c30c1209c45d482ef00ba040a080c9ed0f4e013c1e186091466017421a82a50f7e153c4ad8100825312e40278bb30522104a07ec14d052206da07aca9f07d2013c25c827100862f2c177825905520c44429854112360dd2013ca9f004a001c0138aa107ce0fa403a40f1893e114a03acaa10532010c095405584e214dc22740279536009c31f872f0f6a0ae2021c4b900aa0a9c1734027804e2a845d983c3004e2a840038057004a12e403a886301e209b40a5804281e32a7c29384b90046098c12882c105de0fac07c837a80eb005402b84b90c1201ce0a6804385220b72013c027153e00941f3800707fa00541e18609097a010c11880730e621c72039c025153e009c1f3829880870ff400a860907862cb41f380570a4e12e41fc80430ae606f4178817d107e14ec0428a6880870f0c59683e700ae149c1fc80ff058215cc094816b093e22a41c04027800e009454f802715360f9c2938143165a01cc27d80430116163c197837d07062f32021c05709722c9c02140738972015c59683fd07ce149c03982891272079458d8291008501ce25c8057165a0ff40a183e70a4e0f2c00a86090e5e0a44021828107f1010e16086e302962ecc0d94027804a001c079855b002a0a942e44025804e00945508a9b0c7e1e3a012c007004e2a6c31f802500ea054c039891301ea03c42d28b3108da14641dd8811025e04c466280431a2600941818ddb185619d467f80bb00ea32c41d68d3d0cfe1a7c3c385fb1a0e001c0e3864f09422e0428d8e2908da3b7c0398eb71d462d0c52789cf1b9e207412d85bd0762056c003829f01f9056e709868080872a6c31f81430f72140c4768827047a1b9c11f805b059e2574021412f95361ed4397871c81eb2a6c3da863f0e620ae2078c6670e5208a40ae4075804e2a6c31f817a80e7001c013802500e62a6c31f817a80e72a7c252851905260e6c097832b099205bc01a8a2680831304176402581ea2a8428c80251b8a009c6ed80071d4630ac33a8cff086202ec68980f10ab60eec54d8d3d1dbe18fc3da83b302f632c40e383ad1a0e1e1c68d85fb175e284c0988cc50c9e2d0c250803f1b9a200411a825b076201042768b651ca601d40ad40419d4603c407a8aa1004a34f4615867519fe02ec2ad8a9b004e18fc0bd8cb1075a1e1c2fd84311b8a0ecc5d78ddb1426001c0e38d07008204c4662864f0942200411a8dcd1a26346c5a1803f04b60ec40a18edf1c52244c0c48e131ca601cc1b7815a80eb2bfc03a41899d4603c407a8aa1004a34f4615867519fe02ec2ad8a9b004e18fc0bd8cb1075a1e1c2fd84311b8a0ecc5d78ddb1426001c0e38d070262331432784a1100208d46e68d131a362d0c01f825b0762050c76f85570aa2394c487815b0c1e0064010881504063aac4548a4f041e2b14450415b9d6e3a8c4878a510c1e1b2c755851311420a0c26685b71dae06245534131953618fc2df81d511e903c6689804101ea2a840128dc5004e376c0038c2b0cea33fc21880bb0bc6156c54d8d3d1dbe18fc1d987b9026205ec7298cc51962) (q (ReplayFast.packedGroup 6 0x386714876b1ca6243c1ea8c3f1bb637146e68de3153e0d7c70a8c2b1a2604e437987450cee28a206dc6c904f62afa04dc29108da2a6204ac60303d2165a047c7750f1900d601a8a9880e72a6439787b511262adc364821b096a015c071822f1549018606081b0804b376c7148a97007e20f46e6825b0049012661f8cff18561eb4250804913a500d60e1804f036d009670e8e31003b243c35583d50d7e1a3a008ceb70afa1e62003c0070012018455084a50022023c54d863f003a1cc40f2856d107e00d40c58b24803b03d4003801d00120184550808f012a2a6c31f87b500e600942ab815301b613ac1fa895313fa129c008829f077e18242d58a8504ee026c1a9834f04e60d8435c80fd090a0ae4395858681b718fc55080e111d9025600480611542004428c850107ea29f2039ca9b0c7e2a8400881430a320a7c04a855b02a601cc1f3867b07fa20cc58d8258811f01845508009000e036c0308aa1003a27f407c855b011e254c2f8408f80c22a8407c855b000e002400e80f513fa0efc54d8011094a146431881030dee054c025883f0c86190459987510a961ba404789d4820714640a1841b13fa038447682890c8619045e6854b15ba275448c858681fb12940a186f70c662b7420e82b705960e3a07cc061012a0022070c1430a3223443678ae080e727f454d829f00e61bfc07089530bd6161c4ea40e194da27f43fe81430a322b8412a824f01c22b1c321815311da1a1c5c64073894a2a7c0398253120103d60308aa1003a27f407a855b093903d60048a9b09a205ea06dc29f0ad9027e54d863f02f5025655085190a020fd41f98a7c811f20ac478408384920fbc2494073953e094c4264061803a018440f89ba80c3001c004829f06d62a6c030895307da182a030c00702e20024030829f153625341b584a502861cbc531860b17461464158856d09a2093c50a842280c3007443a405d8e7222e43094009801201740308aa10a322a6c31f87b5063e1cc415c4061953604bc02ec007001201cc55083fd038e0f9c28c805d1dbe30fc6e28ea3185619d467f84310a6e10a469e81e51656344c1d98cc500c217ec3e7808f1962048c0c38dcd16262c743cb8083012a00740398aa10a322a6c02e800907ce14dc2148b2b0286207c37f87b913fa143411f883915a227bc3c4823d117e10dc04f4083846a096c1d883bf0106141c729890f0c1e3aac4508057097209c4453877705f2115c53880f90422314c57e40cb84620ae204fc42d079902567518c2b0cea33fc2188dc500e62a8428c800907ce007402e85371a7a0ecc0038d1300c217ec3e78429011e048c6e68b1d0f2e2cac66281c7187e32c40c38b130bb22a7c1af86ab1c2a387459783b1165a07941fe8edf077e020c2838e53121e183c75588f90d6e015c25c82710eee115c17c809f04220b92047c01d00ba207c4f6823e810712dc0d2407380ba007440f89ba80e32f8c5db405d80ba2a6c004800714ee0f9428c80f30ab60f840f2838a80bb00240038a9f00ba2a8426e855b0e1a250202ec007153e002400e8a9b0e5e207c12f849513a209541f281430a4e1e0448a8171077e011402e87a71206246c2598a3e80bb114454f8527152a0d540d085a3102e020c02383e2808b12c42ac853903c500260228aa10012253400e881f13fa2752004c0451542002400e8007153621d453b8171153e125412f853300ba1564240808e80bb0a9439183f10b91011600e8009008a2a6c02e8a9b0b8201c4396861480e31ed431f82b880bb1ed42ad83ed14021c72022c00915361ed4397871c801301cc00e89fd103e2664615867519fe10c46e280711542001c69e83b3038e007403989fd1dbe2a6c61f8ea30012344c03085fb0f9e01742ab8551093a03d46588cc5008a061c6e68b13163a1e5c12d82350762394c07e405d985619d467f84311b8a01c455080071a7a0ecc0048d1300c217ec3e780db038e00740398edf1536146461f8501067a280453780cb1226207c4fe85b30f4e27b404a805d0ad61fac42e8208819732c409180cb00e204b2065cdcd1c262c743cb81f9046a032c5b6818716523312080c49f0832107c07b845d04d903f675b8ea319fe243c528860f0d963aac28988a101fa0a0a065ce291d46096c70e83b11c62394c75b8ea3121e294436583ab0d0900260398007003a01c454d80db1ca6178c3fe8913185619d467f84311b8a2a8469e83b3038e207c4fe8edf0a3230fc75b8ea31a2629b456786ff00c2058c13a85c30c8616bc065823d0bf633143ef80950f9e23046588045030e37345898b1d0f2e17640808b57061223b44f587890226086456988571c2616b413788611c3a2bf43018009165e1adc33581570eb1040600e80711536036c4fe8acf103e08f413a88a510d20bac12a890481b73854615867519fe10c46e280711542001c69e83b30176007454d807313fa036c24e8cb1075a1e1c2fd87cf09e615442ab8a9f038e3b7c61f8eb71d460d7c68980451b9a07e43558e530d6603d4662818716263874597890f14a2183c3658eab0a2623e414186b701fb13342db8ed71d963b3422f84671366119456b8b8715f903d62e1837681b701c454f812c812b207c4fe85b30f4e27b448187eb04aa25444a783a710722b4c0f5404980921942039c00700e22a84236407180e2) (ReplayFast.packedGroup 6 0x1f63d1874680c32ca454c400b9ca6376c0e3809b1d4600742f28c2b0cea344c0058719153e3b7c70a8dc50786015c69e865f0fca0ecc61f8cc50daa194c5e285fb0f9e13cc07a8289071a01f40308a9e80fb3adc145812d0aae017c65883bd100e233c6e681f91bc6010c09c86b31c3a0204487860f14a23aac36580490a260a0c26685b71dae3b2c766845f023a11a403e40f5803a1e8c3a3409b803a24ec04d8509107215e204dc7a30e8d01861fe89bf1752018202ac5790129010647c88bd0d96144c14184cd0c8e16da00eca9b01ea30fc615867519fe10c46e2801d1a7a0ecc2ad8edf0aa2155c02a8041153e244c00387e31c26279c05d893b0206038c6ed8a99198a071c36a8d070f0e17ec3e78a1309e6044c75b857d01f20d9c658864f0942373404d823504b6387472980fd1a26061a089c421137e0ff43bb40f5803a156c003863f022a00742ad800713ce24ec04c80f5104a140a07ac007003a156c08984d700822a7c3f189e7060e244c0ec821d00aa24ec33c89fb01ea34f4615867519fe02ec2888cc50daa1e1c2fd8e13086237141d987cf09e6341c0e3863f02f632c432784a1046a37340818ddb142619541b3857d1d6e3b7c2a885571a262d0c01f8a4f04b6387472980fc822b2a642df80e3128a23d207ece291c62243c1ea86bf0a32144c14184cd0b6e3b5c45e88f91c7a38fc1b7836d01f9044e02a8041003a0ff400389e7153e1f8c489855b1276040c29b83bb04e22ea41a540559536010454f800713ce007449d855b0226010454f801d000e279c2ad893b01320152089c11313ce1f8c48981030132015c08241138a222a62082c7b90776279c37f8b9b11e208fc26182790552130438e82ed0462099c1a38b52820706045ca40698caa38a4250803f1b9a096c3a2871e808300742ad80071276279c082801d0ab6001c56c8007003a156c020893b0206038c02b83bf13ce2a6c04c855113ae15e444382a911e20bb45a2871d04ce08c40498751107e0294209826d038a07040348115031d04162888a988207007400389e71276156c04c85790a0503f648783d50d7e144c14184cd0b6e3b5c45e88a1028606a456140f5918222744644099904e275a020c00712760102024c6b713250106003801d0ab62a6c56c89e70a222a6428e8041036a012454d812e80930f0c02b814317c601241548887176623b45a282dd0132024c4e084f08093279c4eb404199fe007400389e70ab62a6c0208511153230ac33a8cc50daa341c6898d1b14da371456c8ddb1a7a02ec3c385fb142610c41d987cf038e15f475b8edf009203d441288270a0503d6003801d0ab6279c4eb404980920f0c02b880101ea20944138e5311e2221c38e8761012a23cc658899504fa010c0708e150dfe25bc24140f5800e279c4eb40e19a26009c70e80811bb6371437986b7121e0f541af86f0808300742ad800701c62a64003801d0ab6038402082a9137d010600e855b000e279c4ef83fd002a0102071ca9b17622ca42bc866c81c3279c2ce409595361e9c1d088a280c301843bb408186be2cba020c0410fce0962021c35f0d5501064fe8042803b2a6c003801d00822e841b38a9e8083010400e885b000e279c4a38007003a010442d829115320ff400a86090c7629ca020c01d07ee1742012c025104e0152012c9e701c10076020800713ce15f475b8a9b1b8a30ac33a8cff086202ec00e863f012a071c69e83b301c62a7c70987e3122603e465883ad1a0e1e1c2fd87cf09e603d452f80fd05520a941538abd03b22aa41838edf15b213044ff85b51bb606946628a130c9e195472989271486102468988310452089c1108b4301021b44012868b17a2204207ec041108503d6071800715362a7c00e804113ce210c1548aa90b5e0152071c0410259038655485af00a9025654d801d0f6a0f0c02080071276279c54c89ff0d8e2af40e98849070e030406180950a21007602080070afa3adc54d8dc5185619d467f8431017630fc07081c700ae34f41d980e31c5203d454f8e13122603e465883ad1a0e1e1c2fd87cf09e6394c00e846d01c1007676f8ad91bb6284c00e800713fe2af4421401d998a193c5ee8dcd03f2026c12d8e1d1086249c50383f508160fcc71882a9173e00ac00e81d91c7a204419c87a081eb010409640e3985619d467f84311b8a038469e83b3038e30fc0208007127615f475b8a9b0176038c76f8ad90bea376c66286d51a0e1e1c2fd87cf1ca603d454f8e130bc613cc07c8cb10c9e2f740fc809b1c3a2cbc00e8d130de61ada07ccb610d3903d6020812c81c703840208007096a0a9442482ab0e4e13fc54f83450fc601dc230828c81c301040038a9913fe2af4421409593fe0aac48f87270da62a3c2958a9f0df2260c3f18094813737146e68de319fe30ac3b94041953604bc54d800706ce38546e28c2b0cea33fc21880bb01362c9c54c8cc50daa1e1c34c8d3d0bf61f3c2798a9f06be2b646ed8a13038e341c39781b50ac232c43278655107a1aac5ee8edf1d6e03840038a9b01362c9c54c8ad906ce2a7c02b83bb17c601041b38a9f17c60a140da872f0f3e015c1dd8a631276279c13988e7143a28b44bb896901c60aa455e8307098227ec44682ee81c70bb431184c107ea284437e40418b4e188c1fa86fd0dbe1b241a280410c31)))) (q (q (ReplayFast.packedGroup 6 0x341c3c38d1b166e1f3c0248edf00aa3adc56c8ddb1426009c54c8a9b000e012456c893b13ce015c04c8041004a0412020ca9b000e012402a8ad9185619d467f84311b8a34f41d98a99198a1b54004804701761e1c59b87cf1bb6284c398806500a2048c4008dcd1a26341c68d81c71962193c5a1803f02aa010c27d857d1d6e3b7c7298e1501c218fc3da82b8804f2a7c70985e3004a03e4279883d19621aac0e380270de6387435b8b2f121e0f54436804080a32d8402840658012001c0238a99009207840f28777108204b456c859b14d61304133896280ab2a64004804700aa07840f28777137d0156003804915b1014616d88a280932a640048047000e2a6c0f0870d009201442ad807704ce2102028ca6d0ffa01543fe8a6d153212d42ad83c31082285c1ff824302e2279c49d805101b60c5202aca9f12261bfc3f1822313ce12a40c0825d039a11e2028c6c107f5012602380091532156c386849515bd011e550829115422994615867519fe10c46e28d3d0766394c54d80bb000e00243988a99198a1b5468387870bf61f3c0238ddb1426015475b893d02ba05ac54f8e1509e60f0c02b81c7010a0a9426d889102e2097c03285591a26084468d809513a620f4658815f0086273c70e808100a2012424a86f3158618fc0fd86dd0dda2e42032ca9907860024152838700ca030c5c74085954224f453289e7022a072c5e1809915e2120c4eb86c5110e259c3b0899680ab2a64550800700ae015454c804712f501564a189e70c71011e00381e680170a3c35c4009808e2a6c02a800900162a8400b8b2715310156005800915422c9c0058a9b0012011c014ca9915421c943d183c300ae01545508a9910a2299439287a30bda1ba425986270be2027426082dd0d921d6c3f6873d005208f43a584731435015641b895b12b217e412e823d00521e6a023c00900162a84593804680a315f40ab4047800e002c55089431536015454c8057000e002454d80511c52002c550872f1b8a30ac33a8cff086202ec66286d50f0e1a646838e531dbe0d7c0e38d3d008e17ec65887cf0c9e2f746e68b1d0f2e1a8c0428a99000e00243f38ad9137e04d43bb40859d6e00742be81df1bb638544028de30ed6055c3a280ef1a262d0a02ac60b153d01460058aa115361cbc54c8009000e250c4f38099178611ec2f684c313ae13042fb85a70786015c5d9876105ba1b2430f8967137e14a2023ca9913ce250c4d38054808b1dac09c40358fb62a82017ca9900ae0eec15284b504e201142a28047030a00d4186822d089600ba023c54d13f22a6425a85db04da112c29883051549002602380091536002c0288aa10e4a2ca2028c00b1536011c0048051153e01d4039c289054a2a640398aa102e2125400b8a6510a2015c25a8725106e120408b8bb3014a0fe424b8237010901d63d1874680e72a843928bc880a32a8454c8017115e29844914047808e2a7c0058a771535011e0058aa11536011c51d88ba808f002c5508a9b0e5e011c3d9871c808f002c54d81df008e15f475b835f00a238a46e28c2b02b632c41d68cff1a0e2a6c69e8cc50c9e2a640e38bdd1b9a19d432987870bf62c7470a88670ed6163434c87cf10021a8c729890f07aa1afc0058aa114c624f44f388bb00e62a6c0058aa1025d01ce61f8d13030e2c4c3a288bd1dae14b414185250b9e004475683d112ee25a433b86f31bb6207c2248306808f002c5508a9b0e5e011c3d9871c808f056c0288271095e0a9454c897b08c2011c4898770808f0efc2578a9902e2011415280570a8a097c138846112f615344f3881f00ea0c1c12a82a300e605342e48a8108ea246c0238853082a16d41b2817880e72a640b88271095e072455285310699014654d800b115a33fc0ad800b153605fc0be8a99038e32c46158cc50c9e2c2c2ac855312422a844578e150cea0eb4329858d1b8a34f41d98807118e17ec3e784f317ba06245328d1316860efc75b81f90caa2a7c0288e5300e6002c54d8aa103121cbc532893d0bda25dc4b4897502de0f1a039cddb007e224470e815f024a2b0c37988e30c7e1b740a18073039d06260058a9b02fa2a640f3897a82bf33fc54c81c7196230ac662864f1a262d0c5328a4f030e349c53d8c3f02be01ca0bfc00b02fe2a64152874f0182030c2134125809204920bfc291154105f63e98aa082df1124437830682d72a8453280510c2d05765508a61127a28e4457876c82b72a6c0058aa10e5e04c60ac85470ac104960408043121e0f542be8130812b2a6425a805715421cbc4a189651286025203ac12500e904e64878745027101d654f8357061601d41984157921e04e61ea8131917a1872094cc3f0c4a147a08ec73d0e35045645b8716822718f438c81f68207207c2868b9a81fb1e8c321823d00520d0a07ac63d1735007640f865c801700740058a9b0f461d1a005c01d0fca2a6454d80570786002c07a86ff003a1c64445828914da1ee458f84830d8a1c7433e873f0ef103d600e87e5003a2a6400b8a9a8017002c00e87e508da2a6204dc81f1391002e54d801d0016005c54c87a30bea25444a788390589002e00e800b0e4a1e8c0da862880fb1e8c458406193ce1e8c31486110c86190423e858b141e17c444386af0e0a23ca005c01d0e32018400e800b0e4208f403e86410c29) (q (ReplayFast.packedGroup 6 0x2a41ec40d395362a7c5cd809a81672a6c3d18746805f2a7c37f86070012142405983db04ba0aa40178001121a245c1e18057074a0a2406086090a2a20fc11887b30f5e1edc53a8370817f2a643d987a30e321842017c509005e0972059c5090fba097204dca9b002e1f9454c407d87aa017a038c9ff12761f2202fc07d00bd0196584871480bf3a8c038405d87e627da028c051135e017202ac57d154201945ba80550ed6243c1ea86bf00be0a0c2928069117a23e47188b351672376c4f3809a813b294430d809c80e3195c330806100e20a0a04ec05f00d21032038c4cd00d201c422c8eb70f21025614989a8810b0d7c028407d917a1b2c0308283099a15f403440759536054455040738cea1b542ff40719db21d4a034ced70ea501966e78b1c80c33b7c289405f9dbe15d202ec6a10b79015627985bc80a31a84355404991e2120a023c17b1535011602e8aa0808705dc003404183762a6201fca9b02f61ac42eb402f953e292c2bf4029849a1aa2013c2bf15f1009654c86e3077e002413884b900ae0a4c1ef814b036608c438e40119532331402040098052002400882a7054204aa008c009004a2a6c00887a31116009c014802f16de1bfc332855b007e0a241e18a9900ae1cc40818ad10c4e13041a38962807f1cc4314402f8052002401782a7054204aa017ca9b00221e8c01780090e621ecc3f486a6805f00a4004802f05420a9c095402f805e0a24353402f8022197c54c8057004e2a6c01286ff11161e8c00487310c5608c4017853b04f22c7a017c0090022009454d888b004e00a43d187310c562a6405f82310c0e244c0eb8a930dfe00bc54c846d00ae0f0c37f854b088e261406989ef03e100be3dc80f514da2e6c2a58279169e188c13383f304822f8c4b18255098208ec4738ac6805300940138aa100221dbc54d402780222a6c00b8a990f46002439887b30c210096012801100122a6c013873113e6190c320885e804f2a6c01280111532005c01380090cbe0f0c02b802909ca13dc54f80fd0f461cc401780a10c221af431486e90c4e018433e83f90c8214ec031883f00020fa4125825d074e09ac4a886c50c7a29b4005875b0ece2202017c009153e009454d80111532005c013865f005213dc272803f005e3adc0e38e15185619d466286d50ca616346e28d3d07662f142fd87cf09e60f0c02b85510aae13b427d8c3f1ca6344c76f873100862a6c01280111532005c01380090cbe0f0c02b875114da00a427284f7153e03f43d189e715b2044c0fa81e10a76291430487f904b203ec22d89c7068e0d042da82f5065a180442740439d46011465881231b9a07e402186b3008e002454d80110f461cc4144860c808f03ec1fc80ff05160d0408d86bf008e3b5c528890f0102387458982e318aa1774090811f016607b42158498808b004432f801701fa05ec02f86410c2900be1e18a9900ae12e42e28abb088e061429d898515b20b0401783f8807f0044004873115361e8c3744027807e2a6c01380110f46002439887b30fd20f0c1c382a7054204aa01fc025004e2c9c550402f87d218240508aba804f009c004802f14ba0a9c150812a805f2a6c008807c804f00440128a9b153200a400b4025804a156c2a3802708da2a62013c01115361e8c1d4402580121cc44758a9b00222a7c0398074802300445958008802300940248ddb000e00bc2be8eb71536394c615867519fe10c405d80090e62371454c8cc50daa341c3c3869900222cdc6898d3d0f9e284c68d8045007e2a640048011154201240f281e10eee009a01fcedf01f2071c65881230c9e37344008b43046a00fc12d890f07aa1afc0238ed7117a2284379863f0f6a0ae2023c5130b6e1b0a022ccff153230ac33a8cc50daa341c00480111a2637140248ddb01761e1c59b8a1308621a643e78d3d000e00bc2be8eb71536394c0128e290e622a7c70a835f09e61a8c0228edf00a2071c658864f168601a2022c0490012004455081e503c21ddc54c80278ab601dc133862280232a6c003836700122a7c00881e103ca13ec03840119532001c0178049004a004454f81c719fe30ac33a8cc50daa341c6898d1b06be385476f8dc5086202ec3c386991bb615f475b8e531c52009c0ac8d3d196217ec32787cf14262d0c5ee84f3107a00fc11a8044804f34f454c8007153600bc02480250776004454f81c719fe30ac33a8cc50daa341c6898d1b06be385476f8dc5086202ec3c386991bb615f475b8e531c5217ec3e78a1309e620f4351876b02ae1d140a7870b007d00460038a9b06ce009454f8009008e001c017857d1d6e009454f835f1c5237140248ddb185619d467f80bb1532331436a8787153634f42fd8a131c2a341c00487310262071c658864f0caa20f43b584310d321f3c27986a31ca6243c1ea86bf1a262d0c01f8745117a3b5c29682830a4a173c0088ead004e1bcc0974047854a0efc0f0855b09ea13f40234049800e0bda023c62307120c5c2d0402f805e0024023802f000e0a4454c89bf0b4d011e55081e103ca1ddc4df8b2b153100be0038ad9006200bc4bd8291153100be01280311536001c2718a9902e20d9c54f825f005d01060e38b9c804f38a42f44025804a2cac00440258012344c615867519fe10c46e28d3d0766394c54d80bb000e1cc454c8cc50daa) (ReplayFast.packedGroup 6 0x1334141402b80ca2b2c59a4029893e0652013c94314cd008e0848835109500765978bd70ba5005e0138023000e007455080091536298c397800b002e00a425a82950be60f2c17d8367127a2ed43548b7b04ce015c24d8171037e04f43e682570aaa2a1c05a87b3008100a600e8aa105222a62013ca9f1536007453b4017953600ac00b8029003a2a840038b61004d00a654d802b002e001c00e8aa10e5e298c49e800900160a740b880291536007453b4029953e0e6c5da879d049a0d7401486e304621ecc4d840298016002424d8a9d153e0e6c5da87090b1200a2013c9fd004d00ae00e8aa105222a62013c6f504d2161a012c00b01060022011c01d1542002c0048a9b0f46279414e828913990076005801d0012156c2688046803b2a6c00e8017000e0024005855b053a008c1ff84010c45008e00484a7001605c424d829d0ab61234255876907122a7c1cb846f06ce0b2c19e86330382063a00ec0090016156c54d84d1003a1e9c3a3401d803a002c2ad800907fe100453e401d8012002c4068a9f0776156c04a8a9915360a744ff8011000e007454d8011000e0024005880d06ce2a7a00ec031151e09cc3d982d300b621cc013831a80230024005855b09a21c644f9400b80160024149400b805e2a84531802b000e24ec008801d15360a4441488bb12ca011401e8bb30786015c27388e712d2002a00ec02f15420a4454c4011807e394c0178aa100220d64011801f0056001c615867519fe02ec0048e29139a0d7c1448d3d15360a44023807106ce1cbc01c8cc519621e1c33f8e15187e193c2fd801d0d360c0c0128eb700aa344c0c3403f805e2a7c53b8a9a807318fc3c7402f80120f0c04980571536004414f8039005e00ac54d80070c7e1ed401f402f809208c40158007007e1c74320872b005d01263a88041052d00fe15c872b0e5a00ba01cc02b000e24ec2fa401d812e012a008c039154200241e182f3003a00ac003893b002227a454d803f0f4e015c56d8047013e18141238a37051206941a383d913b60c4c47e8627045a01bc398880b0a1e081201fc01100722a8400483c305e6007402b802b000e27a449d803f15b6011c04f8605087e28dc14485f304da0bf417f8af7179e0fe200ec02b00222a644ff800712761f22008c0391542002402483c300a6007402e801100a62a6c02b804c80bb0e6c264827f097e03b42d4401d80560074003405381a62a62024c0111536012402b8a9f009b1bfc0158007127600244f3809900fa2c7c1238a3704f2099c04d404980122a6c02483c3153227fc36387b316a2196c54d8a990f66074c4ff86c70ae229b40158007127600244ea8b2903a208cc265804d0ff602ca024c02b000e2a7c4b586ff007b27f4536893b13ba2754416858700a60122008c0391542002400880d3153201b40698a9900ae00e4550800916e6155c22680c1018600ac28e839b077e129c003893b04a6050c25284c900ba16ac14b803d066a29bc37e83631772022c3648a370a7e02fa008c00900722a84049806d1d6e071c02b8e13153e0c0c6158675005633fc05d8cb1075a1e1c69e85fb0cfe2a6c1df8e291ca6001c49d80db1bb6196c5d780a91676344c39a80e3198a004454b82650ed6243c1ea805f11f238c459a8b39030e293c61f863f02a616e206dc02b15b2001a02ecaa10a3201742d587c680db0efc16f8271097201b41ef4093953200ac003893b01c5012e57d8a96807300e400480930072012c53b8a9a81272a7c4e68289008d012e54d87a70e5e044201cca630056001c49d80090072012c54f839b15360a443808a990126002401c804b153e0e6c54d802b000e24ec531838905222a6438084a70aae13ec5c2805707862ee406d802b003a001a06dc80905e216142608273017e268c36280db08e2279c04c40db9136257c4ee40938c2e22ec0228bb301261cbc49d8947155e25cc474409380ae0f0c273802911ce17cc005895f0c09014e36287c4809700ac00388af147210ec54d4039985619d40158cff017632c41d687871ca610c400380091c52014c54f8e1516e627341cd835f1a7a093454d82910bf60b84397870115323314354835d038e22d42f780e105222a64004804b153e0efc253855709de13e406d8039043e03a408c80e7033a024a070c0e105222a64025800901d600e2070cc3f02520cfc34d80551d6e009206dc2911532012c00480eb0071014e0298a771535014e01580071472014c50e8a9a81a700ac003893b0be902fe40481f30b5102ce55a83d681530eec01580071276002471e8e3f06de15ec548890907b220242d48183009e09cc51b8ae681370b1c540407d93ce2772039c90f00f901c6015800718560eb40398cb100e23312015ca9b00562a8404d8725129a2984004876f153e0e6c349825306661e8c2598293066e0e3a015c02b001202a4144844c81532a6c3d1874680730c0401c8884805f279c0d6402b953600ac4458a9e80572a6c0598289153e0024149865f07860e9404d80bf00ae00bc25286ff0a9629b438c86070f46034c21287d5028a18443f286e90cfa218c0158057078600241498b4f0bd612e416f8447088a115c1ef402b89ce02a45ad871b0ece1cf42cb8255083a00ac3dd8a3d001502a602b8863028a2a7c00483a5015204743e540a9894a107423182f105ba))) (q (q (ReplayFast.packedGroup 6 0x3dc1128037166e012470988191b8a048c575803900da1a6434d812b019a03642dc81c7002a3adc6588ea31a7a344c39880191532007c67f8cc50036002c729801d00322a6428688d70982258a00ec929187e2ddc5a18a4f161200ac028801d0d66243c528805f15aa2a9a016c0191532002c389802d00b213045078279103e0aa400c8a990016258c03c8a52805b29dc00d4023801627bc4f6804c80431e5459a8265005d006600d801914ee2a6a00cc02d03c22bd40f28a9b0f661cc401080190d8e27fc005802302ca217a011c85f02c609d4413812b112a099c2d5877707760bac15c870f048a157c11280350e82295c011840f0822258c0d5820a805b00c428c80210d8e27fc00585f512a625444a78a9b00de01645ab87b314de00d44f7802d150608940a180f7006e014c3264037807a2e32018c93b0be900b64ff800b047e1d044f7804d044a050c01b80cf03ba18ba010c16902c2132a00cc81f13fe166421e8309006206e44a78519006a14340a1800b00320de42ca801f0fae013406f80d7018a21ec136873112522b5200cc00b00f20efc05c881f13fe166421e83090062050c28c8239044a03642ca883f03221bb45888793033e068c0834015803e016c003800d07fa0f9c28c802d003e016c0208519007e001c11281430f72005400c8021010e211446881ff0a421cc4107806b00d2207c286804f000d0056003805b07ce146402e8071103e1c4c00a804a80e3010411f402d8a6e2e9c02e802d103e010411f402d89721ddc3e882710776115c01640698e260054025405b953629dc01fc01f000e08940a18a9f00360234293805b007e07fc03f880e80bb001c4f78789009a115202dc8cb000d012643e800d0ec9011600589ef0fad00a605684f713c21e2411f401b8036007c3f28a988037006c0248557153e145c034800b073e21f400686d7011a08940a180450e62203c0ff80bd04b204cc01980e51652049c0638a9912ae2aac41f802880932a7c005839f12a9006e54f800b15360174024800b0172006a024ca9b0f661c7200dca99153e002c2488251011a203c11281430a4e007c0ff807f073e2c84136801a806314645028999009200c44ec4025804a156c1df8089055a0abc02d4043803e279c0214041804a156c020404b803e012a037c4df105d006e00d8aa0808f0fd402386ea80d308ac012c0250015018e3c3867f1779017e35f805f00d2018c141406d998a2a6400f858280cb331454c801f19fe0c82031c525008e1332017c047005d009e0138aa080c3011c039405f808e018202ec98f1541016e0238a2a80ab2ecc5504017802e0574003404f845602e449488fd078a0edc0788aaa809303dc5414047953606d439780470f6a0ae2023c04f008e2a6c5938a99036a253402a81430a32002c112872f14c60f0c05c805700ce2934118867d01fe016c13c81e107ba21f421c8a9f01a2283c0248043047d016e02a8047001600345938a990e2616ac28c877704b22e5c1228a2509f60322027c04715362c9c54c81b500161cbc027805b078602e408580ff0195016e54d872f0f6a0ae202ac047003e2c9c54c4053803e295c0ed87ec809b00dc3eb404b801a0ff412c4043801a14644f787d7006616ac480878900862262024ca39128626b2023c0250ab61ef2020c01f01e600342a440258ab6009201ac23f006326643c4401b9536006c54c87b30e5e1c7200fc0310021006e1e1804b0512006c15283870ab6007c00d804b05121df200fc009002e001c46a80348037149c005801b0fc20aa4539401b809230fc5e3800b0e0e33fc05d858d125602341cf804b05120f0c72980570e5e0d6400f801b14c63a8c5538141009a37143f087370cd225343df8225196202b44f081ff0eae0a1c05382150426164c68987871a7a385437087350d3217ec4e987cf15d607e45938cc500822ddc3bb853b1686018c118822f149e23f43af8b0900ca043c042808100a61acc4878407013a011c09f4053803e006c080841f028e0432026c3c305a1012e397804b0092013402987b30571014e00582250552002c383808d00ae050429380ad03fe029c020853b117d01060058707028202b402080a110fe2eac260847e809b012c00580b905b1012e152804d054a014c32483c3054a12d402b804b0e5e05c4003803511aa23ac05180a5016a06fc24d87cc80a70e8c00b404d8fc20022025c2a50fc1012631f878e808f1d34242404181560102016c585005a234a022ca9f04961242020c0b103fd00fe2938b92801b1464006403d815e15da003c011000d00c603d8a9a804b00c4012829115310096012800b108e0022018c00b006200960088025078600f454c800b00120a7454d8007002e24ec4ff8a890d8e1ecc1398b5105da0bd41c482bf08dd00f60128a99002e00445048006804b002c0048a9b0022001c00b803d007e009449e89fd06321b240ba804107fe29f2020c00b00121aea01fc00b00120a7426d83c3113e1aec0b8889107fe100414f812b0c12096447f8b1b0dc60b0a012c017007a2a6c37f8a6d0022001c0058009053a1ff44fe896b14b209d40b883ed004a229201eca9f001219240054011953600445508009007a005c550876f153500f654f825715361e8c39284b28073099446f8b74805f134c59786b3121e1afc528806100d2) (ReplayFast.packedGroup 4 0x6454c801f19fe01b4032800b044a0004009800f03c221f41fe816d026e384c75b800d00322a6400083fd1d6e007c005887d1c2605b40f0800f0026089400d80150f7238a4412894f02d205cc67f806515b22bcc26b8ddb13f616ac2788a8b0276344c0a480d1005a2a444c682b50f26206469e87870e6a018c0028dc51ca617ec59d8a1316ea1dac03088f91c622cd43ca89d31a5217843bd859f0005003675185190b562a2c09d8d1302920344310802d1522263415a802b0f26206455387870e6a277c1308dc5098227f44fd86991bb62ae4006803b10b206343d8819905dd003600d89111216232472980b7099e0082001c01b011e0854001875d03b1000600580191532007c00a80010e26003412c4015801602e400a816111e2059c4948015003629dc13b802f0016006454c801f003a089402b801b14ee14640a180150786019c13b87130b56008c15480191532002c00a801b14ee289428c814302ce007c41c80dd01aa22fc4d54023847e27bc4f38023008a1e24480804301ee078413687770052035c512402f877e011c5ae402d80322a64011823e805727bc4f3878909c2240200ec01502c223c40b388a2802b006c53b8019005a08fc4f682b500ca2a6400f8cff0f0e002c4f380230a32050c022803313de003448085ab0f12)) (q (ReplayFast.packedGroup 2 0x6400389fd0029006603b849707860a2443c88ed01210036004800b002e1da454f40039536003447540018002000a00bc001002d005600080268027000453b400f80020152006c001085d0016002800100e9001631f8a9a80032a6c0128000800729dc00d4001803629dc00d8015104a1f644a7816902e6) (ReplayFast.packedGroup 1 0xa9b0002004c54f40019536000400180b91715000e005800d09120024002801100062a6454d8017153e0e6c14e8701001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088004002000008004002000000000000020088480000460200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088004002000008004002000000000000020088480000460200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088004002000008004002000000000000020088480000460200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 54, 58, 79, 82, 87, 91, 101, 157, 170, 183, 205, 218, 231, 235, 250] 0x400088004002000008004002000000000000020088480000460200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
