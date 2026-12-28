import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc214426811) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744888d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235462855)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45582b) (leaf 0x17aeee5da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1d42a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842f85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c31827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x10a16d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2b45282d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ae15c29847) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023c4768e9)) (.fork (leaf 0x112a23) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62dc59833)) (.fork (leaf 0xe615c29813) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x20220438841) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466851)) (.fork (leaf 0xe21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1642a815) (leaf 0x121892))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1111d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1b434865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbdd742e6)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762dc59893)) (.fork (leaf 0x1a615c2a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d42a835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744d895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def45e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0x10218428821) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xb215422815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee15c23817) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722a453889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbbd702de)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b42682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1111b9)) (.fork (leaf 0x1ae1642b817) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x18622c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b452825) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431823) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc78881)) (.fork (leaf 0x117197) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c631460))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6d66234)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42e855) (leaf 0xced96242))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x15a29416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d89b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3446684d)) (.fork (leaf 0xd219422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbfd782ee)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62d459893)) (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e89b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35462855)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842e821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1aa1742c855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c14b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3184b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee19c2b847)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e62ec59893)) (.fork (leaf 0xea1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3446784f)) (.fork (leaf 0xee1bc34867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744681d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc4c897)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3945686d)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3045e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb5d64234)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa1742a845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0d416825)) (.fork (leaf 0x1121a1) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19a31461845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xd618c2582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22c454889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x72064)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xe615429813) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12222408809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17e6f55e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233464851)) (.fork (leaf 0x1d21a433849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11a804)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xea1642a815) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742681d) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625449883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da394668c5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6588f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d479875)) (.fork (leaf 0x16224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0x106605408))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xe61ac33863) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f478881)) (.fork (leaf 0x1422644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb7d68236)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1d42a845) (leaf 0x122814))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x17a6ed5d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d4598a3)) (.fork (leaf 0xae15429843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1942a835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021c436869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1de2fc578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xea1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b875) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xce18c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a631461883)) (.fork (leaf 0xc21742a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2b44682d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee15c29817) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4768d1)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x109145) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb956b236)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba15429845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239471865)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xee17c2c857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x20220430841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a452825) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1742a845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da344668c5)) (.fork (leaf 0xda1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc32835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe615429843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4681d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21842c857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e45b839)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc2f83f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1aa1642a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e42c839) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ae15c23817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac31823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x4e01c)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbc5712e0)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2d452895)) (.fork (leaf 0x1aa15429845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c678cb)) (.fork (leaf 0xee1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21642a849) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe15c29847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11b806)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15422815) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219c32849) (leaf 0x130830))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1941a825)) (.fork (leaf 0x1c629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c698cb)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133836))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1181df)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc05792f0)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc598a3)) (.fork (leaf 0xae15429813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d81d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b849) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1021842c851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xea1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a859) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xee19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae15c29817) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0xf61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba56d236)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16a2cc52835)) (.fork (leaf 0xba15429815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1ae1642b847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1742a815) (leaf 0xce595242))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x79072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6785f)) (.fork (leaf 0x1ea1d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615c29843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744a81d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b21642b849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1722dc54839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb4561234)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1aa1d42c855) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c678c7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5702e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbd5732e4)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239462865)) (.fork (leaf 0xee19c2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8569236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa15422815) (leaf 0x122894))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1c62ac51883) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744888d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc157b2f4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5360a7814d0f490afe57785b704a10af63ee87e116050aae52f8576852f23f45d888fa83373e3c0cd8f9082d30a5c418816905532acc581429f901e20340c0427d95e6236c13e4207840e2bba14bc83b174e20ca14ac7cf17421f42149c93912762c0a145caed0f4e2e843d24285917e2a7c5174283973a1d2c0c088d9116623f2140c97b101e1bcc35a427f8a5e2d94298427d95e625bc4f889ce84f725e40c0427595e209c45b183da84e30f7c578426f90162bda136c19b0c5909ae3ac8af484cf0c741754265872a0e440ba424587320912131c19110061d243a1425f85ee025407d425d846a0baa129c48308fe060a128c20115dd093e43f88851605093657b8a8b177a2a1a125c0a105ee03ea124c93d126e061a123c9d913a62c0a122c39702e90906094812b030508ee4988af084730f941f58182846f3ec47e041cf839e37e2119c1cf1bed08c60e78df4845f073c6f9422d839e37c20d1c1a31a0108ae0d18cfe8453068c67e4227834633ea112c1a319f106ae0d58cf2842706ac6774211835633b2107c1ab19d508360d58ce8835f06bc667420b835e33320fdc1af199507e60d78cc883ef06bc66341f5801632fa0f9c1c918d507b60e48c6883d7072463341e9839231920f3c137188906ce0d98c3483cb06cc61941b5836a309a0e5c1b5184906a660b81cb035230220f1c1cb18090786571836082ef2b8c0bb404d95c601320efcaf3138e2ed44e541dd954a1b2440f41db8166076625b811a83af0e4c2c041d595de1f645c887d683a72bc42d7837707ad07460388174839f37b40008dee838f07f45774029823600a409041bf80c62bc20d8c40308fe0d9c23b40a3987a028c61f41af9986064466241ab99ca339c0c5c76303162bba0d3cd031a0a06960df8aed0f022bba0d1ccf5032a33da0cfccaf195a2ccc643400b8016326c655400b839e06940e48c6d035a317c0e38c4b036630ec0d881a3034e06ac0d7819f00163efc7de8bca8017002c5ec419f833e2f9a0d7c1af17e106ae0d58bfe834f069c60741a38346307a0d8c1b1185906960e481ad026e06cc0da8c81190631bc6388c6b18b631746268c47186a309c0e881a9034a301c6048c0317ee04ec5fa41d1982e043c60841cf839206b409b8c971932321c0e68c7d18d631746228c3d164230fa0e6cc8718de2cbc63841cb83962fcc0c68bf4839706945fb41c998c2064c63141ad826e071c62441378392072c0d681a9034a306460d8c13180e30246018bf7026e2fd20e5c1b5185107260d98c36838f071c0da81b11855071e0d98c38836b30840018c22836730bc0c78c308363068c0d68c1c8347069c0d18c0c834f06ac0d38bfc835706bc0d58bee835f06bc0d88fbd1f762f220d8c00b17ad06be0cf8be4835b068c0d48c0a8347069c0d18bfa834f06ac0d38bec835706ac0d68fbb1f722f1a0d6c00b17a906ae0cf8be28353068c0d28bf88347069c0d18bea834f069c0d48fb91f6e2f120d4c00b17a5069e0cf8be0834b068c5f481a5034e3ed47d98bc0834f002c5e741a5833e2f720d1c1a3034a3edc7da8bc2834b002c5e841a397be067e5738bda80172b8c5e6400980122e24005419d80122e1c005419b80122e14005419980122e0c005419780122ddc005400780122d640054005800a2c4c0034195800a2c440034193800a2c3c0034003800a2c34003400180022c2c001419180022c24001418f80022c1c001418d80022c14001418795d22b9457f418395ce2b8c57e418195ca2ba457d417595c62b9c57c417380162b84004417180162b7c004416f80162b74004416d80162b6c004416b80162b6400441699572002a0b3ca6500150596501800a82c72804005415f91aa001a0adc8d3000d0566467800682af232c00341559192001a0a9c8c7000d05463ba8006829f1dcc003414d8ede001a0a5c769000d05263578002828f1aac00141458d42001a0a1c69f000d050634e8006827f1a64003413d8d2e001a09dc671000504de33780028267001c33680048233001c3358004822f001c33480048227001c33280048223001c33180048217000c32f8000820b000c32e800081e7000c32d800081df000c32c800081d7000c32b800081d3000c32a800081cf18f400440e58c560022071c62700110386312800881af188c00440c98b920022063c5c7001103162e280088187131c00440c1871a001205fc38b000902f61c4800481770e1c00240b98706001205bc381000902c61bf800481530dec00240a5868e0002049c3430001023619f800081170cc40044089865e0022043c19f000902160ce80048107066c00240818332001203fc197000901f60ca800480f7064c00240798322001203bc18f000901d60c6800480e7056c000407182b20002037c155000101b60a9800080d7053c000406981920012025c0c7000901260628004808f03040024043817a0012020c0b9000900f604480008077021c000403980fe001201bc07d000900c603c8004805f01d4002402d80e60012015c071000900a60378004804f01b40024025805e0002011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x381410843839c02083a1bdc22d07060e146ff837b1c290e161c28e2a87070e0c71c41cf9b8e073a0fccdc503f107a66e181e8870f36fc0f2422d88d208b41c38dbd071e37321c3c3871bbd11a66d384659b26118e6be84619ad20e266aa837f9a7e0896695820d834e34520fbccb30395069e1be81a7044a083466a8cb103ed069e0d38d0686fb32741aecc731911028e60180a2846f300405141f3846e07cc1be8fa683e707cc7d74237846e0d741be8fa486bb07cc7d642fb85f63d741bf8f5285f70bec7b3423384663d6c1bf8f5084670bec7b2423184620e04779423185de3bfa117c22f07023bc2117c2ef1df908a6114822f06f6388a117c3851c6508a61c18e40844f089c114837b1c3d08a61c28e30844f0e0c71f42118422089c1bd8e1a844f0e147174211870638f2107c20f04220dec70b4211870a38b2107c3831c75073e0e7820f071e375a107c3871bd107e611981f9071e374a0fcc3871bc907a611881e9071e37420f4c3871bc5079611781e5071e373a0f2c3871bc1078e0f18229036a336c10841e3834e342a0e5c1cb044e083c0fc8cd68397069c68440a383d20d7405181e50396078c1c442ff9eaa16cc7ab42d794121d34401842683a32b342bd8581038a0742168c18f0d761ad2140c19105fd05760c881b7030a057212ec18f0501002600482d683f70bdc12e415b95ee2a845038a8482b305640ad81fb05a1026623a8b6508ed012e06c818f015e101c11f809880830104025847288bf11e459384728197064c065445b8fb22bba22cc7af15d9115e00088ac88ab28c457a434b80020d2a229c0030d4d11460cb8a04889f24d45784441925e2bc221fc9cf15e510de4e38af288632724579442f83220572216c1970995023e0c7808e88570634019420384062bba214c9cd15e506860ca81a0833306642e641ff83fe2bba213c1910e8510964e28af287b30f64578442194662bd220fca3515e9106e3d58aec882f1eb457644138f4e2bb2208c19d15a50f861f08af087af0f5c578440f950e2bda206ca8b15ed102e5418af6880b28b457a4401951a2bda1efca8915ed0f765428af687b7063c35a43d3801219321e8c5410a8e2c020fdcbb3120107ae3458aec836b07ec0f58cb7033e32e464d8c9f191606d463780dd18e107ae64d81ea879708d418c82ec87832bcc4ed86f903bd0ee61ce839f02e90ede69d87e31a790a161428af487670024318864c875f063446e86910ce90e261c48c1483d707ac651433f867e3dfa1d6c33f1ef5028e0518c4086bb0d7462843ab8fa22bba1d4ce6d07da39ba1d3cd8f108a36421d2cebb13363af21d1cd8f109636421d0caf313c20ca44e388e103010e6e4828a5115d90e3e6e583231b910e366ce8d8f16ae36421c5ce6d127e39ba07ac0f7165603d20aac001080605521a9c3770a6509ae27085b1039108162558af304f6077a0fac24906a6061a0f6c20515dd079e191889115de16ec03181c6839b06144488aee839315fc5b48576835f03fc58b80fa835b19f447e41ab87ba2bc20d1c18d0ce902961358aec80e701cc0528174826f25944b08180824b047c59381248207120423e8b0081bf39b41fe8e6e80170e2c1c681a3035606cc67181af03da079c0058137035a072465f8cc1039a040c6378cad187a037a081cc4518ba07d46378cad020631320facc6b18ae31a463f8c931936329a0f3c1e718f207d40cf8c8e83db07d40cf81ed192632a40058cc0871b069c687438b9a463442105c1a71a1906ce105838b03d632a40d981ed19290e2e65e81eb1936328a0f5c1b31922323c0e681b5835231d20d9c1a903ce31ea0d4c1eb07160e340d981b5071206a21c6c0a318850e2e1ae8c52871330440328c12870f376c0038ddc870b389c0028e2887072bcc71a83391c6d0e0677584bb1dd10dfe57a8f4d14a63d2a19fcaf51eee0cfc7ba437d9f4206747d141f39f5200247d541ed83ce31fc0f9835d035a316a0f3c1ed06fa028c0f3437d86ba315a1bdce1306f238421b0caf304f6060447189c486bf363c15d8d9086bb313405a8c4e81330264047435b88060d44226420191c2278433d88fc83fb2bdc5458a8d12f20a7a03bcaef03fa01dc100435993c20a5a1aac9e10d0a237c47e415586e20e741a5415395ea05540a98a2c86a722e4482434992820d221a7c6c3103d0d264a28186868f3cbc2a28f3083af16bc0eb4345867e2bd21a1caf10472060c02c82748683017c1eb433f95462bda19ec5870b262c02033c24103060114080406580ce019457740d381a603540ba433b929a255c0c3433991ce0e84578433780f2021c2974335945e2bd2199caf3139a2e6c4e743318a662cf4296432f93de27d4581406780ce1a4c578432d80ee060a13dc97b04f50cae46f818086532bcc4bc88df138d0c6e57986f312f6271a183c5af060d0c562d7857c86272144581430d87b62bc2185cd411aad0a9e6c782a71b210c1e1bb83e285532abc15443058d6e0a02103caef040e2cf412843038b4e2c020a6c14d15d90c063c182ff8e961d0a17dcf5f03323d8217ccb5305c50bd646d89cc85e73aec2428ebc85e33a5475342ef9dea065c77b42db9f0e0b6a170c31d023d0b7657885b707b5066e0cd8f9485b7066c7c942d7958a2b5a168c15902b623ea166c2e5169e0b82160c8c115e9)) (q (ReplayFast.packedGroup 6 0x278c4eb84448bab0c8c41c45d3813e11222e8c6ff04f5173e578838b1ced139e25b80b308dd0d6e201835109ce0d6a2e6caf311b62784218407f851201fc146442f825a04bc580417b82c205ec217458988060dd4272451f8c6a0f720fbc56503ed110e2218b6f088908960ca818680df01bc29441a789ae086a051c5891a4e028c64381a715de0c2c2bf82248983147c26042ef8a3e0bba23bc58908ed0e0e290838283cb162429080a303ca398a108c52104210d762c480a306ba36ba113c521044d124e2908492836b16240da41b38b1206ca107c5890a42028c1074469814616242908468871f1624051838e867f1624051833e845b028c2c48521045a3a222e5c0a30b12069a1b1c58901460d8a2c5c0a30b120d746d4447b8b12028c112420d8b12028c10641f78b12028c0fb419f8b12028c0cf42658b12028c1328d8488e7002c23d437b8b121484051837a85ff0bfc23942fb85fe0bea119c2ff04650e0617f8380898b162c26244c38b16130a117c51f045d08c628f8edb046117262c58f068b8f162c78445c58de21bd40c045c3863207ea2e0c1b7037605d22dfc1c3038a05d22c0c57d168e16022dec3e7085a2c022dcc96912d606022d5c5b1030a071a2d4c03f01ed16766c782b91b21124624484911601166e57b880b156a102a2ccc1bd062e0ba22cbc88308251656797856b1e61164618c80d105cd15e60518589041a0c2c11283b71a510fa62bc8b7d0af50f9e1f383e91601163e4eb843681fb03e458e80fc8b1b0ea47308e431c95161669d87ef15d9160e0cd83ad05b61612005c5891a22160c005458b9e02138c781458999a2029466945859f3e07ca2c1c1b5036515fe1db8d128adf0ddc2b6c5af0a51015602a8035085515ae5238a45030d15a625184a91601159e1b7847f08bd159665781311959158e4598334828f051c09d8180887710ec21980fa8ac32ad4310847880a700d4029842a8abf06f418e82cc8abb294c57a43ab95da29443ab828a82af23fc0ab88fc852b0dcc1a5414b852a2bba053c14b07550246053809084db1834136455b8a5214c41b7808503051476124851c8ab309240c388bb1209146e28d89048aaf0fcc0c145558fb6061a2a9cd3b044234f22a8c18b1071151e6c7884f1b21072e1db8d2906f906a67578ec0833f06a40cf81ca846f07ac34280f6814708dc0f580a28a8b392c73045419a761fb469e41dd8e9e220c0ee404181f603dc020802f030514fe7978a471e6114f607d802f01ed125675d84951d7914ee78a8f248a73214c0c345379a761fa469e45359ace35ba296c31d05c9149e6c788531b2114961ba85288a4708f411f817484772bc42208baf047514866fd82c11bf9147e76e84ab1dbd145641e85148a3b061c0fa88b90a372e3c4814519884e060228bc37506610f4e2dc83d28a2b210c58145139d663b12048c091011d113e5788249030e230c22741418826050420b4511863e2c02287c77b0efe0602286cd6f1b05142e47f8bab1201142636083da8a0f1af41ed45058cee068a0a1c8bf11fa050c48245038d0a294447e4501837a15da27fc0c9160113f60de85b70aed13ee43c84f489f313b443644f790e613d63be886c89e716cc2bd44d58492213426a44f18cf6068a277c7890f0e0602276c7850f060602275c67d0345115e0c2842e843722cc22b4215842a086c12944e989c62bd455083dc89cf2c8c22544e586a20d2a26ec3750695136e01f81c1085513665c681eb13c6028407b44d7940e28240c044d58526211c12444d3940e231422b44d185720a1a267c0ff163e03e2266c09d01f50dee1bd8eb0897f3a6c758446d9d363ab2235ce731d1111a60f28e5c88cb391c72e43879c8e398a1c1c3870705118e6ca8da888c336546d7438f84ca35fa1c4cd6b1afd0e166b58d84844b08946ab437f9a2e34ca0d3c1a71a590df668b8d2c86f70dec2368e9c86f708b42358e8a845b083c1c78e74841f07941c28e5e83cb0dec0f2820f045a380a1bdc37b1c9107961b181e508d237021b1c35d08ca36aa1aec33f08c6365a19fc26508c23602132c265071235b2132c22506fe3562112c20d044a350a106c1a7041a34ba0d3c1f7034e3462019c00f001a063402f826500650c160c786cf06090c060c88a0910260c020cec885033a279452b8aa915a508ae25f8362809f12fc02741a9835208aa0e5c1a9193e072c1be8cb483ef06a40fb835d19410bee17d833e88e711cc19f44cb9e563cf2264cf2d1e75131e7958f3a898b3c2c78f44c39e163c72260ced9046112f675b8eca896b3ae476444af9d6e3b22250ce951d51127e7348e7e893739ac73f44999cd23a0224bce6b1d01124e1148e52839f36d40e7448d9b6e073a245cd8d1b41121e6c58da0890336346d1447b9ac635da005c00b1a9d08ae64f81f6835308ac0d48c76845731cc64641f39f3207ca109cf9703e5082e7cc8f9c83c73e5c7ce41b3836634da005c1b3001634e20dac1e31a3506ce23d820b0456084c0da81b319c111ee0f18d2088ef078c68e41f39f3607ca0cdcf8b03350cfe7b8833e875b3db41d642fb9e920bea239cf4705f508ce7a2823287033d0c11942319dce08c2117cee5045d0bbe77182ef07023bba177c2ef1df511b6743846b9ce20e3e72d838586f63912114ce0d0451089e70482268423) (ReplayFast.packedGroup 6 0x8ce11985828b3308d42cc4579892a060c247cebb091e3af20a7cd8f05723642053c193030d01460a780a6806b00d402843ad88d211aa16dc3ad05b507de34f81f681471a7c35580a28a431aac34f857888d7195423541e58d561a7c29081e486bb1a7c355835c8943195425042f18caa0bc2234c69f0d5611a21c7c69f0d560e3a19fc69f0d560cfa2c5c69f0b950d8e34f86ab06c511ee34f86ab0b1511ce34f86ab08f5083634f820c833f1a7c0cf430b8d560c2a132c6ab0d3e09921c6c6ab08e5002e355800b1ac635e21bdc6550d561a7c290837a83370e340cd42db871a0b6a364c6551d191b163558d5e8d871aac6ad422d8caa3a42028c0510855083e35586550d3e083c23586ad0459160e1c682fb0b051aee1538d7a8ad7199c0c9856a8d730d1405084428d6f366c6b383888cd3028433446b58d561a7c688847a88c311840f446b395ee2a8431f465987be2efc32c46b181060a42322caf712c61912357c80b15ed1ab672b86131cb10e367c186211f09085e6c4838c842b085410b810285730ae415a81828d5735441218d528d5317c479346a791c623940c046a593b62622231c463070517ee37b88e50bf51a8e34f8c9b0aca0832350c55d0af51a6e34d869f98de0374638469d845e3992211c42308f11a6e64d819e8d33012c2df4225891e269c112425d816a097234bc6910d2b1bdc27844e786ee187c2734693890602ac04c468b816611ba343c1e91b3236b233cc453030d19de201817488df11bc5b78470809301240c1467584a6159c23a86738156060a0f4c52103d10e0e290838283f314840fc448d8a4212320e7c521039d083e290820e88d31484234422d8a4208b2338c18304a60d5c2254367868a1002112c22503050d2e201836706950b5e3b082d6808711e4021846e8cdf18842064429977a10a2336c40903bd19ae1d28eaa8a6b36741c683a70a69175603181248a170b9417c85d483eb09240fa86830a1519a61a28aa10511199e2a6854f0305178669d87f11a79105e73689471cdd05462a785e0828305040a8841686672bcc4eb88db0665037e7368e6f01be155a22cc459171e105a332c005030d17862a685e08cc7026c080456d8ada16bc330c07b0a6503ce07580f30ef61d2c3b0851885eb2bcc4f882f48cbf2bc41f08b1b03551976736833b1cdd196e57885bb00c60f5a311c2f70be704a431144ad895a17ca32cc409081514866dd83091b7106ce29081b30cae34c20d9c1b31a91195e69d8d3d1a522d2c69346559d0a1024741451989ae1462329c345153e11221f9c93f07e62bc2328c3450819136648084d9120902c605480b10895141606080bb08950da61b4834a88ab2384282441f95ea11545d6841e8c9f1afc1ed42f985f20b92236cec11d860e94755846c89170bdc06982e2851f0a3c5918290843f258c2454217842e087c129464d9b1e0ad46c8444d88962c8c22642e985c62cc4174462b95ea122e54f85c68903122c2408d8f1b22361c5ab8d7a866b2bd455083348b8f2bdc1ee8ba70801131631a8acb05c5130e73689551cdd130626084c4846308c426242118462130a0f4c1e9042114860d98d4a898b171c26242298b8e3c6a113c2270a4208a472a4571844e3942117c2271c9d069e76b822e80e304140d3406f80e215c403745ab837216aa269c97509a5136e1cc84da8bbb0e743154589872e137c2c4454b92f217721d7c67d075d0d1e7978f31068e152a22bc4e108ad192e3fc86b90d9e0f6a18fc5b5063e0eca2c2c5851a790dfe23b837e8c931afc369825c8c8f18d41ef4645954a0f7a321cab507bd190626f84e102e918fe40083dc8c7b13bc436463b953e2bda31cc8bf1556262231bc4d7081d18ce37c84fb9122202c27d462d95e60ce44eb84288c57137c14a445b9daa08ba0ddc1bb028b0184215413d828a04f422d40db81b2036c0ba462982422c6409146278982130a30bc1eb01fd0fde1fb86171601189612080fa8c47026c0d741e1858207822e4cec105df172476882ee844734ec1118d3c85c3018c17045558fbe155230ec0490495186e4048807030105460a881868c2f39b43088e6e87ef39bc73683f70c2b0e2c57846139cda2db473743fb87ee0fec5804611927e0fec578432b91c20caa2f7caef037a17ba307c837173e20d20f3c6f30d7a1fe40f340bd817a060a305cd7b074e360c6cc459795da1a142cb46098b6214bc5b285ea83ef321c0fb442595e610fc5cc842489670f9c259453181a2092a05bc529016e14c20f3c9710da60f6a0e6c1cd03cd181e6c78d91074621545814605838a00341cc803f0bfd180e096812f07a209021c6cd9f071a35ec6c1430d95e206ac5b0830c8b1f2bcc4b1858e89bb137c26e45ff82ea034c21545fb8d2217e63bf85f78cf2068a014c4bb005117d62a38527030d152e2a58b00875f1dfc1d7408f81b202bc04740cd819a033c0ba45f3894a2c022f8c5c71e3117be2db81c68967161c19e842f094a12cc21645ed96b611222f5c5b10a6117a637f86fd0301047608d8b2b0239115e0dc84568bcf278c4eb84488bcb029420245e3889a2c7c22345e18ad6000c0c145df830a14a207ec04501f91776503821a823f016408f45db95de080c58c81ec8bb32bcc37c89e1086d086e46f821a804f009c092456395ea060426b85628baf))) (q (q (ReplayFast.packedGroup 6 0x16c128477395da1d242cb477183d6104a266c12909991dbe12482c10a3502c628280b10a5d0da61a683688ba717f424e85d28b0703047878ebb0b0500ae0f6802b038d1db604f87478906112204bc097011d1cbe57885bb00c61d1c32d46438e5e2bb22cdcaf7159625bc3218bbf0b351dae26b8af68ed32a842074767953e1c721e0c3c115e51d96204896308990f0656583c08b8305d42e0806104111d8e201835108951d761a2840c8eb7295457a46e7897610c2330cd2715de2bb468883b70dcd14a633085288eb3168c2d6842e824304bc25881208eab2bc42d7837307ad18a61bb856c81f3011409580f888f311e43144475897627c423a47538b3a154a27fc2af09fd1d4626b8af48ceb05fc33a42a183820ccc578417d854205f2312c53d04a510d621a86248e9f129c01f80f48e9b03340ba805d02490cb601c832c864b060c11c836d0cbd0a760c4832505390cd63ab833487832bcc4b183c08e2b04a438a474b8aba15f23a3cb6707b107d646d81f48bdb17040a244238bda111a034cd6f1b1214d2023c069008e111a20ac41508450c7e3f1821915dd0c0e18f83028e8b100c1ba845e8e87120c055812901951cee34d84771a621bbc6b8826508f207a239bc96315e51c7657b8acb12c60f72380c33f0e011b360fc83cb0c151aee09486cc8b17326c2b2858a8ce72bcc56586e88b23212426a45579c861c72138caf107b22dac13845539a7634f457683b715de154c39b451180ea01f42ed44d19016102a230c40908fe178a214c2530bc50fae57984290b990c2e17b82350b2107a634d84771a621bbc1be830b0c52359c19f81e90d7611820e0c1c1067214441f5858f15ed10ae528872087d72bcc37e86ff15e6144457b8af512c6202c1f543fd815e0ee20e9c4b703a50fae57b8a9f09ae0f72042c3fd0aad01ee042807b0411033e067842a87cb026c26841c195ea07041f284e30e750f9625b85b700c614441bb83e307ca0fac57b880b153e2bcc4b183df0c420c742b6867302391d0617884ae83832bd445f85b700c612dc1bb81c115e5104643d84108a232bcc5658af6861f0c3c288473f8a2a207a39ec3c7079203d2044c1850a120224101473b95e62bdc565821e8e73279c3428296890b2bdc54f8484850b2bd4528874b14120a12321caf71016190a2f5c1890bd51cde10c81828e6b02ec39a441193ca104239ac0a90a5510465618a99082106b647081ac8e67020414341c193ae1cca0dcc1c103711cce1eb83e311b624fc28d473180f602142ed42b3856e0acc0c1417d82fa0a72397c1cb1a2110b6097842c87033cfc1c0404d83d60132396c09b01fd11ae195850287070e0c23541ab815202e40d541cb86fe1bbc0e586c2893302a405c83e2837306e40ba44179cae2bc424f84991cda39bc20b8e65128608bc2fa87299b3207e2393c84f0cca0ae21a7c841069d1bc611786f08e4b321c35147239cf608b224ac463074e09d21c7c275071e0e9c2314007892a001c1fb4721917e23f238fc8bf120d1c765788e57071618fa38dc0df032619721d4caf11cb20ea437a47198dee135a38bc5230915121626b85c6800717d4001814e813302bc04c41f3890a02620cdc19b03e51c5605581228e030e9c230444f83f2089a028c05110710ec62b88e6484771c0432e4213876a0ec407a40e395e20924227868f0475030e06180e283c7078c1094711833e0df2378ce650cf339ec362447181820dac23842d78dfa17a427782d68c53359c6b783850de1181675a8ec4894302cc31443839cb2119213acd67067e118c35d838282cb08e413a41519e5e0544798410b9346058c4d281650cf103ce085880d01e51236008800f0c09089e2468226839f073c1134493891a124a105c1cf0925066e0cd820a83c7066c0f1422d845a128236ac22d1d491b161168ea2836706cc36241f99b6607e2361cd470d8512ce2c984b28d2f1b5457646598cb22bda34ac8e10d2d087e10f8af680e303bc03845ab91c21a521a5c34d069514262d58aee82ef02940bb447b8da614221c1c47b0705160e3138ec50b051c2644887f510d90d766cc846083d30d740f447078de61bdc0c0436595e208e40c1836504e106a61858384834f06a40d346c99cf21b2223cc3a71b31038e0718b008087010c23c470595e6274c4f7843e8e071a3c2294701832a037a37dc2291e4d184e05f81828b9f1b2430985ce8deb398437546f18c160a9c6cc46679b6207e205ecf2f0cce3cc2021c043007202f2377cd450d851bb629b85f4815b02b414e46eb9cee1b220edc32503b50b4636782d08dd32bcc4eb85e903bd1b966cc86e48dcf0df4185433986722bca2e1c0d10b851b967308dad03d2392a371c30b1ae1130e1858388892b39b473784c312a22c0a112cebb1d7a125411246e19c9a3982112c9ab04491b7e73b86c91d3d1ade0a780050be9182e6b88d7b0c16360c35b46dd9d5e172236dcdad03d11b661858d711b05160e22d84c70be23c9c79b83810b050d8e1b183828d031a0447f46d79e5e15ac79846d58fb61d4420d46cd815618a226dc05d019e136a365c0b302391a3603281248797034417b83ca88ab1a3422a446988d2083c23586ab8752390a31fc46508d5122657b8aa50c7d04d605581350912032a34fc80d084f1d842134655885e04922e5c6910345) (ReplayFast.packedGroup 6 0x4b207bc1cb15e603dc0be86ff0dfa135c57a417d95da05f431a81cb10e6200427a41cb82fa2d1c34d8477036636940fd81cf0cce1e6c6bd8495039634420becaf301ee05f427181bd0b6207220becaed1a4e1c041db85651a2206d43e884e503b62b2c64d819f0cc21fb46b8822703f211e429a826481ef2bb457a80f702fa076c13b80d1037a0c741728d110612072c3d881f684ef1f4434d847683b71f6c6d284e51aea073c333830b0fcd05f65768af315ea294455087570efa21cc56580f30e121bfc37e856281ef2bb45798af514a22a843ab80d10c6a05f44bc897b0a1e129c0ed887305860284364863301ed076e5768af515e62d1c550817d12f225ec3fd80d11b4a076c5a385c283b735ec213818d0b12326c0cf8477036607ec0e78667092a1f4418e879e82fb18d42e3412d8f9e073a051caed014606cc34d84768147002c3ff87eb09261fdc6b387eb0416369424980a3062e03440ed84bb01661284090861f025a09dc3f7412d825a02cc17b8235062e2bcc57b80d10e6e06f41e5862f0b3205f412087ef054a0a6413c83030fe2122427180b683b7359c17b87eb0416369411a81db0926028c18b8af701a21cdc3f487ed10e60a740de8af305ee2bdc2cc83cb0aca326c3fa88670f061e143be836104f634a435a8c870a0e20bc3da8646853b06f41e5862f0c62034457982f715ee166411a87f5053a2bdc5508af4853b171c1ef84e30c4220ac05985eb10da0a7415786f904ee06ba3fbcd7b0fee12523ffcd730902124c0348c9b033e190a3fec19f08ed1fde34d81cb1a211fc6253835708851fbe059823505391cde39b8409094e0284059878b0c3e05f403382a30e85028e57b8af315de1fa45658d750c66028a3f6cd750fd9028e05187ed9ae2085a3f5c4e50fd31a6c0e58d1083b72bc40688d11036a06cc64d819f039613946ba8493042e12546b88d7b03b619823f3cd7b074e1f123f2c129013a040229ac633190d13960058d75090112566ba8d870a690c6620184e483f7034424a831903f51e763808d67001635cc24044959af6002c2438481074e359c6b9433f867e125222cc45915d91d2625580fa89ab135457842b5850e0ad441c45d78a362bb225fc90111fe0b042eb446d897e11b20edc06303b51b260f584128b9f3a6425f879c8abf03442af40e395e2236c07143f189c607221f0cf2f1e6229142a680a715d90ea61d485cf0dd500be57883f107c1009e01780268b332b2c5668598884f06043a4842688cb1bac36486ad08c91f8e23187e18f1e178435b47dd894e0d423edc1b30d3611da2d4c0a1094e0bdc2d4468980c60afa1acc68906b11f66320856e8f2f2bb407780e914a219f43cb47d783c618d40cd42638ec2098a38cc6f30e3117be57780630bdd1f5672c8af1092e127c355822e8cc704a433147d383220ee21ebcaf106e20e741eb47d195de349c1db83328f9f01a433347138a6a361c1e58d7a87b71c4c1ed47cd8b4616b4580431b93c20c6a3c8c7910711139e01681828147326c2b280a2893725bc20484e6892f125c24d86ad1cc918f64f086f915960ca418d863c89ab018c2db83d688530d34214437d8b6e1eb2189c69b06f905b649d893902da0c4c26a47c993c2236c2a3c5470a4e15623dfc241055e1a061b78330824f04a405581268ab3092434085588853008400d842887371efc1cd43339a621bba09bc1370665196608185e286cf0284146836689eb224427a455b8c42102432c402b8056156c0f647c7894e1ae23e2cd871b391bd65788e5707161bd23e1c3bd1c8510862108af48d732a7c35c47c18b2e11223b9c4090cb1029e2f080a68bcb202c2064421814a17945df842089cb0dc427242f595e6278417a442f885e2bb2328caef00c62bbc0c285bb038d180e032818b0f8e17ba2d3caf11cb2037c24f436d95e627841b645978c421942211c2530845152657684ed14a21d5c2cb454395da1e0c3b9442f8d0a104a157c6030a86152421742ad85660abc15982ad0b4d0abe2d382af03051d1e04e87468f7f2eb447f44278a1e109a3ddc31d037a034417e82ec8f6b2a8457a431589c60c521b6c32b086108e600f802115e20e4c11c836d0b5e197a3d9c67d08551ec6576868507551ebe074832b09d513f61dc84fc8f5b0ee42bb459181aa00fc2c840a78a82029c2a946cb86321b2a3d5c32311220b923d4c0f303011ace37f86fd09ae0b5c4bc86b28f4f015c09247a594a20cd23d1c4b9076516d647f8bad1205169e2d385b51601189631284488f430d14206465b95e212dc1bb865a866b0cd457a479f85ee148c175479d85e63b02200c669080113ae3c284ea8f370c2c5a385c28f33062c0c488308e3f279c3428a510e3d1e5e57684ed08251e5627085768f2709ec57b47918d361982290c52115d91cee46e84f08237019418c811a8e0306cc0da8d108b3f15742cf45ed8e0207a2239c4730e75164600885ec88c3258c230408981122bba0b6c16d0b21163e5798acb0b1d074e0e98af088f7257c23d4743813a1d0a208ca5708211c9e42987268397072c576478f8036005c2a9478d804200742a9478b86ae11fc226478992f6141a3c3c1eb01ed00b61f0802d07ad13462688af68f030164138477f977e102a3bcc2c1052d08ce7998f6904651dde4008aa108190d461a884448eeb)) (q (ReplayFast.packedGroup 6 0xc74328458388b6199c37885128afb1d2447f4559842a1dd41294543820615a4225451981a2099a279c0d300a91336688829289930ee42ff44bd844a144a1e9c4b907a504960928af4890f05cc68844759e2a11d2240ce5715e20e2c24f41db9c86076a114c229099111ee2f884c888eb17c479444599d6a3b1a218ceb309790c0e18184868017002c243438d871a121a20fc3030901105e005848087e30e3424042ff9ed20bfa17dcf6905f50b6e7b482da879f2b2c57b43cd879a0f3a194c5ad065105c6379878882d705c40b543cb8c5e1eea02ac39f00a90ece4b2847a85cb0a941724391834a0fc218cc391063105f637f817c86db069427942df8d861c02152c293054902460488174859f17142fb421985e212d20fdce430e6d076e72586f51d3d06fe12d874282df27842ac412595e604942cd41418eb615f2092caf3024a2bdc4008acb09d225e4576897b09da138c57a8aa10cde10242b384e109be036c18e85990eae21cc2d881bd03b6294420f88bb0f2e050422c85190326062c3db82190bb500a646d89e1086211d40148252824b16c409281bd03922bcc57b880115ea2a845658aed10e61d5c3cb81fb0c4215940df8c87193605bc3fe85350d9a3cfc005831b0902390c0de81250e26124c068831d07661bbc1798e990b320e9c7b48f210b623b3475582f70796012c1768d7b04b608f46c187430f5a1ca420b802b017a1bc4178817f1d6612bc0c185830d010b0e040827e824b2bd431a8af315da05bc528875710e616c457b8aa110020b7c317863105b20b3c16181bd0a86236c0df879703f6025c310872d024a1efc4338771099d05be4398af7100205bc27a41258b322bcc12987bf0e8a04943a6805d0322193c0c184cd0d7609dc25d836c8a872bc42d883fd0b9e0614157827e837f2bb457986f914a206fa1fecaf10f0a141a1d9caf10cb619441fe81d8837f150c0df43298c320eca0dfcaf30652170c1958af1096e06fa2e1caf30df2236c194c87310020ca42e14127896e018c09344cd8d7619942664785815e0762227c891089d1e0e2fe8b008c9f159c32780b68de3390c5788e5707161bc23bdc2530e891ad6057846e837f0c7413b86b511b606fa0fac9d703e91dde643858a8bdf17bc23147678582140a39bce4b0de91cce258842c8e5f321c1c7472d803a05fc01545f7830213b42fb466593c61b9a2a0c5410bc21992380ce5715e20ec4380472188120f721d4ce4d1cc20ea21d6c38b075904ce6c8884f1b1d0086010801f01bd044e08881130cb9046608c81330cb91c2600b801901bd1c061c586788ddf2bdc5798acb1002258c132815b141219ca332c6650aa51b6e2c4817489f32bcc565827b086d0ca657989e1159609dc19484f88dab119474f46cd854a3442364c3a70e511b1637584128d870ec421345ed9c9617b20d4c6e3035117b61c485ec8b8721d457a885d0b862bb235ac6bd04ba04722e1c7570b851ace52884768b9b2424489843088eb11d42e641fb95ee07ec1ef869b92f6135a2c6caf106ee12dc39744d391b2134a213c6790b1a109a236c2a70d0d0bbe23682ee8d1704a43964689874a3aac7574677835e03fc3a481eb0e410d0657885af068119863f38d6700d10e1672583848b9f0c742ea43879c9a0e1a236c46d0b9d193e0c28643880e19da30ac0870e6514b6068852c85cf0bac5a382e689a722cc26943cf879e1c5404240df81be185231ec2930fa2344a319c3770c3e12dc345460b876e1c4426144739a4e11ca2f7c0a7098517b633c84270d5a39820e5c1cb02e90c26184887305c501560e280548bd7199c34e45c395da2944217459982561e9a24bc0c1092d0a4e14986ef0d86195c1894591858210822b8c1a90d0e0dfc2a4c2a708f101de5778063063a01da29acd1102e5148668882dc8433060c10c84588a0f2bc41dc865a89cb2bbc18e85ee86830ddc25b83408943199c3ea449787a202fc216434195e20ee41a08174892b220c3d844898626130a0ecc06303b1094645f89d71209015e10a81ed04a205fc02b825281c72bc44f880e288f71bcc32744799af6130a23bc68513c223fa0b9c1730dde1b0c32b871088e71ff469886c30fa2344c388412d871a04b2227c63d15e5109e73e86c4882739f436a422d9cfa08b21cac571092d0e262b88e66845f08bc24b4385845e399a0fccd9b03f10dfe6cd86da86c31c046b943358e0235d2005c701001506ce0d98d72863706cc6ba43038366002a172c52107090b762908388854b14846b842938d360dfa0cfc69b08ed05ce0cf837e82df1acc57b416b82de05ac0b9829311b6146a09bc13715e50a7623985ec85332b2c31942638ef6098a13cc68915dd09de18d8af284cb1d9c57b41fb8eee2bda0fbc3210f45076e3d28af483970e542c8417d81d61eba04bc407012d03de3fc847a814703dc577804b09b6190457980f715de028c57a817d15da21cc3ab8a5103960ce447788eb11b6104c19a8af1034a0c5403184b70f860b720e5c0f70e022bbc0be869b0c86139457a81cb15e62b2c37c89e106360ca42a441cb990e072c3f68227089e034418e81bd15e62b2c366860b05b20b0c05087370bb21cf410985b10b0105f607b8aef037a05f20e5cd291936159435a417d9b4a1c0464d81fb033e073c32186671aea170c3f3412d8902) (q (ReplayFast.packedGroup 6 0x49675587fd0606082c11787410a721a1c1c281470a7e0f8438d838f0249036e57b896f01b5051e75587410bda1d6a093c387082504961c385c280872bcc57b87fb0086034418e81bd024a2bd430382cc808704943cd80d1063a06f4092804309b616243cf40439a2206d45768af51e423c3c0218e5715e2056c69483a71af6002c1798eab024a3694721838b0416127c0a386351d9a0c4c149831b0cc2199c34e84af0c4e026474c85c30de215142b0868708b6049c36c4147824a034418e81bd0599049e1f082fa81332bd457b87fb0bee2a844b1864513ae0a145598aaf028d010e2db81bd02b6034418e812704f2139425b806315ee1fec0928af5154219441bb80990c4211bc05783b907c6010c1968409017e14cc271851f0599026618e84b706520ddc0de865104f21394068812700c616dc57b824d09c62824134862f0c8e015c13d8099031a0ee40ba83e306960cb2134c31d096e0ca40de86510b6e14b43d682fd00ae02620adc15b15e5098e38382770741056e0ad8aec84b72bdc55a83ba82b704940de82f70a5a18d40ad8af70ff6096c27184e904c609ec0c680d90c81096e0de831d02b6018c0ce812505ee14b431780d105ce12dc19485b104d2096c11e823f07720c1c2c080c50b32173c32a8253055e09b20cec5b102fe01ec304416b8bda0674343415b95ee1fec0ad81bd024a0bdc296860715e9056e57681250f36034418e81bd024a056c26d85890f3d056e0ad816b05ee3b343178631074e35ec1798eab1cae2bc47908e9901a20c740928da51c86067c1c583030416127c3a08af51e1e189c64d8599013a0bec22d85610de2199c3e2831b090d027652888db1e5e14fc05e86d7055e064c04e893d0d0605bc2be419d852614320b5c0d1063a06f409282cc82b7034418e81bd024a0b3457b87fb154a258c3238af7154a258c31a85c709c618bc31885b101a218840ad83770a660abc2e7415b93ae2bb406881bd024a2bd40ad82f704cd056e57b8aa512c618d42e38a0915e229d40ad8ab3155e051c26d85890a45051e3ab81df11b6067445f8705085605ac0a3824f0e7d17be6d2868688f70f4c31386df092a0bee354847b05f5170e1798eab0d8a158422d82310dbe170a08cc02102321b8c2f747958dbe1b8c231478588b61b7c3c2422988ea08a23adc627098e158417f845b0eb61f5a2e1ceaf0b921e0431a877e845308a417dc04f05f6170a3bfc6fb09960bfc3bf819a8f0b3abc3c247898b921e023c2c5c904621e0637d84cb05fe078c3bfc2db0eeb0e04787853a8eb71d6c16d47718d0e1f8423c476988b61d6e354804e882f0d8420b4739866a105a391c4cd06691bae29a833488f306a4236c46d08f20dfa371c0210e12053a36acaf1071612ba335ce5715e21b843664217833e121c18d8d11042d10f621e8e98854b0e1c36a404386ee2bbc2dd831d00c612dc021422d854a19ac116411b9cae046a366c38b0d89186e1c5846887a70bcc152433f83521222140c61b0501079614e833f1c9a0792193c3270c320f4a2d6caef036e16b21c0cf3907010bee79b82fa809f3cdc1c0404d809e01321c4ce4d07110bfe79f82fe88631c8c218422d845a10c2178c2f1086112be39184ae896b08b425742a5845a12d210bc2a5042d119637182168827119420946a788ca3a82234c6eb1d410eb623483ac8ab31564577418983122bba172c6350f41081e113848080ef3444172404380ee081c02183e285030a040c042cf8d4e0b3a0eec7fb107e07722bdc79108c500ce025858900650eee57b87fb0ed1036e57b8ab50ff6102a019c3930b5e12dc2df86cd0af6036c0ba805f00660eec18346bd901e135a0b8caa10ff6220c39c87570d7a05c44bd881f104a102a39ccaf70ff617dc33246c395e6276c57b89630d851cc6577817f0e6209fa02bc05715dd1cde6c786868e5b2bdc56585f68e332bcc4f0827c8d672bdc55084d7049905be46d816e8c3f236c359403b807611ba2b0ceab05e6144a140c7610501102e57b85610815181e57b896f156a18d43bf85f087d7278446d8477122a0faa1aaca5111660d522b0cbbf07bd15061bb802c8a730a946c1440795ee093439085608133101c04c449d8da2210430741a79d560bcc0d34495862e116a09cc49515d9047e1a380bd062204e408f431f8bea2524303431785e6181215bc84f0a710a8e2ce831e84eb359c6888d7b05ba2bb43f1827483ff1a0474c418982fe07fa04fc09f056e127406540ad8c3e08d418b8189054602b2192c32515e108366b38d11052635bc57682e5041a15022b8c0610a451506343859d1ace15c4343831f8a4e15020ffc31f03fd036618e80d90f0912f625e845a8e2721e457646f795e603ac07486f707411bd62df82cc8de71e040c146ef88c60e1a213c679084e0084384814f0d0d07ee69381fb15dd15263c8835c89131ca42a481f883f72bb468883b70911046e0fd8e9e816702cc08d882d1056052a366c1c30f291b0e0ef8719043d1a0645f8a510e7108ce79b8232857b0af40ea43ad9cae0eb4578466d9e42132a332c5fb0f510c1607983048c9f21443074305860a0602014caf313c219b4014463d833e18f22fbcaf712f2056a2f8caf712de2ad4323423388f608ca2e2c09d0906112a2e1c2db0fad0ea664d856505c907ee1d481fa8b5b) (ReplayFast.packedGroup 6 0x2bbc5798ba7193600cc6b3856504ca1e6c6bd87911b4a349c1b0863d025a01a433383b70b1611e41ca896303fe0af41ee8ecd156a3c84181836f15de1a3c3ef86211b1e36441588823104207540a585b3072207dc299862f092e12c41e8430388c60e2417c831b1e1d0be60f28d1083bf2bcc4b189d703bd0996579896315962bd45d382651412281c37442d79af636442a442bd953e2bd2151cd670e520a8c24442ab95de10443be82bc84b7359c3fe81b308e601a46938aef15da34441db8711067d010e72b8042849f0eec3c041ff89c618aa0f3c303083e0e9c6b381b28087390c24f804283c7026c09480fa83bb159464d80330419066e38085ed0726390a0b8c2df0d5a19e20b7cd2702de2bba0afc6ff075d04e60f186350335038e37080a3854a1aac36f40438a8a2bc41c587410de2144c3c2403b891a00fc084810080672bb457b803310022bcc0218aef15ea1cb4439880115960b5c27a40338146002c019800b014606fc57b87fb15ea2a842d7839300862bbc2538af30c6a181c25b83770076160409c83c905ee028407a40a381a20e9c071800b0b12010c6888aed094e369464d8af51e1e1e6c6bd832d0d0e057c76682f31d56002c57b80a300862bbc1db8d27036a0ccc19a871108ca199c2408e5707621b545798f210aca2bc425386350c6218bc0b88c87071e19ac2b0845b050a3cbc157824a82bf0bdc050804b012e148c01f848d0202042437a40e381c62bd20a9c75901f5038e00580e30b121a62071c04315de2bcc5788af712de096c2718aa10ff617c455a82f702be0be40a982ab093a038a0afc00b07320e5c0ee863505ee148c04bc09702bd077657a800b15ee010c5778aed15e22bcc0b882f70142084a0ebc4e303ad06fe02f848c82df2bb4688860a82cf0e04790853a824b08e41a140f7897a044c18d40db8e2211e2005c00b01ee2bd457980da80172bd40058af700862bb457780f715e604942fb879b11220b5c27b416384821a32092c7fb15ed026664d84731a4e2bbc2c580988077138c320866f0076025a04cc5390afe1b62005caf70ff62bb407b8af300862bbc005887309ea2bd42fb82d68017390c0218d27074e35ec0058d11036a2bbc57683b706660cd4330849305e63aac07b8ecd15e63694333822f1e422bd418986d90d0e0e147878c9b0aca04941c38413096a1584313845b050a1dfc7978f310a7e17242a78eaf054a1a9c74c855701321c6c1c1415f8b7e0b8a07bc0f715d9054e0218aef0ebe034422c41259af6349c5778d1102721cba08bc387054a0f4c24a40f781ee2bcc57b8acb0f3503de07b8af514a218d4579804315de20fc3af8af715961fec17b8117156a20d436980d10a16069434b867d0d65045e7558e430086349c07b81331af6002c5798af7159636941058af515de3c8429f83b71d9a0bcc7878c9b08e61bac3308667045e054c2b28da500863c8429f8133032a045c69386eb08e6198433382f31d5635ec57783b71c86344409c832d190e1a1c1c78125070a0e1c0ee8e9882a72bc472b838b0d3a0c6c2578545050a1a1c22d86d90a26162c33c81ff190d05462d78352822316bc3d640f795e62bdc56580f70c6a0c2a07bc04315de2bdc3fd80f702222ad424e411195e62ef40218aef15ea03cc08889c30c960caa088ce431a4e0e9c6bd800b15963694105875715421fec0af8c870e4618f43308667045e21042b28111158a29441db8ecd1e1e3c8464d858b0db21a1c0a88e9913ae22fc12886c70c7210140b38163037d05461c282f31d56321c3a081470dae1c242e18d11071e0e1a07bc04315e62bdc5658aef15ea03cc3fd8bbd0cba05bc55a81531e1e096c5038af315ea294407b8e991c86010c69383a71af6002c6d2820b19361bac23986610cce08bc7908aef076e093c0f386d3190e183c2c588450db21a1c1c285ed0aca36947218ecd0e86054423d8387071e3442127c04315de1f7c3418a510eae143c20d41bf903e26a4127415f91060d3a07bc9d70286270c07b832a82a72bdc5798af514a22ef4550804315de03cc0b78ab50ff62b145608757030e22ec0a9840502b228ec0af867d0ac61b4c307899513da14520b7caf315ee2b2c6d283a71af62bd4528863500862bbc79083ab0d061f7c7878c9b01a211cc37583090cc2199c0b78e9913ae22fc0fa814311f62bc419c89570a3d05be721804315de1f7c341865d14a23b3457981bf1cb2236c124816f0d1e114c47f813113c614c20dfc00b041608bc75582f30e821a7433c856108b60a140df81508a3f16bc1bb865e87572bcc57a8af71e420bcc72180431a4e0e9c6bd800b159636941058aef01e62a845de8a510eae0edc76681870b2a22ec787840502b2057c342867d190e158c31e87230cc2199c11783ab1d32051c343858b0db10eae4eb86c113110c2652887570756106c0d28308897b08b4755831b050a1c2425e4495892a0a12274ce570a890fbe1f7842c86373aac3628431050a158422d41dd874e35ec00581b506660c6c33084930cce08bc25a828508b6144c36284130cba0e3c0ee8c8688b320fc17b850a87773aac17986dc8743349c5778aed1a220edc18984c2865b11cc6938aef15da34441db87110db10bf622d82858c4e0bea136c0d10b9d09a6302868908b1093633085ea82b7028432c85fd0a85))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc26780270ef61d3203dc0bd040e3c3c3a0828480a72ad4310803b0b6207dc0198071009603dc0cf8d670366107c0de82f31d323b347558f2109c2137c3208f0f031a0174029809d063a3cbc798807b0a9a09043a6409d80ee1bc4289845b050a1d04103806905263442029cf0f01a2395c0cf80331ace06cc20f838b1c8606f47668af305ee3694296820b0c5e15cc24f80530e82344404e8293050a01a42c1407795e62b2c01d831d0aca236c2d881bd0066359c03b8af30066012c01d831d01a2359c0cf81b30532321c64d874d0b32121c098806901661ca41d48d1080ef34a40e3818b060209ec2ec8c871936162c03b8217054503e62d884e10bbd03de57988db00762ad431080f71a7634f43c7878d076e16143f9825301f20ddc2d8804b00c612dc2d6810b077207ac1f1893f0735042e0de804b00c616b43a284c881f3277c4ea82a881ef29440198d67033e06cc5798ab501ee0a4c68840f780d203dc3198d7b0a1a1ca415187c91a221c9207bca5100762bcc07b80d9007503de07b8c870c3e0d541f5893f0e0e018c25b87d3060d03de0388e99156a0bcc721819f0066359c0d9841f00d2124c1178f0f1d9a3c8407c80d1156a00ec0198d670c6635ec28680f681f3051c01d8f2f1e62153c2a680d10482173a07bc6331af60c7425b85650066359c64d82e10b3204c4688829d05ba34a41ae80b38266149c35b82490d061f7c381403b806601c455a82f31d323b346b38f210c422bbc69383b7082e0d8464d856508e601a401d8e43092602cc643858b0352122411780f706ee16bc25b846f03ee3c3c05580f901a2028417b80bd0a7a128c254811e81f3051c14e8d1081ef00ec55a8ecd00e22bbc1db8c9b08e602cc64380331ace349c1b080690b1606a42448e991d560bcc7218417092608bc3a0838b0aca3c8472b869d0b86151414e8d1081672bd40198d67193611cc5798aef05321e6c6bd850d06c201a46d28667007627842fd84171c86124c1c580b3156a01c41798e991d9a3aac79080f314a20d542a3827b0e0e1a1c13183eb0c6a010a01dc0b300e2012c0688aef01422bcc17b84a70b122bd42df80f301ee0a642fd803b0c6a2bcc13d8425046e294413b89e104c6135c10d88b31216241a07bc04b0b1216fc25380d101420bdc2d481af03c6148c320817502f6019c1ab84430c0217f4109873d0eb21602059c8db15e500ee25380d101420bdc09e803b059901c601980f715e6275c46d8af514a2050c0858681190e03e457783b7033e1f446938d670b1606a403881130bdd01c607b8e43033e00cc6b381b3083e03e43e8806909262bcc4eb88db15ea29440a1810b15de0edc3408c871a4e162c0d48729045e2ad417b896301a2028433b812b044a159464d80f30f660e2c7668eab1e420e142578137156a3aac07b8af514a22bcc46d89d7028600cc17b868112c60344050867702560894721819f1ace06cc20f80f90fa201a4249810b15de0edc6438d270b1606a4394822f07160e1425780f304a23b3479084bb122a242c4888e5700e202cc2a286731af61b146d287910a26118c22d85570462186c1348eaf0c6a1e2209bc137087e36943cd86351af61e4423183870d9a3444289820f08b6186c118824e82272bbc1db819f0fa2349c57988db12c600cc6b38ab3155e2b2c1e088910e0a321c155858b105a208c0d482d6821704cc293851c81f316c40de8af312c603dc46d89d701a20af417b8ab5174e188418e81f701f22bcc38e858f0dfa1bfc3a840f98a5a18d431781ff087e166425d8af50d022944050842b0cee1e1c1578609083219d207bcaf504ca03dc2d881bd15e6258c17b862101a214b413384db03ee18d4317852303fe1b0c28b82af014206ba07bc2651b4a00cc6b3879b1af603dc64d816f065a0dfa07bc0f701f207140a540f995e60994089879b1af6159431a8d271b4a00cc17b8d67174e326c06882e904ea05bc166823d047e321c2318311064209146c8835f07d2209419e83b3094a042c07c40f7822618d40198d6706c209946d28ecd05ee3c8455a8c9b01a211cc12d812d07120e540a581c5073206fc01f8035059a0fa472b83110642164c3708f0f01ee02f41a384a50cc5052e089863504ca04f606882f70b12148c04b410b80ca123457a8aef01a22bcc089863504ca0bdc33280010a46025a07ccaaf15662bcc4b18af515de044c56081331b22208c412882101a2363c15883a30a4e0d7c1538635057a0bdc5d38621029616cc52d81f702d2091c197819706920cf407c8aef134615540c381d50216069433f878704ae131207cc451026203e42d9813d0e5606941b6825f03920e6432040f98d6e17d407c88bd0e1e1a9207bc6cd01ed044e57a82f70d86077c06e8113025602840d74113894e2bd41328da51a4e2bbc1db80331ace0d843618c870c7a01a433381df01ba326c2b2858b08f21e6c6bd812d072a1e4431180bd06122bd43618af303be03740198aef0c4602f46438c9b1ace1594132879b1af61e446d28d2706c218f409680690cce0edc2c58479072a258c0ff8ecd156a3aac790862102260c0c0c1814f0c52118c72b838905f219ac2188269075a3442184c6c3190e3b340198d67156a3c8435b846307120be436680f71e1d09a630d826908b608c41dd877e8607044c57a86c3190e) (ReplayFast.packedGroup 6 0x258c121800b08162bd207bc80b00160f7a06fc2f70a31036e14f83de81a72bc425b84d480a7034c3218052819329440fa40c39ace030a063c0030d0d030e36f811901c503062d18580812f1d7c427883881132bc4084812902c900c60188aec80d7025c57b403181823a6457b808915de2bd46d2877d1a4e064472c80d10066359c17b8361082e3c3c061896f0ba209ec0be845500ca326c76684b708e61b2c38a80691af60a6403d806b0a1a321c06f8e431e42162c24983770546127c138869d006219e436b80988187369457b880b15ee2bd46d28acb0016102a060caf5010e3692044caf5047a369457b8acb1016002c0db800f00260644528840b12f625e42e8827b00f606142dd832b09da13ac33e87d90c82115c032860d0c3209fc052841b0f7a04fc101808904420324129856b0ad216443b240bf824e045a04ec38b0cf10266755856105e61d0417e409780161792048caf7153e16e431b408795ee202c00589631596102a035c03305ee2bcc57b81c3047a03442628aef15da02842538af5012e0b9c1718321062218bc03580990bfa0f9c04e848308fe11f40818067067a169404881610332021c147409d81a208f417b81c315da2bcc5778af7098a02842538af5012e0b9c188832105c618bc03580990bfa0f9c25b84b3085a138458085a50726160204cc03301420bdc25384b701a20e4c11e807f0512110c03683570482019c08084830156027c1e185bd0b4a1602035c03301420bdc57a8af315ee070c11e80d1098a0e4c0078013043e0c542c38103096618342fe87d900d60a2204bcaf700161bfc27d880b0052188c29e840b0ee6258c338407980f201d4147409180fa1ac2040c5b702fe0ddc3208609066e0204147407b95e600a601484e300f600cc17b85af06ee0cdc1478075058501ee16982d90052138c2d78577073e0e74291407789ae25ec205403b868a0f7c34d8af480532b2c005880b0eba00a45778891014200cc17b807f09a20b6411a823d05a608fc4bc897b09de00ec13d818d00df1904088403b80161d8401d869e809f01e403a82868077029415a402995e600cc17b80a102fe16ec1bb802909c60cdc13f8081052208fc11e82d909f900a61bb880b00662b2c17b8029014205fc2dd85970c2a14bc27084df00522b2c40585970b7600cc050817f00fe00dc165823f0b8100de03e803a80530ddc019817f0b7614a4295802915962bca014c4e30142202c005875d05ee1852005c06f00162ad40148af106ee188425b804b006e11bc05585af0c82013c32f403795e201640e94031806200dc267406f8052003400780110681013e314861302a1002e579802915e2002c31a8acb073e0e7429182f70083034404b402d82e62bbc69383b701b5002e57a802915e20e7c1ce80330a4600a4578839f156a0ddc310800b009e1f62005c00b00de2bbc0148af1073a0e7c19c82f7156a034401680a100522bc41bb8ba70c4212dc0258641068218a4035866905121c8420a856700821c4c405844e801700a4578839d073e0e4c2d7802d15e62ad41bb8ba70c42002c05082f70a4601dc25b804b03ee0344237864106820b9c04b815100d60454188862f0cd20a241388407018e030a03bc39d073e148c3ec856f002615cc2ba848a80df188455a802915e20ddc07c83b9009f12dc35a403d93c21d22016c03d09c62ad40148af106ee18842d78629096e00b43108ab5005200f45798af114e629c4027402d805a060c055846e809f0e7c019839d0a460ce406884b705ee138c314856f06ee11bc050804b15ea02ac1dc8a09140e060c03582630a7a1054144403d89c600a4578862102a201ec03b8ab5091e00845398a7109c600a457883771cb23aac79086210a9a030405f8af51e1e3cc45048a070b5e15bc64d8565047212dc32f845f08e61bac721827108e20e7c1ce8739021e045401e829b15e63b3413181751af61984643806f0926026424f879f0bd2163c74c87410c4e131c17f813905b6013c354845b0ac219e434e81f90d92359c3c8407b89c600a457883770c420ce42d78151017e197a03bc4e300522bc41bb862106622bc42dd8377017e2bc403184b707b101c60d980690f8a1d4c19940538a460242014c02915d900ee0418286805704bc251810080532bcc17b8621014200ec0de85b10052129c2c480d109b60c7402581f70a461e7c0ba864107960614304817b0f7e02dc0d78067053202ac3a181ed0242027c27f402995ea00ec2d881bd156a0bdc31080d1063a012c0fb8053013a014c01d831d01a216c455a8621005201c455a803b01ee0bcc74c8ecd1d560634007801100ba01dc378851308b600cc0388ab5009600ec18e80d1033e359c0d9841f05e63a647668eab1e42326c3a68599090e04a4034807a805300a41ba87450a52166412940298c4200ec2d881f700960c740688af311b606f405082f702ea148c0c8818502f603e41e5860906f20abc2a585e900520a641d7874909f100a65798acb01a2071c0158065015605f4014820504950276133852d047a18bc04e85b102fe0674292805d0f3d02763df809d01e6015c3a2874c821718d4565855e813b0bdc296863501a2099c11e8af311b62ad4310809d063a03445798ab50c4209ec0c6879f0e8a1664129409d813a2bcc1aa8262813b1efc025831d01a2)) (q (ReplayFast.packedGroup 6 0xbdc20483b9009200e42c481ca807308d40058d7b077216dc0de8f0f15ea2bcc4bd896f177a3b3401480330162028417b8d671d321024721819f11b606cc0f380730582016c16c82c90c6218bc6d2820b00720d1417282590866029c79084e31b1e1d2c3e284d90402199c49e853d045e1b5c04c8d1102d500e61608af311b6390c01980a105ee0a1c04985d7126e24f404081bd007201841ea805281030adc11a8d7b033e079c10580331ace06cc00585b7037a3c3c1798eab1d9a028474c80131b221f14333822f0e82189c040860f016a0762040cd290666143413c868701160e1404e856108b634442ac83130892130c2518463068e0a94072405b80e60b04579802911b608d400583b90b6e06f457a8bbd0162028417b803308120df435084e3011a13643ae8523127a0a1c0c6806100aa06ec576872704f607ac1ac80f3052e016c4f180830c49012614782890cd202dc00580a70eba063404084e302ea1d2c14a834d058210cc100853d009210ea05bc1cb0632138c005840c81270bdc05081bd13c627843128063007101ce11a800b0b6e06f457a8af3177a02c405082f700661024049800b08120b2403985dd0a45024e1be84e30eba1184143804700de0634030805504f60ae40c18aed01e600dc02d4073837a2bd4579897b177a02c405082f7006610240c6806100aa135c3ae8461050e011c0c1803981420bdc019817f006e16dc104402980522ef4579402995e200a411e823f077200e417b80a102fe2bb457985b7037a00cc0398345006e2bd4049818d00c209ec07982028127148c1b880d280e72bc4014823d047e0ee400582430b6e1034271850105aa0b241fe402980722bcc5788029037a037a029c5b70c820cda01ccaed15e625ec4bc80330162028417b80bb007202c42048053017603840de834504b201ac06f4053831a2bc457980a105ee00cc14480cb047e148c049807301a500e601c834515ea135c05b403985122bd42048af304f6064401c8af1047e0ee42db80a10c5e12a4280876d088a023407684f30a4500e60798af1032208fc1dc85b7037a0bdc204803900a603b202dc2bf04060c8c2a840398016090c578805b061a0fd401c83f9057e080c16482cb058e0c3c0c582bb0a1503b60508af104a6060c22384290ae206aa072c3bb045103865798af10162102427180cb09c602ec12c815d15e2196c06c83b8819706342db81bd01420bdc0198289047a08fc29183b906fa1f740aa814105aa0b0410081ad13c6189205dc03301420bdc148823d047e141a05bc00b053e1032058c96315e5004e0098aef076e2bb2009caf7002602c45658af28163004c31a855e815b131457b40ab82162bda04dc09b15ed029e26b81fc8027004c57783b715d9026e121800b081501b62fe828d01ca112202ecb01095a0ffc3994053825209b201dc96f15ed004e055801315e6128c254878f0f1a094c01980a105ee06f469e8d3b043a088c18e80d115ee00ec036809b00a6390c32b80331ace105c1b08c9b0a6a01a42498d110e222bb411a8d7b0a1a0a8c117878f0bc21adc11e8af70156012c2b2831d00263b34255878d0af23a640de85230e9a017412080ed01e200842ff8c87073e0b745788e570de20d7413e85450432158436f845b15ea3c3c1dd823107c208a204dc0df05da18c458085fd051a002c40580e101361dcc57a409b8cb202a457a859b08bd01b6201834d02b618c4193403b9a7a34ec10e82230f1a1e3c2a982410d7612e404d4013815602843c7878d04a62bdc005801304862bd43b9844908962bdc121875d04b22bcc01d818d0a460d343a18552802700cc05580a10f1e1e341298af700162bb42f086b700a6390c17b8e991ace0d8420b8d111e42029c0558af50f1e1e341298af7001616c4009806d1a7607bc0f880ab01421e3c3c6825315ee002c17b81bd044602c4068880b05da1dcc3178631089217f432a406d80da138c05684e315ea028457b800b037a1cd405b880b01bd02b635c844d0812171a053c553014e02b46bd87c509262bd478783e114a202ec57a80b10b362bca05dc0cb01a2202c05d8237081628245798af51176056413d84210402187414840cb9c863694333816b1d9a03da05dcaf7101601ac3b98652816f1dcc3e040b1837a037a036caf70142182405880bb0812190c57a86b90816063435e85c680271e3c0de8aed0bc208f457a8a5115ee032c0538013081201b42d88185016e156c35780de80db2bdc17b8af5047a138c036800b0801004e576878f0bc202ac050823d15ea294457b80cb014e003c0098505030a190430440f7845e0262065caf511760614270845701961822029c78f01561e3412980a1037a34f469d821d0446129c3b180f701f203dc05580a10f1e1e341298af5094e1d8c029840915ee06f411e800b0816202c06f405389b6014a07cc4230ba6180407c823d04d6115c3188273026a2c0207cc4db00a503de05580a10f1e1e3457b8af5094e06f42a9867106ae102435c80f9047a03dc06f40f989b6190a065c56b084102ae57980f88137026c35d8491015612c406582b3160103e657b810301f2043a089c9d711b610fa087c963037a2bb415080de820703e44b181bd020603dc06f40db8016036a081c2f7037a34ec69e8aed0fe6161454c8a93065e2bc40e0851881f3) (q (ReplayFast.packedGroup 6 0x6cc243812d00d2199c00585891c8608bc3a0838b0abe18bc318831d00a635ec2868f210132014c09480bd0b120c74050808f1d323c8432082af0c121e6405a81d90de201da04cc5d51cae01ec1cd408b841a1e441ca874101163a646d285230b12390c1c583850b6a24f449b85f508c60e1c79085c28117190479080870142102404782f7094e07a42c485f3004e019c2df817a810f0e2c72185b5070a24f449b85c30bea1bba03dc69d127a170c35b86e480c7349c05b869500c501de787809880c7005c06885651e4200cc6b38361027607ac0508e991af60bdc0098da5190e03d434584cf099a129c09580690a1a04b464d87771d9a390c05e866708da19f422a822f070a344c35b83631e1e02fa018c45b0339009e3a786da802f009c577801715ea057c5764017802e390c2b28e5915e23c3c57a80271a4e2bbc04580870b3601ec74c8eab0c660bcc6bd80331ace105c009804b1d9a01dc0c68641015e00c410585a70e82189c5768d11021e321c64d80630352069a03bcaf5004e2bbc13783cf0016102c06c80cb00ee04f457640cd88b6059a057caf106ee12dc2d7834107720d2c273408b95e209bc57a83cf096e002c2cd840b08121a4a00bcaf10b5e0e4c1378af5079e002c2cd807b0816102425b8693002d018e64d814b0a8a05ca013caf5004e2bc432d839d04de002c1e7840b01f212dc0318aed063a047405a80af03720ee40c881cd0f2620c4301817c804f058c1c5859b1d56021c1798e430066359c68881b503660fc4149806909262bb40af8d29062609bc00583cf0816032c06c84ed0116321c01383a9054608bc2b28c9b02ca0e1425780f11d9a3a64076402782c62bb4137800b079e102c06580d909da166c0458c871a22057c69483130066359c0da81b3052601a4766838b010e3a6472181ed079e2bb4137800b0816032c06c84ed0066058c2cd808b190e359c68881b503660fc4721829300d2124c0af8d2906263b341c58565010e0bcc7558e9902fa326c1d482a3045e1d0401389171cae1a740b285451e42170a013c16315da09bc00583cf0816032c06c84ed0b36022c01980a105ee294446d817d0cfa062c4f180f51c86359c68881b503660fc414980690926057c6948313190e0ea4151822f063a01942848ecd0b62021c74c8409097e24043ae82c102363c847878a17141e055423f841b1e62154c0c4814b04a6050c01385dd019907b63c98d671a2206d40d983f1092634a42b282f31d56326c1d4816505460e1411784af01d905966888164811729441e786f913c21a14045861f050617340be418b8b9a23fa076c0ed1e42062c2e184e509d1057e137800b079e102c079815f0f25069e2b081a70776059a0b1caed15ea1624137800b079e102c0b180f10322136c025817482c709bc00583cf15ea102c0438589094e00cc05081e908120bdc26d81ed15ea16341e7831d04de002c20580d9019613b42d881e9068a1d7405384e3016223940f7810f037a0b3c068873102c507be2c6831d09b60bdc2c484a7014203d40f585cb03460194284804b02e907b63a381ed0a4601fa0f6c0d100cd07a62538409016e1e2a0f1c6c502b5077e02f864283ab1bdc57b41d184ba2bda0e5c1d115ed071e5de8af68383178c22482c113c606b20adc22d02b506ee1de865e82e7359c15281730dbd04be37d84cb0eea04ba0a8cd670a1a054423c8d8f1b221e3c29b8726836f1f440da8d108353349c688825b03d20b7a0d2c69d1ace06a42138560833b0bbc0b3c4750cda059c09741998a3e2bc203ecd670a1a1dc403e41478066359c0a341979ace148410685450f2a038a054c0a9017209c2016c02d15d906166bd8d2715de19843e286ed066505ce371836282d707ac342868a82d317b410c4165802607a20b0c0a1094e04020aecaf10aae186c1dd41439d561c042b082f10285056e74c82f30431051e6888aed05260c4c0a34053863a014a0acc70d07b5055620485c482a30d7400984c2809f013c30a827e8297326c2b281e88287189c2638142828f14343b841438ed204ba0a0c67908f5010617b8040825f04bc17f4089821a022209fcaf304c62bda09ec77d0501029e00580a715ed044e0898af28237102409e403180622bc2047c23f011d028e051811a81c7038c08d413d858225fc22641398066359c0cf81b2826f01a409684a0826b01943488754805b3444016412f85b604e2093c0330f3904860198d6706c101260248af6807300e457b402980522bda03dc07b15ed01de03b8af681b7036c57b400b80162bda08fc71915ed04661828af6822f134c57b410f85322bda085c6b915ed040e3e38af681fb09dc57b40f989362bda079c0f315ed03de3248af681e3174457b40ed86022bda072c27d15ed00260048af681c30a7c57b40d992f22bda069ca0715ed032e4bd8af68187203457b40bb901e2bda05bc96315ed02c65048af6813b2b1457b409395822bda00bc325002e006c1a1408d846e23f2028caef0ebe0142045caed10f210ba041c0dd0e0e04ac07e408195da344464d802c80fb1514061407595e216bc2a0407380fa01d4101406b8142129c1a884db0a45016e64d848680a703442cc404981a200e606c8af3177a00e453e8a6d00d606f412180de807300e411e8456807316dc0de8af515e625ec5de80330142) (ReplayFast.packedGroup 6 0x1c1c0798aee80a72bd4029831d15de0bdc25380a101a204040838109021a04ac3f2806701ea0124579802900aa015c000839706ca0bd457680f30e0d015e57984a701420bdc07a80d10fca019c024810100a60434083805500ae18d400b85230081015e57989e101ca08e202ac35715e6005c068802905ee002c0d8804b0206148c2df8041015a191c2e381d501a60382029c4a705ee028406887e500ce0124579801705ce148c23f876280932bcc00b84a70142034417b81c5091a00fc080810915ea00ee01482f705d60b3431a809a807303443188321059900de12180ac805b005c6d28d7b028d00a60198d6706c22bcc00b8da50052199c01b806880532bb40688af3016e00ec0168561002e36940198d67082e073c1798e991d5600e40148aef15e60364065850f15ea03cc3c9805b0486063401d8409009217ec57884b70726012c2c486410d2604942df817b068101266888af3002e02dc17b802900663c3c0f484a70aca3b3401d802d0ac2116c6d28d671a4e105c0e780a105e63a6475580131af6321c29e81fb028e053c64d839508c607943a080a304220eec0b340399c8608bc3a08ecd08b608c40198af3002e36940148aef15ea326c2b28409007603640e380b70196143c0798a510f260cac01c8c87041a3c3c7218d271d323b3413a82a50776059a01cc18d00961c1c2fd89e10b5611dc37380650d26020a016c0291a4e2bbc57980b71d32005c6d280331ace2bd42b28aed01e61e4c64d802d05be05c472c83890bf601da01bc029193611ca014caf3016e3a6400b8da5007600cc6b38d7b037a01547218c9b01a2037c3fe81b300522bcc0de801701be090c57a8aed038e032c06c850f01e6018c3c940298a6a198428686670052158437885ed00721a1c12a8d8e80533c3c7668af300763aac05b8e9905e6005c6d280551c8635ec64d87fd03ce082c11787410c4e116c0de80df0066359c29a850d0052096439b8af3016e06f400b80df00aa3c3c74c803b1d9a0984024808502cd00a657980b700aa2bb457a8a51037a00cc050840905ee00dc5798409016e034401481bd002e0c743cf842905ee14b4317863100a600cc050847d04a608540bf861500c2176c15681a0806f07043c980570b6205fc01b85da80af2bcc02980b704a606f400b80df047a090c0688029063a1e7c0258aed15ea015452880a1038e032c204800b01d601b428384290bce178c46d876700ad01860de85b10a21015e2d881bd0142005c17b80d1063a14b412086310c5e00f407f805703d61de42f1405595e600a40de80170b12148c06f402995e6005c01481bd01bd00a657a8aed15e606343c980f3024e0484694800b038e032c05b803301b203840368f0f00760bcc74c8eab002e369476684091ace004c6bd806b1c862944105802904aa363c3e28667045e1d0431380550de2067c2b0833308b6143434381db0776059a014caf3002e369457a8aed031a1e4c07981271c86082c0908d29016e00cc01d82f31d323aac7668d67002635ec02480291cae0e2c0cf849f06661d04330850d0cce1a747908061126e24f42fa86870a8a170a030cf0f1d9a2bcc05b803b1d32012400b8da515ea2bb40c6879301e604840098d290052067c19986610cce1bc42b0845b1e421aa475582f3024e390c105838b1cae127c3a086271af600cc6b3850d11b6294400581c701960364070806d014e0354050840905ee136425f88bb14361a0c79885f5011608ca02ac06b01aa004400781bd014216dc1cf806100aa0514039817703d6094c0bc85e70bc608ac16081e1052e06aa045c6870a7602160ed83ba80f7189c0664077990e09d2036c75d0ed62bd2031c00b00b6102c57a405b95ea02dc00b806315e200cc0508409031a0bdc068808f00b6129c2c483930b7e148c020879f00da18c4317831107ce066202dc06315e202840c684b70812023c068807b01d203ac721832b00b6321c33d84f113c201942da87150105016e00b80331ace326c3fe81b31e1e159405b803b15e23b3472c82f31d323aac6bd80131b4a016c03b80690a1a04dc24481a5032e1d0422d82110776059a041caf1096e19042d7837703a60f5c1ec83b90b7e148c0bd808480f702dc00b803b00c63b3472c803305e63a6475580ef01d635ec6b380131b4a1c1c64d8c870ffa016c78781b300d204dc33387410c4e01dc23c82df0ac2116c03d83bb02cd01ee07780eb0e0e321c02d80171b4a004c0198d6708f2130c2b28c9b016e3a640cb80e31c86118c25381e90106053a03bc6a31a21018e00b8033016e028401d82f31d323aac204818d01de03ac6bd8d671b4a23943488077002e063403181bd00f6162429180de80f702dc01d80631d9a04ec348801700660bcc74c8eab1af6359c6d28e430e76067c33e8455190e06cc0f38d130526082c78780690cce08bc3a0807b00a61b5a03dc07b08b615840ee85ec80f7189c79082fa80ef068c64d80dd0e0e26dc4de8565011e1ff47668c87090e06cc034812d0cce022c6d280331ace326c3fe81b3090e01a4333812d1af6143476682f31d323aac20482f7037a0c74133879f047a1624721822f0e8201dc3e587b900a606f40508409011e3c842d8864100f601241dc80a50e96106a03dc38b1b4a395c03d844080ef3a6475582f31b4a00cc6b38c9b0ffa)))) (q (q (ReplayFast.packedGroup 6 0x4e41f8820b045e0084011847315de0bcc74c80130016157457a8a511a261c44261815102d2009457881d3062a01641b382b307f60662012cecd01ca3c840434023865616d457a402183d61c2c267401f802a18d4014800b08162bd200ac0d115e6005c6d282f70066028400d824100960bcc0228e431d32359c6bd855f002a349c20b820b003e100c32185bf00720b34188802107720094011802b0202067c25480710cce1bc41a380530ac2117423381228043034457980170096007c20185bf0082090c2af8aef05ee1eac00a86430142006c120803d008a002c01a818303261d0c04b834107d2236c124855d11fe05ac576401f81a2012c00a8ecd15e6005c6d280450066359c2af8d2705ee028400d8241007a0bcc74c8d7b003e0ce41dc8af10716067c0388667005e03947558042803f0344025801515e6005c2af8aef05ee028400d8241007a0114005801f096e2bc446d8021096e2bc40688af311b60bdc050803d15da137457a82c114a2140c30b88fc804316fc38b80410f5600d4121818303261d0c576809704b21dbc023401f80923c3c000802d0952012c00a8af3002e369402280331ace157c6938aef0036090474c8d7b15ea2bb468880f3036a01c4333804d0e0e007c010805511c204d42fc405595e20dc4576868501e6294400082f70142006c12080d115e600f40228029001603840c081190da6183c0ac828b029a029426e8af105ee00cc160843311f60f9419d86f2809b03445798af515da294400882f7014200f407f81eb09ba137c16088fb052e2bc403a81990b5e013430885810b42167a024c02d0952128c068804b002a2bcc00b855f15de0bdc00d8045001616fc38b8041059a1eac01a82430622060c12981930e860acc04b82590bc60b041a087cd11b6092435084d88087005c6d28e430066359c2af841704160204024402f9d32034457980171b4a00cc2af8d271ace35ec0cf80710cce1bc417b80a1007a00bc021831703b6051a017c0d115e63a6417b80a1007a0bcc267802e80872bcc04e809315e20e2c00b8da51c8600cc6b3855f1a4e105c1058e57093e0bcc74c8d7b033e01c433386f10432004c199850d1d9a116c1188af503d62bc41c58e571c8600cc6b38d7b073624f449d831f0d0e076c790812f05de15ec31f402f95e20e2c00b8da51c8600cc6b3855f1a4e105c1058d7b033e01c43338013066614347668aef1e422bd402a8eab005e010c28181511a260c4a02ac05515d9014e7908af10716395c24f86f104323b3422d823105f63c3a017caf107163c8457a80431176031a016c01b005a3c3c00080d115e6005c6d280450066359c2af8d271af6006c17b82410142040468881b500e2199c576853115de3a6457a80f30e0e007c578801100ea066426f85af030601342c0876d0b420314300859e805b00540688af3002e012c2df8717008200d40c1874304b21db2010c69309be02ba00fcaed14a2005c6d28e430066359c6938417041608bc6888ecd05e600a417a87c900ba014c2b083bb043201ea00dcaed1d9a00b431a8015003e006c57a80bd15e6005c6d280451c8600cc6b380ab082e082c577802101423a646bd8f0f00c2199c017822f033e236c02d87d10a1a1a1c1c280650b5e0dac25b80d115e6236c31a804b00520bdc00583b900be07142df8643069a137202fc0ad048601bc088805f09c60f8c24c80cf081e0fcc0f5810b13c616d2032ce570a8a3c840a0402f80962bc401781c5038616fc32183b9069a1372017c0d115e6005c0168af106d612dc57a847f00960bdc0568039007608f418883b9005e01942b485fd00ce02e42f184030681019e57883b90331019657884b708fe0284032860107de1e0a032caf1096e11fc221844903be02a2031ce431cae15147908140802b2bcc00b8015047a0102017caf10b4a00ba030c0331ace0d8431e8068805b2bd40688af3002e369401080050036011472180331d3200a46b382f701360b9c09c831d1d9a018422d802d063a349c57780290016102c06180bb0656005c09c8da51c8600cc0508d67002635ec0cf81850666199c286806500b62bb2016ce59005a19e434e866700d2326c239402d9cb20344579801705ee00a404d82e7063a349c18b86df0a8a00b2030c0d115e6005c014809b02720bdc173831d0016102c06180bb0656018c76684c100c1019618e80171b4a00cc6b38d7b0d0e17b418b82a508c61e42031caf3002e36940228e430066359c1f8820b1a4e2bbc1798021000a007c00d80a11d32004c6bd8063033e061419986670a1a08bc0b481510d0e0c4c02d8d1280c700cc6b383f1041639642d382190cf218f412640619e1e007c00d80bd1e420bea02ecd7b0066359c5768d11036a1f4428686871c860a941d0846280b7034417b81330a4e1adc05982490d0604c401e85b480a735ec0198d67002606d4199850d15e6005c6d285ed06261dc2024cf2100850116579804900a60ed41e483c515ea011400b84a70142034401482f700961e2c3f8847f0206100c30085fd0a4616fc1738039015a0c442e3805d09c6030202bc523008101160228053076a0efc0cc404581a2028417b8241035e129c0338af500a60f140228af30052236c02582530e86040c221835b04b216fc05681d501fa029a02acaf30052047c17a81170156) (ReplayFast.packedGroup 6 0x542c48174803f026c050807e8037275c45f88db014201fc121809b013a024c57680c90f66146c00d816d0d9e183a002caf50002002400680d1003e138c0028640803f2bc42d780a1003d00160e28004803f0bdc019804e801300cc17b823f0011003600b8da5006600043268d7b1ace2bd40018d2706c21f14333838d044e004c17b80a11a2206d4199850d0d0e0e5478786151e5e3a6400f800105ee00cc050807f001a06fc253852308060d4200fce43070a3b341d084631e4202fa006c00d000200cc17b80a1002e2bd403f8029013618d4068801f094e008400082f70066028403f823f003e16242df4021859a16242218523078612340848160803f005c6d28033000219346bd8d6715ea000c1b087c50cce0e3411384811d32395c721869d15e20e2c17b80a11e1e18547978ecd0c7a14343438062801b000401982f70142005c57a80031b4a3c3c30a8f2f1d32007c006800105ee00cc050807f047a08fc57a8029013618d412283e90b1216fa00fc00105ee00cc050807f047a08fc57a802901360ee4007c5af0396137c2c0400d806600043268d7b1ace349c1b087c50cce004c68881b5066614343438e43070a3b341c68227072a2bc472b838b0a8a3c840a04009812a01fa002c63b00520bdc005840f006e087a001c0d1037a0c7401d4001800200140018009001a008447488f911ee24f449b8aed15ea18ec579801715de034400785fb003e18d400a80230ed6063c36d4023802e00a4005840f04860042007cd7b0066359c0098d27033e0ccc2868361030a17d43948af315ea0284787801701a20bdc39e8677042604ac36b800f043e18d40258015004d008657883ed07260662008c5890081003e57980171b4a00cc6b38d2706c2004c0cf8333025a35ec2868687072a0e2c76684e30b023c842d78e570f220ec423186e1063603942c4863500ad0036579800d11b6000c4eb800101a20bdc57a88bf01422bb45288907094e08da006caf3001e00340008af10726000c068808915ea030c05d832b05ee02840d7871f15d9003e006800115e20e4c00180d100520bdc0058af50c760284323840f03ae02241e383c9020100360008af3002e001400180d105ee0b9c1218523001a2d1c57a8af1072600a4005863b081e075c2d7837303750036579801701a200ec57a400981a206f418e8af3002e00ec57a400195ea000c45f80d115e6005c0068635002a275c64d8009026616742938aed14a203240d6800f048603840008040801f000c31d80290016103c00d84e3031e02ba004caf3002e002400188bf0c7603440068635002a2bbc4eb80050052003c00884b715da03cc23580f70d7e0744352864303e50046578868115d9003e7878af3002e36940198d670012349c1b084730cc2199c7218d7b0a1a1a1c1c28417041608bc0508003001a3b342b28013190e1e4423183870826056c313800f062e116c0b3801101a2005c31a8015000a000c17b804b0c8619041dc8175052a0da421a401195e2395c0ae838b074a17241bd8d10801f390c1c380171b4a15940198d67002635ec353820f1a210036579800313ae2bd400f88e10f662bb2004caf3002e03440de831d00762bd2002c0d1038a001418e8af3002e00ec57a40058022003c0068341004207140688af3002e0014084803b15e900160c68003000a18d400f8af4800b2bcc010824100460014001802d000600845798023002e071406882f705c6090c57787ab031a009457788db13ae2bb4004851b117e2bd2016c017038a0bdc06882e304862bbc3d588db13ae06340168aef0052002c49e802f15de00a4005875f00a220e452e891102da024c089402f830e00bc014800b013a024c57a816d0036183c0a482d0805f102c57a402d95da146c45f8af480132e44014800b1226044c004862d012605b43078af50292006a012caf300420714011800311b6275c0678aed03d610ac57a4023838a12340848023002e2bca011c0d100762bd2010c00315ea2bcc008800f001a034417b83410042034417b803f02c1008646d80a115da1a045288676803f18ec0148485020a036a00dc029001618ec04880b1081d005617b823d03860b8a001c045006600a46bd8af3002e369400a8635168e007c12180c30176037c1958aef1a4e326c2398af5000600b40a84003808a0344579801f018602ec19582f70066028400d8241007a005431a8029086e008474c82f30486005c5a380df1b4a349c6b38d7b19361ff403886671c8604e41f8820b045e008c57a819b02d23c3c76686270b6a349c0198d671af6326c3fe80710cce11cc7218aed1a2205bc5288711004a055c5788e59000601f41e68463062e39b431f8030805b1c443bb8d1306aa04fa011caf501a22bcc00b8da5008a390c0198d67003e090c09c83f1041600545a380df1a4e35ec00d82f70142090401e80290c6a030c05d832b19361ff40388667045e3a6417984730a1a10dc010802d02ae000c34381690f2200940688af3002e005400f824300360bdc0508241007a00a431a80c301760cac0228437004218c431782e70622008c57881d300b204540c18199013e0fea016c04501a22bcc17b80330142006c120803d002a18c45a3862f003e090c06180bb002e037c1738311005218d419584371b4a349c6b38d7b19361ff403886671c86)) (q (ReplayFast.packedGroup 4 0x141a2824307be02ac1b087c50cce103c2718647047e08f40018e4307722bb468881b50fa214343438385001e044416285bf002217b47668009000a3c3c01483450016103c271801100020dcc2b680d701ce3c840018e431af600cc6b3864d071a005c6d2820b07be02ac1b087c50cce08bc5778093013a007400c815b096e0ca405e828508b60c5c2b086df0476001c368864e80233a6421e841d052900266bd80331ace2bb468881b50fa214343438009070d003622d80bd0509000e00286010bfa005c0018af10726034417b800d00062bc40df85890a450036173831106420f9c0cc40098742118a001c005068a005c068802905ee002c05085fd0c022bd4004803b0622000c07481050176036c323840f015a138c0e487cd005600fc2c485228007001401986010bfa005c004803901a22bd40008aed00062bbc25380a1068a00a417b800d048602b403c80a70b8e17ec27180fb055e1d6413f400d80122bb400b800515ea000c57786010bfa129c050834501a200a417b800b0c8e103c271876b039217ec0a94009838a00242c485228013005c5a38010800b0014006801700020654014803305ee002c57a800315de006c019800115ea00a417b801f15ea18d4004801701a20bdc0e2803f091a00ec08481608013005c000800901a2) (q (ReplayFast.packedGroup 3 0x3657a80a105ee275c21c8aed046e10aa005c00100320074002803315ea02f42fe801701a20bdc00382e706220c8430083f71e1e02840018e431af6359c326838d1b4a082c09c87c50cce08bc18e83450052002c1ef8647015a00540e28aed00123c8452881b70a1a1a1c1c281410082190c74c843d09ba275c21c88bf06720232003cd7b0066359c000864d071a005c6d280031c86082c0028345003a006401480130016090c1ef80ab1a4e0d843e28667045e001c5788e5707161a74766819f06661434343854503c61b14787800d062e11a42bd8556801b3c840064007802e369401980010c9a35ec6b3800b0052) (ReplayFast.packedGroup 2 0x2bcc00080170f3500065798ecd002e034417b800705ce0c746d28033000219346b38d7b00061a1c31e850c800703440008005000600cc00382f70016030c05d832b001a3a6400c801d017a17f400b82e706220c8430083f71e1e390c6bd8d670c9a0e346d2820b02721f14333822f063a0e140048f210281))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000200000800000400000000004089004a0000008201000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000200000800000400000000004089004a0000008201000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000200000800000400000000004089004a0000008201000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 59, 85, 87, 90, 100, 103, 107, 114, 158, 183, 205, 230, 234] 0x4400000200000800000400000000004089004a0000008201000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
