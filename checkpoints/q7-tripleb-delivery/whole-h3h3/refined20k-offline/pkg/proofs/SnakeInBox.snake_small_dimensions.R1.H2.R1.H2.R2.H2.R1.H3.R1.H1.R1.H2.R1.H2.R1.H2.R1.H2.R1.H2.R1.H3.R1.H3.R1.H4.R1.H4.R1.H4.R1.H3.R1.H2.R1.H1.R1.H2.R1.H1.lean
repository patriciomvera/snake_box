import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1b432863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b435865) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1622bc5588f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x19623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639471863)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba36c668cb)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746689d)) (.fork (leaf 0x16224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0x17a2844e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbd5732e4)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda1ac32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635c698c3)) (.fork (leaf 0x105177) (leaf 0x12b826))) (.fork (.fork (leaf 0x109145) (leaf 0x6604c)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0xde1b43584b) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722d452835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2b45288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be35c4f897)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x2022043f87d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15222414809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459833) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2cc53837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635469893)) (.fork (leaf 0xee19c2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7)) (.fork (leaf 0x1622bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10613f) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45582d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644a889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5788f)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11e23445883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b839) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d895) (leaf 0x125643484))) (.fork (.fork (leaf 0xce19431843) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2f45682d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xb255d2b8)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1be36c4f89b)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3646b857)) (.fork (leaf 0x2022043e841) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c457831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc357f23c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10e1c5)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc53897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d81b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11d80a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x120890))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c69893)) (.fork (leaf 0x10a177) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7506a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb956b236)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d44a835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15a2944682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb155b2b4)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c428831) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14227c4e89b)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x2022043f861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11e88c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1b23542c855)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4e01c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11b806)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2e45a835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12e25449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3544e895)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc05792f0)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da394568a5)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0x20220438841) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc3d802fe)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x20238460881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0x121892))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4e899) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23544c859)) (.fork (leaf 0x15626c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1cc32835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca29451825) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235469855)) (.fork (leaf 0x1021f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x120810))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x15226444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc5d8b3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x6704e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c698cb)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2b45282d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6789f)) (.fork (leaf 0x16626c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ee35c5b897)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1822c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e80c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x10f1cb)) (.fork (leaf 0xe21bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc59897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b635469853)) (.fork (leaf 0x1ee1dc33857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x87)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2c45682d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc6d8d3)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d44e895)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea35469855)) (.fork (leaf 0x1021fc3783f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b817) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e434859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbbd702de)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c6589b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x1da2b44682d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10915d) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f636c5d89b)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043c861) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10a163) (leaf 0xc357f2fc)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622bc568ab)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc59837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x85)) (.fork (leaf 0x17e2c45782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39471865)) (.fork (leaf 0x1722644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be33c4f88f)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11d88a)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1922a444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b44682d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ba36c4e89b)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc2d7e23c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda19422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635469893)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d232462889)) (.fork (leaf 0xde1b435863) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c45682d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108a0f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc4f897)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc0d7a2f2)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235464859)) (.fork (leaf 0x15623c45883) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1a233c668cb)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbcd722e2)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc558a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11a804)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xc4581300)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfdc6e7449b87ee373224cc3f71b95125e1fb8dc887770eec6754495877633a2249c3bb19cd12461dd8ce4891f0eec67143c187823372246c3c119b5122e1e08cd889130f0466b4487878233521e7c3cf197d12161e78cbc89070f3c65d4481879e32e223fc3cf196d11f60058cae88f70fc462c447987e2315a23bc3f118a911d61f88c5288e70f4461b43e587ca309a238c3e518490f9e1f38c1887e70f9c60b43cd98120fcc1e68bfa88cf0fcc5fb409595920252231ca8110322792228c8d312ea24fa210cacf0dbe2da436e44198b9e2a943cd440f95a61154171831e880718cc31a8ae288031fec4fb89c287f71fec4fb883687f337846f182e590360b9456943f79b8600046e243e9916a22e457143dd83562b3a150c29b05422b3c33f875287af0df4470807700d9020e617808318610f3e659838119690f06668868119a50efe6608b1f19850eee66f838519c10ee664f8c9d162e31d207bc0f71911002e0058c9919120eec00583ef07e232641dc8c4918b231ac00583f107a232641dc8c9b1902320c63a8c6718ae0fdc62343bb98ba2c5462f43b9991230fc5848c4080170fe41df83f118b60fbc62683e9187a0f9461683dd07760f041e783d70772002c7b18f611779002e0058bca87730ee45ec43d787ae2f8a1e7c3cf17e10f061e08c0087770eec60843dd87ba307a1dfc3f107de0f441f283e718de31c462f8c591892312c6208c39184e30641fd83cd077e2fe45fd8bf517d208645f343fb9812181c60243f987e20fbc1e88c85190e31d41fa8c6b18b2312c1fbcc37185e2c0c61843f598ea31745888c5e87e70fcc5f2837b17cd0fce1df8be887e3313c1c18c5087df0f441f48c3a87a30fbc1f883d1079a0efc6058c0d180a2fe45fd8bf517d208245f343f187ce306a1f7c3e518510fa61f483e707ba30721f4c3e518550f9e609800318290f96610837d18450f761dd83d1181d0eee1e083bb17fd0f061e783c117dd0f3e1eb83cf17c10f5e1eb83dd1ec23d7c5dd43dd80162f221ebc3b917ad0f461dd83cd17f90eee1e083bb17d90f061e783c117bd0f3e1e783d11ebe3d745dc43d180162f1a1e7c3b917a90f361dd83bf17d50eee1e083bb17b90f061e083cd1eba3d6c5db43cd80162f121e0c3b917a50efe1dd8bdb077e0f047ac8f5717650f060058bc0877f0ee45e743bb87760efc7ad8f5917690efe0058bc287772f441dccac91799002e5628bbe801300245ae800a874f00245ad800a874300245ac800a873f00245ab800a870f00245a7800a800f002459c800a800b00145798006870b0014578800687070014577800680070014576800680030004575800287030004574800286fb0004573800286f70004572800286f32b2c5638ade86e72b245628adc86c32b1c5658ada86bb2b145648ad886b3002c55f800886a3002c55e8008869b2ac4005434b952a002a1a4c98700150d1e41a8006868b20cc003433f905e001a18cc82b000d0c5e41480068627209c003430b904a001a184c823000d0c163f0800286071f5c00543018faa002a17bc695000d0bd6349800685e71a3c00342f18d1a001a177c68b000d0bb6344800685d71a1c00342e98d0a001a173c683000d0b463298002859f194400142c58c9a000a161c5af000d0b062d68006857f16ac00342bd8b4e001a15dc5a5000d0ae62d18006856f168400342b38b3e001a158c59d000d0abe2b98002855b15c400142ab8ad2001a151c567000d0a362b280068517158c00342858ac2001a13ac55f000d09562ae8006845b156c00342238ab2001a110c5230005087628f80028437147400142198a36000a104c5190005081e00385170009080e0038515000907fe0038513000907e60038511000907de003850f000907d6003850d000907be001850b000107ae00185090001079e00185070001078600185050001072600185030001069600185010001068e00484ff0015068600484fd0015067600484fb0015066600484f70015065600484f50015064e276800882fb13ac004417189d200220b7c4e7001105b6270800882d71374004416989b600220b3c4d90011059626b800882c711d4004416188e200220afc3d1001105761e7800882b70f34004414b85ee001209ec2f3000904e6178800482630bbc002412f85da0012096c2eb000904ae173800482530b14000411785860002083c2c10001041615f800082070af400041018576000207fc2b9000103f615b800081c30acc00440db85560022062c1710009030e0b78004816305b400240ad82d60012055c169000902a60b38004814f059400240a582c60012051c161000902860988000813f04bc000409d8256000204dc1290001025e0568004810b02ac002407381520012038c0a7000901ae052800480d3028c0024067813e0012032c09d0009018e04d800480bf01a4000405d80ce000202dc0650001016602f800480af0174002405580b60012029c0590009014602b8004809f0154002404d80a60012016c051000900ae0278004805301340024027805a0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2dc6538ca9193e32741dc81151912323463c83e708ef31742e98c5e816f11dc64486db0d7e02dc1f38c7b18c211d4325808308e20fcc344846717e62bdc5fa46db88ee322435f8c7518f20f9c05bcc5d016e317a36cc1db052e09ba2d0ce790b4239ea36bc2fb05fa0d7236acacf02aa0f72366c93f17422512364cd1f0dd23482363c3e106b91b1600484ee8a4f0dec41e854f0a4d1a263448c0688ef11dc648465d8cba3ca2360c65d1e4d1afe23b8c928107020c619464b8c96310a35ec6d7159d1aee4348ad08d73084459082148d6f35b43b38d6e8d6739e44848e7a8d5f35b43b68d6e8d5b256c2d2894110820d82355c86d006d1aa617f89408d4f1bdc0e98379000a0dca34bcda90f9e369a34acd7b1ada2cd46b746939c6e22a471c46918b3602443a8468f81d62c34074468d80020cf4314446188c2287c56941b183622b3a345c27704d511f62cc84e688f314c4433447384f609921fac5990c290fc6567867f0b710fbe0a48283030d0c961928ad287a30dec29343cf8142045c1ae43c1919223141b043bf87320e5457043bb9c6e0cec71c40f792862e9449f400b877e1a2c1dd83c107ca333c1e7847908e6002c1e883ef07e232bc64e8cb118ba0fd407b8c5d193a30bc06340f7986e312c07b8c5f193e17f462040f798b2311c62b8c6d190203dc64a447388e6319c23e83b918f911e623e83b908f2320464b800b19611a2e6768cf6877f3424683868b077e33e2345c3e51996123424a848599da33d21f2c4850d1611dc64b83e508f2320a345ccad08ee32446448cab193e2c6464e447787ca31fc63e83f507cf0f3463143e5879a11cc63443cd88ee1a2c34683e507ce1a241e6468d810630d2345c64b18891a263448c030aaa3012344cad30d1230142a98c028d132b3c602804b18051a1e6da80071b6d1a166f780051be11a0e6fe82ff1bfd199675183c71d49198e5688efb141a3be232ecf250bfe3c8a32ccf45074e3d1a23dcf4d00123d3a23cc47318da11ec32583ef189111ce23c8659010611ca32cc64b188d195e2768361108624fa329c67f0f861d62328c151036e06c2327cd6d049e35ba326cad709fe13b4525464b987e166c62046499c62390c7228e371c7238ac5a28e208c8f21f443b89ee8c8b19fc3e184f08c8701e4036464195a221044ad852f10cd06b656b8a5314aa237427f41ab959e06ac05281ac8c7f2b4429c895b0a2118f61ef82cb082d18d6568895b15a214e441f88668c672b5c531870714a518a616e82fb058d189e56b88c70bed185e4548ad08c1b163430b82bf0ead0ba656786d905d20aae155837885d32b3c2dc82e90db1182656787cd0cf216e2303c08d06e5181656b8a4b174e294a301c5cf0f921852300c045063d17fe5328ad68bf718642f185f98c4a0de20efc1dd03be0d722fbca61132a29522facb05042517ce0a081b7031917c611c8141042910b6255823d042110ae215842d06e517be05c80bb06b917b6221844915c117a656983c70651179e45988bd06f10bfe56a884705fe2b4a2f1c619056618522f0c23b06e5177604080ea8bb33b844fd8ee28bab247c49183788b77251c5bd89488b731b5456745b395aa10fc5a184388b6325b44bd8ae28b5f0dac5328a528b5b2a9446f85d5127d16ae4d085728b5302941b944ed91be13b22d3c83f06c1155e2ab89ee8b4b237441f89408b471dbc3b48ae28b43245c48883788b3f2c8c0d7459d8ee62b8a191c32315a515664bf85588b2b349469d458b9ada08fc6b745898d3213722bdc67d0af5161e5b3861e8b0711542b9458188ae15ca2bfc7cd0b261c7c280456192b615822becacf03662c94261457b950612d42bcc9e9173627b22bbc69f0aeb197c32a45598fa2156221bcad5086e2d4421d452b95aa11542954573886e2b521cfcf0d073e3c3a2b1c95b0ac515c659882648adf20ec4a3456d9cf20e7473d45699dc23b8c5008a0306f1159e72a8e648acb3abc1c38eb08abb3cbc2ae45638b6e20ec4a384fb975613ea2b0c5c30abf2a9441d89428a1b143479c455d8a1a3cda2adc9f513e62b8a1e3c985078e2b4a2acca9f1571155e53e8a7515c514b6296861a8a832b4419f834510c914ee1338b2d04c514b65b2861c8a570f5421b4525954229f43e58ab88a47279c5d889ea8a4316c42ba451f8e16195228ec51715a9146e1b58b3b06d9146637286dc8a2f2b3c22f84c28a2b289421b4513913a2da444d451195a2219c5cf88648a1f244c571450d9e660e8479a450b8cfe2792284c7cd0a01141e4ad84fa8a0b1c8c39083608a0712d45254501950619fc3a844ff8e3e1c741b041b383662b3a27ec75b17221d4a27dc5b709f325f44a144f78daa2e1c36b44f59146229457144f395a622545cf889289e31c64541875089db23741b04327864e2b4a275c71915ad137e1d084de89d30a6c13643e387c6118c56b445988ae116436a44e7950a1d42271ca671499138633e836089bb2b3c33d86d489b7076c13644d987360e5c1b944d78d32128a261c1ad159d13060048a9f143229f455c44bf95ae296c53a84ba897b225c5cd889a89772b5c5298bab149d12de040827901dd12d64d189a506c112ce45388a106f1129e5688537114e21aa252c96b12ee2b8a251c67b134a1952250c10d021e0dca24fc89915a512767aa8f6487ef) (ReplayFast.packedGroup 6 0x217e22f857290af19fc2cc8a8b0ea120d63d488348cd31fb4334485590b621644e348538f46207c3cd485188c2117c272484f86c2209c1e8484d8eb21d5c339858d0965212e26586da909319dc3ac48478b36023c30a48378f4620d634d879a9067062458e818e90630b341cb836e81f3166c07c86148edf118422a84e48ed312cc3b78768905f049c0928ae0905b1634311862090572b3c50e83f0905314bc1e848278d4a1a8c1b048258b36024c30a48078fde201c39548238bc6186415187ec90430a5413742e989ca1c2418582e8903f1a8434f8360903b16343b5875287b714c41e843d987b60f641ae481b80661772409c13b100b055c38248038d3e15d23fec3790966203c3894669938e27143fd866906f10cfe4e2833f137d1fe64cb899906c11fde3f9872a8eb71d6c5c287568fd7265c3f544cd899a1b6a0efc1c1038a1362099c35d03be04ca3f6c9f713f20de22cfcacf0b3e130a3f5c7f50e7d1b1e1ef86c68bbb0a0c2ee47e985c20b1a3f3c14303191f9628d87e103191f8e16582c68fc306dc0dd84d88fbf06dc0dd83728fbb02041b347db850604ec0c347d996c200dc3e8808101d51f5e4ce899f06c11da627a876909651f564ce88130e5507b60f687d3827608323e8c95d15a11ef6126820a81e722cc56840ed81e62c0407644939d7e3a6c24947b79cfa3a2a3dace5b1cdd1ece72d8e6a8d4f38ec72746899c22389a244ce111c5911c623884888d0f35cc6c346859ae6363228fc51f1ab91a0e6a48d5c8cc735246b1448f891e34ea1bec37d1a2d197667e8d168cb30df4688464b99fa34422bdc5770d1235d22bbc51f0d0e357a28fc51f0d0a352a28fc48f0d0634f2247c47f0cc6349a23fc37d091e344a1bec48708fe33fa036c37d017201dc0f9806c89a71bbc0e586a689a31a8c4cc83810cf6198428f446f83ce07242bd43cb8702267c390857681330f2c04c41d988de076224ac4d309a10f361e6849487e70f3464683f30cb23292243c3cd090e192c647439f873e197234bc6970cb91ec676e8eea8f5f3b7c77447ad9dba3ba23d5cec51da51e9e7628ed08f433a4c24c479f9cee3a1a3c7ce751d0d1e2e73b8e848f1339d474247879caa399a3c1ce331c8d1dfe71a8e468efb38cc724477b9c6a39223bcc3f91c390fde6c983f68edb36541fb47679ad635fa3b2cd691afd1d8e6b58d808ec3350c6aa400b801634ca3afc00b1a6112566468486879b12541e68c64892b318463d447b9e7a11ea246cf3b08f5121679d8f40816f02dc68d4467816e3462005c0b7001634721f2c4671a0102de3af8485092a123405b83e519991d7e2338d048e8b119c681447b9e7e11ea286cf310a19197678f865c8d833c6c360439f9dee0e7a34bcef5073d126e779849a8ccb3bc424d44999d42126224bce9f092d159674e85650cca3aa22b2c5651d690fe66ef83f889233774248448b9bb6122a244cdd709110fde6d283f68903368c24044759b4211d2238cd9d08e11a266ad86879a8e1a1669c86839a46198e687848f88fe33ea243cca307e511fe32c8663091e121c6628ca108fd198e6768cee8cb3322c325cc6118ed020e5fa8082893b2fcc041447b893a11ec32c8f4a88f711ec7a9449d893a192c32c8f488c9711ec7a8439f873e3c2c3318f00873f0e7c78a449b89363c243318efe89370e7c78944998932199475644998aca3ae224bc4970cca3aaa24bc5651d6d124e24986651d4d124e2b28eb287f3124c24b83f91bd9125e3428dfa89271a0c70444918922124c1fc8dea89271a146fc44918d06381a245c48b09220fe46f444918d0a37da245c6831c091226244848b07f2379a245c6851be912263418e0287ef0fdc24486971b6512263438dc08903126c24086971b6112063438dbe88eb126423a86971b5d11d63438dbc88e3125c23886971b5911c63438dba88cf119c24980b71992122a233cced19e50fce1f984910912120466343f399da33c2041c4750c96020c23883f308ce1a22388cf0308c23c120aac99f0cc21c4432a413387020554099473f8002210c40a87e88c530df403a806c8beb000431445f1847205042fa85f08aeb0e042ba45f78bee2b5a39ec37d00ee0d04036473b8702055c0994559801215622c4c589159d14861be852087c70f541f1452580121492150c29705410a9e3e782a68e7309e426d43fb800a0fea251c3810945135e1c084d68e6f1bbc0e58c9f193a18c4353811c8e6b0e3c5a083908c8702fc1be808f06820794321473387262c1c1c6473192822de44a4472f83122c6c0c545138a262b4a057c383015d1b7636e8ace8e5700043f44729800a20da272c89315a50e9e1d384e4898325ec26040958b360252163c001058d15ae001856a8e4f0e1c4c9472590de2b4238dc86d15a112f625e8ad28e272274569470d91362b4a385c89515a51c2644b8ad28e0b0e0409943d3870e0f4a381c37d00d900be1bd802e835f06bc56742f9800a0be20b9c38502e501860018060887f10fc56a443988722b5221ec43d15a910ee21d8ad48cab0e0432a42b5800e0ad2190c32115a51bee4328ad08deb219c56846ed874e2aca375c86b15a10ca61948ad2863f0c7c56946e9949e2b5a372ca5315ad1b7e0048ab88db7292c56b46bf94aa2b5a277ca5115ad120e5268ad687cf002427740b78906))) (q (q (ReplayFast.packedGroup 6 0x1782273c5970e3e139a46ac8d111aa0d8253fcd6d1ade1abc3bb8ae294f7173c53c48f3888a23ca34acd7d0d2a35646b0426384d62c3c1314a7991a625e43664a7583b610b2539cad3064a2cf419147e385ba0cf43f14983918e260a3f4c3eb0fd10fce1f988c306f1149e34e852694e309ec0c44a47948e24fa0e8c05300ae03a20e6c1cd03a22b82537c9df1d9929b622f83dc946316944a088410a0926de5678457146226da535c2cd14c929a63e8895306d526f60a489bc94cf0e3c59e838c900320045684a6586de2c041b44a5f8fa2250252dc2e505c6295e4f78b8313d129564e08b7d138d294e38c8a8314ad29463228ace8127166c04986448c470f143114a4f827e0832311c6230712166c3224a4b902e1caa524c44f077d11462288975148f211432b4281823e0a040744a3b933a28ea521cacf035e2be40d84a4182760a0c1064a3f8b86256c4a04a3b907e1fda51cc33715c1245e1b087d7122d28de3e8895306cd28d63e78758946300b40d84a2f829a1c12515c5d709d91f4e53185ff01021f4a0e9ca830db5072e68f8d210396074c1b94623878a024c1c445f98c4617e2513cacf09b205440d881df03860efa510c1870152062250fcad7150606b250cc61916de1872508c83b12b6250a055c20d0156084241bc5510c310446088811315c104de09b814d0e0915563e488368097012c2aa8ad2941301cc034820a8a072b5c541850294070f342438929191128062e586a1132715341ed46e395a62b3c50e84dd0dc613ca4afc95f06c9258604089930962257e5a38366913325f42e7893e91032b3c0a881b7035d1e861c283788e231c44440474591321e82249c9611132124a2b2c8990ac915ee4af874488e3226c238448b9136122a041c95f010615ec6c64491913612423bcc89b0ef1119e4af846687cb257c1f2437d8106257c1be40b792be02da28fc95f0106147a2bbc95f010615da32cc08312be19624ffc08312be15ec6c3448f92be020c247447f92be020c23f448792be020c24343cd92be020c1e6476180161d8234bc7110d2d0e7e388839e89371c4424d46658e2219923d5c9610f551e9e4b087a6892f226424b449991323a5424c49fd92c23b024efc9611d8505660ac87048e730a5c39c49db8b92237c49f49d9830e01440c649d783f215142fd49cb878e25f44bc8ad305c60e224e4c27b030d26ee50f857281e303c457a80ee8fe320543f848cf919a233c1b049b788ae055c1ee49a9950623e653088f8934f04c41b949a595a6154450e84e4934335b41268d6e93270204258836493232b5c38c8a850db5263e38c884a931b09e4132498b950619fc3ac462b993e18ac64e49898fda26542bc466b829219ac10a4987852a09aa134c297016a09a24c2c43916a610ea4c1c953128125de29f852907a125ce03d823b0429235e25888d692e30a54136496d9c4639144b5ce2b1c16385223dc50d0d82157423d4969907220f41b049678b1a1d524b2c45f15a91d7e09d82148017257c3af800b037e342a005c4670015258675d899b1d79257e660814919851c463888ad49137226c568447b9e8611ea4aec5cd0a960f6a4aac0bb04f600cc07549518d9233e24a6c033088e24ee0a38186807700ec018802e92730ecc1da8ae08fcf06dc3f344e18b1a18343a8854d09c123a63e88730906323a44188372926b166c2cc838c925f0f1c4bc8392925b17342a583d09253327c08a8c9c862f0c5c4f6491d808e25f456949178fe626fa48ac5c90b9a0d82489c045122300cc017490f8fa2251a10cc21904121852485c61b04461852484c3790a8e17ea483c6230b1a186a482c81913e1240614d853a86331aec18c86f485bf0b7c16344f789ee2b3a371c81506c1021e56786e30cea1af2037c08700dd0c5e18b89e48c5f18bc3168ae291ff09ec13348fd95aa111c21c488595a212cc442837891f72b4425983790ff61c9247cc9950dd1225644a872491eb0cc41b948f388822b82477c29504c5235e04088d6893b1a043ac43f39ada1dc46b743cd879a0ee41f942b5823e0ad2041c49d006e020a476ce151c551bf668f86fd1a4123ae2c98360809f03bc02780ea91d301f41cd851a837f347c0df8d20875739e41d58e7a90670dcc3ef80351065239e567867513da0bd436e48e58eea0de2116cacf07e219fc11648e39a3e1bdc69048e19ac2236e6a28d4c91af051c10648cb8536099a461cd6d0eea35ba2eace790baa39ea460c11f06e50bae3ab82eb0ea11fc63f8872a88d711ac56748b983e207cc1ae48b58526099a459c1e303ca0d72044c089015d127e56987091732127a458c5470e11227668f86ef1a41226e6e888011ba5226674b83b71d31225e542859908fa0bac3ab422d845a1b7244acb630e35224e09186189123327c64e811d02460dca446c65506c1119623283e691173984444ce711d0501be0378702910f3a0c747480d95a612cc1bc880d0e2522163fd86ea894f282c25348839db23b9a1d8c3b106e5220634b86650a1a1b04242855d091921f614e8ae090f71a6434e836090f335346b0487595aa115c2b94873930216642a8861485e726fc17989c690e30be41b9486f85ee0bb43ac486d8c3e2dc430c486b8ffe0a2e37a828b0e4921a656a84470b65219e311858f0c35217e42f8ad490cb2b4429c8a0b0de9) (ReplayFast.packedGroup 6 0x285659c843a940f0d8446a872a92db20ec17f885f15a5121e23b848712d925a65128e2e90172b4c4b485128ad30d5c1c943f79e5a19fc18b8a1d142a286c5b58a5715ae0c4c73d88111cd20c2c184880b0e321c1c27f81e91b0611cc6a28d350ec220a471c8eed1c4607e410185691daa17142bd80b71a8235447448ad11c16210413c8b691512235c69f8ec71382271c6a68a0702922ce40c386ab12a6253c78b8e5914fe0fda243c62b090d2dae0fc82030fd92da6420869c96cf16644814111822220bc30c4b6593d62e744f64b638292051c4df48578f9a215a48fc033030d1b861d2891f0dc12d8601b871a867f043c19f4b5f8736022c39a4b5d88ea35dc6c54b5b878e2bb2578c33d06b9226e058837289b70e245a3838a890309dc26d4475913611d21fbc89b0ec6359c1fb8d7b0ef2363c3c184810ace28943c48e2f0e8a390c3d68e5315e21c42238c89b08e12d6644d84808edb226c3b64b5791360fda3d0c5ff0d7d1b863d083728cdb0cf416a82c685df19b432a82ef0dc12d56569897d05d1294617282dd13490cfe01a80ec85ef19e40aa41538b960cfc17b837882a305440a98a50969f153441d897d15d92d36025854b07b92d2e26586e49693250c5d589468ac725f42b146499c621922271cad7118e138a5a2c14704ee22cc03c820c967f2b5c55288d30db51e962da87a50f352cf63598e6891b735ec34a86b711b528d6133857114692cee258820c961f17fc531820c8b7f152c2df48ef930e2c3c4774aab959e211455546ff9a3e1bfc69048ad9c6e22b471c48738f9a21ca59cca0d15a1279e4f28bad13cd2cde4bc8b32966b38dc71c83bb11e92cce48a83611082251a598c7cf09cd114655281c9034a175c2284b2f800a0de2596caa50e1e1552595c4550851022603d80888d3307240f386990cbe19e45884b29954a294a592caa514f52c8e4ba856e964308f411b8ae0963f115456a4afb95a60ca457d83248bcf38dc2f38e38963b19f432a4b198cfa195258bc5cd15b12c561a186da913736641438d96816f226c05b8b131a2902de05b8d2c9627347c6908d0d1652342a414ce4d0686392a2dfc5bf10512c463eb888c961b17fc530836a88d718c431b8378859f11ac2b942af855e0b3c1b048a991520cc456942ad8bfe1b920eec4ef055a1f5a0acc1dd07da0562584c08105060834595820a960f00dc141818e805300b4014818e8fb32b4437587d90e492c16230845513d92c0e3e787c50a75242e2cc890a96032b5c4ca8ac095ff04ac096836c95f3254c3e88a6902620d9a16bc2d7058d172e4e08b951389171e2e385cb06c12bde0de81b915c12bce1b9859700fe018e034807100c602ba578ce611dce39c476c8e83155e29ba544ccf90cba34a469581bf1a16192a2b8c57104cd1b7e54486de95df09dc459826495db174c276893e95bf2b3c2a88ade9043076c4104aeb8f9e0a543ab4ae98b6a1e6a573ce7f1d021acc73487b2921b09e42f782648a1f24342874ae58bf2187a56fcacf0f9a0fc256ec21315b72c1410a4767918e1d9a0e3c07f06e5070e0e181c709b12b664698979127d2b3613b85f2959735b41248d6e86df0db4582836e959312bc1d34ac7878e25e426c8734958b0994589826a8ecf298456047638ece1d8c6b68d6f1aca2cd46ac4ac386861b324a5c953118e252a2c4cacf143a1622560cad709062e4435f4a49954a0992518cc8908ee0f3245dce371c7222ec56849df88ba29223d5c3bf15c212ac1b447a793a2156c3f689d51039126624c87aa891712643d3447588ea122a233c4671a59226e05b8d2e8f57277c3d5449193be3b3a1fcc49111360fe470f4a2f8922386a512c4911c31125e748849688d7118456a446988d22b4c512846a8ffb1ff456947f990161fe24ebcb9314611f8e36b835d0d8e1f8a3eec4b10fb9257609a8a2e8d3b1a744ae49a983ee275a489c0b312251fc641c87f091f323e456b48d993522b5a2c0c58115a91f5646c87d4949b2b5c530899514991aae3558ad085bf0bec16f49fd808627f251dc8dd1475149e2988526957f0f7c19e82cb0be920161f68804918b02ec48847eb918a1faa32ec57b0cb91fd63fa88f6957b2a0435f4abb950a13ba55cc3eb07da0d7255bc70f09052ad65308ad695671f5c37445c38b861f0c38c883495631ffc56845bb950212ea05ec9470b76099c05e42df87d60b7a557ce8f092d2ab6023802e9557153c1744aa9862e0de254ec27904212a1e3ff88648e8b1d143d349fd816624422a9ca9d06722b82247c47f091e16540df8d0a8097012c2a98ace80c7018c03382108d5339fc2b2c9fd1d1a1592039ca870d5101c60388097042101a6034807304212a9e3e2879a8e2f1c5c38a83608113008400f80190b2e0222550c021003e2242443ce71110e125a18ace23062a388219cce37067238e23fcc7f90fde1caa54ece391c6e0cd43dbcad30d262b4230bce37168a38e219cc61706722b4a249c7b7092528fe51f85a79082169a54dcad3152f25f454ac5510e1129b65368ace952725f430a4a038eae2e043aa45c59406171462f83cd191202d2501cc750ba6317c501413d827a0dca548cd590d6e2a3e6b08d7692db31d450146498c9225b2328c651159d2a1e4a98ad0832300d40dd81908bc325245bb893e8113128404445978472)) (q (ReplayFast.packedGroup 6 0x75e5318b0082db07640eb41518e322b4c17180a512ba00ac06580c70ba205441e389790e6a0e2c1a184cb10962ebc27741518e322b4c17187c9029616b449f8ad901ee0d0c1b58735071a17fc1e184b916961f5c21f854b02da110c088414b85fe15ca09ac0a512ba02d43e4802b0196031c2e8897d0aa203e40a881c903ce07bc1c08ad70bde14141708873029604d20a8c0b50f9225f42e885510c2a164c2e880b512fa25740528ad7154a291c1a1802b0f92154407c887302a20b8c1c8830d0ae505465bb85d1016a1f241bb8127024a18e431d897d0aa2178c30a80a512ba00ac06580c704c22a9438c841915da291c07b8943069a24b41a1836d02a20ba44ae851501fe17bc09d873a85d32a5c42e8ad082a32ddc496855112fa0ba45118a17087e2b8c56883a110ba202c2f682e5098a24d20a5c2ff0ae504d6552897d113203dc1a1836b071a132c3eb82ac825b0b841c640a5816a1f2422a8ad312fa17442a8861508361e5c35286a30b262ddc1b0876f060a2262042caa50d4a1a8c32b402b80562a9456b402b82a204d4052808504be2b544ae83e7025a0f9c56a895d02a204d40528085016a02e42e887c90d36106c2b982ff15a22da421482e30dae2cac1c080c502960dd4015812306ee0c845ad8ad688530214569897d06ee048c0a5842905ca2692096cacf00aa115c0a581b108522b44058812c883711a422b845515a625f42a886150bc62aac5aa884308350f9e56a80a50d02116422b8455159e2b4c3e4869b07cd11660a880a7014a097c568812d15aa2574568857305fe05440538375014a021405a80b904be174422c814b0056048c02a87c916d20ddc56983210dae0f1c1c08aed15ad116656a895d15a215cc17f8151014e0dd43408135014a02e422c838102ae2b3c5b48ad70b062bb222ccad70dae0f2c2c18ad314022bb21f3c55108b104b6042812d05c20b8c1b985ef15ae2b4c02a83810ba6149c276897d0d990dde4be88368297052c062837280ab00ac02a857c86eb021402b813c82d30f0c1f34151814a02d42e88ad502a211a422a845715a62b3c4be85510f921a6c30185e316aa2aac421841a82a32b544ae825904c2031c05281690cd610fc2b98a0f05fe2b4456b81510bfe155412c825f04c2031c052816912ba19ac1ba8157026e136401583768aab2b3c34e837515ae0e042768b0082a30bfc2e8825904c2031c052815102d22b444c18b470cd6032c1b382111002298c4ca89be88371824475437780aa06d21bac71905fe02e42f786d700022b4c4be8a010b5a2bb440f867d162105a65528ad682c3164c5bb4151826a0294063826104b21ae43808151154a2b5a0a8c7a30ba215543e2879b0d421a7c56b8ad5017202ec1ec8acf08ae10fc222887505fe097c2768aed11320f1c56983e70dae289c0ab89b6826b05442e88261014a132c5bf8ad7154a1f140638135153a265415641518ba2096412f8261014a132c5bf8ad7154a0e5c26487c5010a031c09a815106e62df4055875913ba0ab20a8cad7099600ac02a857d02a22b5c4cf8baf09de13b45b48ad082a3212c46e86990c9a2da4568413595ae2a94531863309de267446f8852823f10342088366814b04d405284c50972057c0648259023e01540c485ed15a904d605280c9018e098412c85af09b205040c780c381620852052c0a512ba2b52052cad10ba202d406480cb04b2097c1308ad7154a0e5c04280cd018e02941bb82e106ea0b8c2f789cb15a60e0409a8b4f0f8a224c1b940a5810a057c052816901860dcc0e8802b024601540c48151083606cc3e48161078e25f41938ad316862b520b0c6190aa22c7c56941518afa05843e48151078e25f419041518ebe112456a40a5954a29ec04280a5078e25f42c18ad300ae0dcc26d859b02a2115456a40a5954a1b3446f88dd15aa029422b845508d22b3c56987c9104e154441d882e814b2b541cc808502be10fc2148449088618143e4875f014a0dca4aec3ed07d617ba061c0c3015a063a0a8c151085120be2f18b54814b0294051818e8ebf047c0918ae10c320f9c2a883c315a518160428acf0ca21f7c26c802b0af9160e5528a7b078e25f426d859b15aa2b4c22a8b2b0642054401584d8829b260c56a82ff0b0504d60a681350e0916be2658ad7154a18cc56b8aa516fe131426583970732032405a826104b21744302899b010a057c05c84c509720e5c56a85b308aa17b42b9811f0b5e1b5a302cad312fa298c4cf860509de06942764605810a057c3eb8ad50a9a2864091812506e617b451045af92ba0dca070c0cb018e25f45698979078e02d456b860501c216bc1c88b0d06d6266c4cf859b09de12bc56a85b309da110c2a5882f0c3d03860638ad302be02141cb8b85055a0d6c4cd8ad50b661a342f685ef01c21d7a5c2c0cb018e02ac520836706e617bc0e8802b01fe0c9a5c0c1471675181656b88c70c0a2ebc2774b7f8e322b5a30bce210c2e388a34acf2b151a3cb20efcd670d29070e0ef81c3077d2df6126824906e52dee69a81e91a6d03ce71b80f31c712de65378ed896ef210c422836096eb02c426c4b7389b20da25b8c9f7138d255e4ab88f68d0f1a1c238406d81220d040364b6d8b82256c420894296d7165c1b9807f04292c2e1c88b0b07250d16185834514ad0d1e189834714ad) (ReplayFast.packedGroup 6 0x120209cc1390b1635da1d1ce791cf60e8c1d48ae0901728c448947dd9a1a06a468547d3849205ca39bc37508d21cdc68f47a3806a063a3cdcd8f16b11e5e77089fb1dc51e4602c813c8f1b34a4174478791c60fca3b7c4d31a411d8671f830c8ebf0e14235473b88061fb239cc64b06e91cb6033809714cd1c464a987308e0300dc37a46f7816a1ce2107c20f16360842371c3751a9d1b861ba86828c0f136430346d99c6e38e445d88b715c51a9e73c8e7b07561a9a360ce171c551a9e49186e08d3f38fc1868e5c866338dc1988e388d3b147c00283f28d2b347c69081cb070614aa09ccd4f1ab22a446b081388d0b39b4354460787260e3c16c86068cd7362c23a41d7955e1eb45378ed91dce19940eb465991ce2aa222cc7ad14de220c22c46518a6a1aea31dcee113f63b8a31cc5c706c218262a683d0823304644604605816a09e436c44298d1210a22d7c9810b32186a176c2ed13dd162656785510b11165609f87048b0f19e432a4583881a160a138c29104e209aa2c1c7890e891576685855d159d15f64be89468acf07a438c827704c915761ec85668937126c0eb40d781ae15722bbc1db130d0e961d583731cf20e9473d456786ea2544234455f920e24222aec0d5030d15560fb81ff0a2914ae37786f706f1056609d81588a3f35b45be8d6e8a2b1fb44f78579101e19dc1bc450d82761c12265c6770af1123e1c18378807319f42ba4031806200e2139c273051e09aa241c2730522099a23fc27311690d36360834c88f716dc23bc979128d11a65bd8477091d116634a8710885320a4353408388ee2dec041441b90521e1a206c8290acd0df623b837c881711dc5bd851e87cf11dc5bd857687b311dc32c43cd88ee2dec4ff43a188ee11fa1bfc47707990dd65bd859486e32dec3b0400b96f6002c6a18d5686cb1a54286434d8d2a1572186c8291ca10bde5bd8d4085d32dec69f42e19052394a13fc27f03720632168c5870c350b1656989810a9a139201cc039005d077633a89f916c9075e34a839f08f505362c58d5880ab17fc040895e80a30b1416889be8057014401580b904c2096456a84550ae61b5c56b80550fa626540a640558056014456a845504c202e456b85730dae16cc12c8ad105c6265402a899501361c64541808509750156595840b0fa6015209ccd791a8a1a0a042c081161d0156595870513f605242e5405192ba2b52015c02b12ba2b52015cad302722b5c4be81d711be2b4402a81c905c201541c085ef0ba2097c569813915ae1c84015808503ae231c4be8ad10abe0edc508834315aa096443a845701fe0204074836d0f8a07740258551035615f402884d883bb267c1c085ef01fe0d0c46383b706ce17fc0e48ad3016a25f441d8a9303ba274c42a84bc83bb2b5c0ee86e485c32b3c3e486a30aa21b8a02ac5d104be098405a8ad302722b5c01581d704b225f45688a110abe0edc02a88df11ba2d3c170887515aa115c17483b715a620ec4278037010203a2174c651010203a401a817f09b21cec07c80ff0bdd0b86569897d0abe0edc508883b159e213c01b808101d1075e569897d0ba21b345684139954a2b5a042c085154a2b5a042c0b9017602d4569897d0ba204e40eb808515a20e0436689530bde0d0c16587dc827302d405d80b90fa204e20ecc24515c104e61ec85d115aa2b4409c8381088e01520ebcad50ba20f6456881390702111c02a413995ae01a4569897d0abd01a656a86d70a55015602a85b300d103863428474814b00d4074408595aa0f642e8844700d32b4c4be8ad5087e10e4234845705fe2b3c44c8ad70f92154446f84ed0bc6021455540558f1a1e5c56a85b3087e10e4569846908ae0bfc4be8acf0aa220ba015c0a5159e2b544ae887505fe2b5c55285d108ae2b444c1843f0056032c063806915ae265402a4069881a10441b2405595ae01545318ad512ba02945678457087e2ce443a8aa50056032c063826103ae054202ac0a5159e2b544ae887505fe2b5c55285d104be015401580cb018e098412c82e10bfe2c340708baf00d202ac1a1810706e622644c785ef05b604e40ec8ad285c32b5c4ca80a5159e2b544ae887515ae115c21f8b390056032c063826103ae2b5c5528ac083b3055c59541d781f2200407f89bf0bde0524402415195ae298c55b414d954a2dfc5a540a5814a2b5209ac13f167503e61a188c706d903862ff837106ca0d0c4788940814b00ac05c826104b2257405280e10f2e1e4435286a30ae60bfc56b84ed11322b4c36b87d301f2132c27740f995ae1f4c56982e309da2bb4497814b1762120a070c0e1154a2b5a070cad715a21c640708b6901f2237434c84ec81f3174438c802b026a2b4c0a882e30196031c36680f9125e2a0c0a5c4ef175e2c5207cc4cb06fe2c3427740e1826a2b4c05a87c90ba21c640a882e300560334130825903ae0b842e88259016a031c06480cb00562574052813515a61f2438c8151029a075c53d859b05c609841a188df06d62c3425580f9019a132c2628b4b01c207643eb40f9925e0e4c0a580f90c3605741e1854b024a2bb43eb85ed07de2c72170c6cd05c2132c25c84c506fe0382170c92f067a17bc3e98b0083b3152c07c41d794f6166c3e487190f360b8c17b81d7068613b42a58615078e24bc5a084c909960e442cd872d0ead)))) (q (q (ReplayFast.packedGroup 6 0x46c07443d38af62b3c6868d1507a5236e6a68d6711b526de50e89b680d7025c03583688ad30d3c2b44b9786c224541ed4b658736022c08680ae8fcf111c0a387df03151ac622387e68cdf072433744a989522d92143c149050e00dc3588186971b07dc4fc8b8d13112e4e3f6873b0a8e18625c8cad5089e2e3e221843a8b032b541f58580971b0b9c4e04b8b9302163c4814b8993361ba23b5c76b0ed12ca67058b2896872b4c1908b43064d1fde40a87f680f301e438141d395ae1c640e94b3f8e321b6a4aecad715022cfa4a6c343072e29923b3c4d914c90f9e0f4898c86eb0a0c4a64269837601042cf414d950616343ae40e184f2076c1344083890e15ec68a878d0c960dd409c8d4507ce020c0a680e087832b2c23840738ece25742e7807315a21ffc505871507812e1e5688a0b15252e161e2840e906b1f2441a4b7f83b20cb44b148f5867623d258cc4b516312dee0a2824904151b3e3e786ce805f02cc01747bd80f61ef23d4c7c50e321ea239ec8470e7926fe46389be95d310343c44a87829e0dca51cc91306b9258e6b68d6f0c9e147c122833314711d9e4ae885f13361d9a4aecaa515ad21f6148887c917f22fc4bc89a287771d844ae83310776147c343486b90d62b42271cad112c62a1c56840e395ae1c3c55284e281bf038c06f4abb898e05a22cbc6190bc61cea031c59700c60dca06fc0df04152a8e56b8a6115451ea63d48ae88f3f2b5c38c8aba8c9317bc075412182420dca0ebce150c9238c4233877b1ce20b843cf81d688f32b444208478815b02b41054b65951e082a5adc97d16ee03da44ac89515a11b3e34086cf07b92a3e125824706e50f4e0df878c8227044c1e946659dda19924fac66713f2270a464c12b025e0c92031c07b00c5222e0258a7287832b445d288c90782169c23c473b93e627d439d445988b2289444549a392a6169c4a348ad9a9a2a3c33548ab825604bc19541c5825604bc19041c1838207141b947f193461fc23bece2115a61e0c3be8e371c7222b471788ab144a0fcc5accd7712452cbe3b88b2f16f9274e51289d2911738bc4454b57848205ca337c66f0cb62c425aac5990ead1c2603883728de32b5c4638ad715061184378871911f111862308ad48de31bc4384845715a92d160a489c8963f006c00c801d10651fae72182e08e131bc456b88c715aa117c56987eb11b226545a2871f0e3a13fc2b387cf05362ddc2e9897d0a9a1c22205c3cd08162c7a5a7c6931c192c7e35b86868e97111c58f47098e961c241518a18963f09dc58f4b4591b207a43454ab196722a4e55886f48e972a4c2c6874b0a2908b6567867f045a0c5e3a883170eb12d0605a88fe965b2b4441d88770e492ca65698e210d2610a218bc2b7062d1bc637888c715ad2c7e0a3818c963b230c4d0876e96372cd41c185e695eb111c0a389c895831f3c29d493b850624ea18bc9ed062e21bc1bc46f195ae1bc438c88d88de32b4413d8ad5158211844a98ad715062b3c33f8a6111b22c044ca89e703d21c7c38e856715322a7c4f6826b0b4e174c3e7894712de1bc2560cad115aa2b5c22a8ad31076254c500856711b12ade459890c955709dc4598ac4955315445494417888e051c258841695471f5c5604a9787e6000c28f473799121cda548c85d0c712a262e980b510e523c63e48ad31076173c4be8a9b0aa223c253dc5510bc5291e56984b30ffa151c25e44979cfe125a502ca0513e6271a518c677096522ee56787c91175289e5178e2e944700d4397488b9c86222a43ac8750bcd196632c8ace893f2b4c259880d0a92127a378c7a70ab6151437886bc942f156c5718a0513852236413888c8dbf2a8c4bf86de937f29844df4a11967219024aece171c162572507c59b072128062e98a008afb16dc2be4a0192fa251a32cc82706c2153c3e183f08cab196c32a448d959e1f24322867f045a2a0c2c6865886cb0d9424649b78cfe26da0b0c161152527fe64f846b193927761bf864a93a738bc4e5ce4308cd26fe4ca8b28936f2a2c40c89e6827335146a686630271263e7398e82839f347c0e78d2092bb12243b0830d0d26388c34443cd9a8a0f9c343814d079907666b68d6f0c9e07623b7c76f1a3d255e77089fb1dc514ae68f852b1a411fe600a800d16891a660f7871d0d311db60f081eb0ff10fe63b683f88ef32d5c1fc44858eda1de220dcb570ef10d961b2848485c30b8420d492f85c2398a233c2e11cc10bde23382f6816f02dc17b49239b222d62174cd2b05d1052e0a58ad68b7f1a942df49098b9e2cb23b3c76715ad19b6164866c907b20f450047158e2a266433e8802855f088415748f18bc612ca42ac5450c3111c664f8c9d10aa22421e6c3cd08e123ae03f80ae83af1d1474181d688eb35dc0704083810611d22dec5bd0b820d8222cced51d8e176422c48e786ea198a460c6830d2a0dd22c2c58512ad22ee2a585b891170b844458aae916f0cfc26c418b831a2bd40c548b595120ba2186ce410619224e2598a9a9107151430f438b812e0e2a39bc3750e6e34823afcc9f193a1d7c448428d8a9215aa111c28d04461af243ac38516691cde67c873690ab0014235485393520de202dc05b01d5212e2488ed8908720544d2473999f22b3c68681bf0e7120be2f78472905338ac3b04481993e049c64e43a9852e) (q (ReplayFast.packedGroup 6 0x1e243a2845890a3121c2bd80b7001626941e98d530ec62a944c18e590b5a2b4c3498e891c423b1c42887150e72353c0ef84850f0610343c4874508b3265478b82ed08b105863e2816090a3195c5bb854d10a11cfe2d6873e8abf27dc2af4811836205dc382455f93f2157a385cad315ae1584568454f8a8e153a0fccad303f2151c30c870a868f2104496434590220d1c1a283fa8ce3048c07446558ce219522d1c3610b4e168a5b0c04b0d021b44536479f95ae2a943cf4b178ff60de23cfc79f15ad2a4e5498215014e02c40d94afd95a6388c59a87829163256c4584595837e020a1f0ca8d0559009e08b802706b9085e5468a66827f04fc56a83df07c217ba09fcad111fa0bfc4348ad315fa22641a18afd10d22b4c2e8897d09f21f4405c8261162e2b5c57e886915a623f401382ff04b20204258896105960d741c08595027e2bb410b8ad5107a029c57a803510612c5e57e88fd05fe17444c18ad695fb2a9456b4aa7823a01f40744a938152028c0d94a4d959e06ec5e644f9907613e2424c7711091273e54789cf151e090422749cf889e090c1b94903972a1aea30cc5e30c320a8c1bc48d5918e29320ebce590ada075a45cc9151163169c4a148a78292063c2ba8b6909da2b5a20bc3b5082d227e1cb8bcb09b1150656787e103650bd65b087251672061a15bc759056e1d42155c2f50df61504155485b8a622e1a0a8cad7132a054242cc1a50b4e0f6a415c2ff07b62b42292ca1b0a491f0656a86d710bd1bf656a86d70ae506ce56781b115fa06ca247c6fd091e072a1d3c719154d09f613e83a685b70b6c1c6c39707191c6e3e787c304cd1c3659c8461087d16ae59c85b28b47235441a4459924611622c8c0ab16e5130e02184c28b1f1aec5ca871a889f113c22e8ae08a9f229c25e454397520daa294ca830dc9143e165806a88a3273c76a43e395a6229c458434b95a2254c549430f8a52150c1e8421d843a2b42176c13914c62bea173c14901090b0e3e785990c290b0613c88b304d908761608451043a2874567829b016a14ea10ec21d0582114405a82c3016a2402161cacf0a9e20ac3e7853a85431a0433f8a6c844316442878902843b234c4ba8ad50582114405a884510322a04110821d1646227c42c885b0542206427282ed12022b3a150c2e7016a164448182c3054209e413342e7932a0b9c25942ed8cfe0f8c43442c5816a11ca160c451108a20644ba8a8111a60dec0f081a503922c5c48a8b330a9a2a7c54c894f15aa0b041628461143a284c56785ab05da0c3c17d858f0b32240c30a87cf0f821b3c1318ae303d20d2c3aa42ed8e1a12cc2d181db11dd0b162a68819058a227c42c885b09662b5440c8a81132a0b9c43483d505da0f8a33bc5650c3b15b473f45a38cee168a2d5ca1308c225d454085ab0b3218543e787c104c62b8c0f48a590975168e2d185990c2a1d543e781e904c5163e45c88ee85cf27e44f882e713850b065c5858f05821872350c0850d7d0f6e35083da97c31b5c03648eb811a23aa5efcc7501b12f7613082590421033e06780d306cd2f6e56a83ed0ae513765678551143a13725ccc97d12952206025855111012e5e0f781e702922c425c2c4ed15ad235e14188d68287050c0db818a92e7076c13c8972964f007c00c834309b2299a15cc2c305721d4a58cc20303fe27fa427c3610a96213a24dc1c909350bde17b8d1f016e0f9467c8b271a41133e54684ce85a70b4c5694a4b8b4e2e5a4cbc1c9173125360e48b188ed7231c4a643bb87762b4a1a8c3510ed51fde4cb87f6906b265c52547cb970a2b4a2dac5b510691b7e3e586de89471a8c2514b6580fa2d92597c775165d1fc646687f092270bf448943ab875639e25dacbb507a52a5654a8ad297b3007400c81ca97af008c00f81ca97ab00dc0754b3f8bfe298c0408a40809b0ca4026831e8c9b2b5c541864c8cd326545318668957b265455e489b967e2b5a2d0c3850b411ee60d8802d11350c9e569832715fa0ca2376c7b90dd92f4e5e982ff08be15ca5e9cad310762b42109c1490cc2084a564c053031d126e33d8b99135e27b2215cee51e2e126a20bc44915910ec61ea837308560b3420b43ab9cf60eac1d84bd18e1e298c3724bcf82922c225e6c04109852f2e5be814104150b5e16482d69793200416f4a8791661a2a2cfcacf08be0a542cf81b100822a1a016c1b1005a0f7207bc97d01ed01fe03f839b06d52f1e1e386cc978b2b4c02081d11685264656b8aa50f3f234c3cf8baf13212f0e3eb8ad697830d0c463836e977f0d7402381b489af197c26b4bbd8bfe1b925ddc1db04ee17c22f4cad3078e17a457e832697732ce421c4bb7878e250a5dac78d0d9222d2449cad31076224a5d6cbad041602c405381b2976707840d281c9166d292e3f98a4a97630b9440c838c95f72b5c3838a8309751ace3598e5889471c8425143239342072a169cafb064600fc022837305a60d725d6c0a3015206ca5d4c04f09b12e9e46382cd129916a602c85a894872b3c1b987df014e290a511ca2306e51cfe25a836109da1cfa5d2c2ff087928e636b8a3881cf0394073818897471c3c1b087d70cc222323e3ca0d087913063e384c084d32b3c22f8268973f256c14180350d1d2e76230845508be279433d8ace973319ec446494b9076252a08dc07d0766) (ReplayFast.packedGroup 6 0x6fc67c83e51a2a1e346a9837f0e72353c0ef813912462b4c7058a251dda002c3b183f9029e0e9476a8f171d8e1744744841d1cb2075c26c85a9154208ec15688eb18ea0332016cad515ae1c645418aa5132a2b3c06382e50f3e098412f825917a212ec58a85f10bfe020420b8bdd14ea0894113823704522ec426d815b09b2113c01640f390fe0582068c0410369031e167899b0ba202d415087c900562b5c0fc82cf00560a8405a899b050e1e7c2e882cf15ae03cc20e856d1cb203e459c80d118ea2a94744802b016a0a843e48c8906fe15ec05b800b1dda266c734813f04c2096450e86d31c46180c2cd8ad114761b3456180d519f222d46a98e0b0ec6031c2f18e3910ea208c2798b26818f05542348c9d018e27fc3af89f9072e085c52b428795a22b5c55285250f92174451d8a8314ae279c33d821883f32b4c50e8315091a07e210cc6cd11be22e427689590a96165a063c0c70601055656b8ec71a9e077c24284590f06160a079c0f901a231d4167879f005602d41508eed027e266c73485d11a16055450e8b831c462b44644837f0af602dc0058d15176a354c3b18b3915ae2a9478b8ed51d121f242ec8ec714761b3446f88c701aa396467c856d0c96382c39b8d4f05da077c4918485144a38bc0eb877b081a1e243a284591c6e38e40798331117a1a543af80830cd22e8c2a585e282ab2b5c552802b054217445688a3b0d9a086446f88b90cf62a0c4f340f995a20b3c56b8aa5054214943e4899b027e174451d86cd11be209c06a80f909a21c3c45c8361083212fc4a78959068e0a1c3ce8861142d03e616780b915ae174455286cd01020a8451d88df104e098412c8155006a034c01b83470a0a13b41c0867b172e17bc0c58215020603e20aac8270f922b541f787db0946009c1b085a70876152c4d2846108be19fc2dc40d596d2141426b84ec81a30b3c56b8aa50542266c2e880d501a22b444ad85a50d9a2db446f850509da135c1f7899681a317441678ad5016a0a8418d8ad7085e10cc59c8ad10f9217444d480d101b20354552899b027e098412c895b0b4a0c043668b6d11be13b428288270702265c33d81550cb6229c2f7814906f217ec0818105042a2f041c1804b064a02c43c8431b9336287433f855f15ad0c562a885e30fda287433f89ea85430a8456b42ad9a1a2b3c67c859485432b3c05a8c8906fe3bb4167899b0f3e04fc12f85d105420ab401585170c5a21141c0809f07ba06c45528e890af602dc00583d31aa61d8c5678e691d8e2b4470586cd0d262e6441d834309da39641ed856d0e721f846a782ed03be248c2428a250efe10343c4874508b2388418a831a908b0ab41678aa5133617442f781290206217c0e481a5108a2d6c4a187d110a22a0c45d431b86360e4a45dc7190dc9217e15682cf0bde040c094899b0ba22a94000850511aa2b4427c87d110a22a9450f48518bfe02041b3462d95aa1e7c0158eed1cd204fc2e8845f0c59145e56a879f00560ab45678eed1cd204fc12f85d10096214405a82ad0a9a012c56a82cf0f3e00ac5528e8919120dfc2bd80b700160f4c6a98763159e3bb409f899b1cd23b1c12f85d10d02027c2f780010206141446a8e590ada2b4470586cd0d2613e427687d107961ce46a782ed03be248c2428a250efe10343c4874508b2388428b87e11781214653683dd0c5b2b447058561107631d42b688508b5315ec05b800b07a6354c3b184851c462b4c7448acf1d8e1ce40a78b3515fa160c22c4423811a2c9a20ecaa5118e1b3456842ad8542097c5698ad5159e117c0b48aa5059e266c130825915061c644df86330dca2c542ff8085010202742f7810312be29942c883b503862f32150cad5083a2b4c1678aa5151a189c4cd8a8d17a20204567845f04c2097c38c87c5055a1c2c54e8003008200b411482a10845167e5678ad308be006400e80410b3e16a4539442388460adc3f6441d859e2a94546862713362f4405a826104be020438c81d30f8a0ab438588df11ba2a74001822909c21fb4211802d1336118420e89ee8847266c340842313d10d661ac862d0e751c2e4cd8bd10102098412c82ad162a16441068103013a17ba36ec3c315c113ce5468a56859f0b3c569870b159e28745688ad30aa213ca291c149137a2ebc4e142cf95ae2b4456a85b31672217c2b984550e162b4456b8aa515aa16cc59c885f0ae60b3c4ca85d10a46210436684ed15062e72291cad104322a942e88942891b27e433a8522860326543fd840116e20524587421994762a944ca8acf0ba2253c4ac8ba1016a1b342d688270f92149424682190ab621542f1854b0a0a13b420c867b06021b7210cc7c90a4619ec3a783610432213a42fc2cf0e162b3c13082ff05f616b451d88270bde0e041b088bb0d021432167c13f132a1c2c56782610ba20b3c50d82ff05f616b45528a3b1286256405a85ef07021f24427836110c208242f18b3f138e21563f6873b10a91c2e56b870b04c22a9438c8ad510be0bec2f78b3f15062654372492d951a1b920a7c14f036e06ca2afca830f8a157c4f8470b95a63bb43858c75090e2b5c5528ad112da382c496883d0e2a2bb207ccb7501f124b62bd80b700161e7c01589a507a6354c3b18aa50ba2260c2b68ad31cb204fc3498e891c4239a476387391a9e077c2428783081a))) (q (q (ReplayFast.packedGroup 6 0xe9c54181d3162a237c46e83890726209c2cd809e819b0d541a9820c813f033418d40278f3e00a41e38325072625f4552899b06620d4401489330f0a097c2e880270702027c04e84ed169a0f4401b8ad5086620ac4e44351809a13643c0826104b22a0c31986e50bfe02ac04043319336074a192caa513360d0c0e9431b89e21a042a043158ab6155a187c817140d0c262d083aa860b041c07f8a3685df06dc0a087d285db1dec3bf86171c5d0b9e024845f063d0b3e164821685672b4c4be881516ee1392150ca1d15bd0a3e56a845f0df90a1e243864a847b229445183510b3a1da210cc21915a101f603e83af07660db210cc4b30ca223ea10bc023003a1d9a109c9030d5507e609581310725077e4218ad283af34543c641ab82560e320b0c3bf14c9055604082110f41052e4ca895c80ef01dc381413f951a0d0c0a540f995c227ec26f40f3851e0a6457040e38ac631d206bc1e90e3209aa069c8090fde281a063cd651af503065698e210d2620a205fc7cd07e901ce0338097071d00a60148ad6805b347c69086f30df22b8a014c7190ba2031c016802900e62b4202aca6100a901ce55286cd060a0352014cad5027e00ac4ca80b5154a00b406382610ba209640398ad10d9a0c141a188df017e17445528ad10d9a237c0638305027e265401680d70f3e17445528ad10d9a231c2b68e591c1600a4552802d0ba21a9435184ed0d9a2b42014c0730b8a15ec05b800b116a354c3b18cf91dda04fc014802b132a02d46448c751d1200b4734826104b2034c06587d101f2327427c84a30cc2195433d80c108d2388c45380b11636055206bc0d71002040c0b085ef02a227441c089c70b4e22e4431884e81af174455286cd118e265402a8a83097502fe2d580bf154a1b3446f83050a4a26543e489cd13a2086424d84ba817f02fc40085f50bde0e042d388b910c2213a05fc9c305ce271a039c02d016a1f2406385d115a62aa440a80730b26209a039c02d016a1f242e88ad315520ddc1598a1d0aa2031c40a8995154a2b4436684f91076291c46f8a9505de2a42014cad5005a01cc2e887c913522a94063826104b22b442b08b6d12b61b3456989430b4a237c27682ff0a0a209c3eb85b50f4a265c33d865502920304014825904c217445528ad116da1b34276802d0f92256c2d2850511be209c3d287d7132e03040a485b50ac22b4c3cf8ac3018e0b942f8809b017e0f0c11e82370bda035a014c98b120e2a0c59783790fda00a44ec830906162c1459c86fb14e614f402c818e8183052456d8212817f2c2c1cd84d900522d0c3c88ac881370ef41ca8b0a80e72b4404d8995154a1c643cf80c705ca17440398ad3078a00b404984db07c22a0c3e1826104b22db44ad86cd158613b44a185a511be0e444cb82ff072e084c114898b09762df424d84610099026e0398ad3154a02fc0608ab908aa1bf45ed8ad107020bfc5b68aec80e71584568402d95aa031c04d8ad3102a2e6c407807315ae00b438c8a83132a2b3c2e880b500562a940b080e303ce03cc2d640e38f8a2b4c2aa84e10a2a151c30c8bd30979026e0398ad70e322a0c4ca8acf04c2097c12c8ad508be2a9405c81610b661bf4071809b1021038e04280e282c3040c0adc1510dc9053e1a1814a8273207c3d4407395ae174455289bf00e603e402a8a830e322a944ca86e481f31f4456889450b4a237c45c40e39506265438c8aa50dc901ce0168ad7016a1f140158719150626542e8867d056e01cc1c085ef15ae26fc19e80c705ca038c163871915062a94567825f12ca2934385407395a601cc52e84ba81c700b456b8381150602d43e287190cfa0adc552802b01722b3c2e882ff004e250c568838112b201cc3e08ad280e71f142608b9308dd00b609f8ad7132a031c2e8802d00e62a9407c80e305fe24fc4a183430fa204e4428815b0e42197c40189d5029d056e55282ff15da20f4568414f8b962b4209cc0e301fe200456b82ff005a031c03988150b5a207c2f783810c721cfc2988ad081c701cc0168ad7154a26540638815101e174407189d513a227e41e580b502722a9440f865716ee0c3c2a683790f8a178a09cc72311be1b6a099c6ff091d038e016813f15ae265409980e31002040c52a815081c72b5c09c834301f201cc016813f154a265406388150ba2053c56884f9107a1f4428284ed10a2197c071415184c209642f7809d0109053e5058ad0826700b456b813f132a098412c8bb90266200452a89c302920212099c13f15ae26540398bb90272237c1a180f9154a031c56782e50ba20b1c05d80b90bde04cc1c0814916ee27144a187d110a104e656b8aa50ba21b3456840f980e62b5c55285d112962b42071c9c513a21b92039c5d115ae00b456880c7154a1b3418288df103e01cc0258715149501ce0168ad715a62b3c56a80730ba2097c0638aa50d9a0c1404080b911be0d0c4b28a6d03561b543408be10f8217bc1e5859f020622e426c87d106d900b605a802c819b2b3c569814f09b22594526402d8056097c567802d15a6053c644837f027e2b5c4ca879f1cd22b5413483a5019a1c3c5318aa502a224b407184231cb2343417b8acf037e33e41f28d150f1a354c39c8d4f03be382c77685a8819b2b5c552825f005a2b4c3cf8ad504d2322456b813f0bb239a468682f7159e) (ReplayFast.packedGroup 6 0x7bc2cf478d85fa00ea2ebc98515a911a62df84688b07175c2c1456b83ce15aa2dfc2e90b7d01be037835c86fb0df43c64791881a1e2a3c2c3e310191e064cd8572818338540608e5c8433256c10c44ad967210fa222c53709c109f622284ad076a09f23bfc4b109c91b1626286c48ef712ac57043fb901e22841fd4769840e11c23b3c7d109f11d467058ad115a6388434989d2826704cc343461d8bda10f2046c61d011a18a2103cd6f0ee235b20fbc0230042095a0fac1f503ee0c1a101c203040e0c1a39fc0190036095a325c64b15a11ce63e889428e6f201c1bc47298b9e2f1a368c04b0d021b440d7472191ce1a8a387c30d1cb919a668a86688e171d843144707944e119a048ce1501211b8e37188e68db31b6421440918c060242344c3c70096223c3444703941618ca37fc3c701891bee569883b176d1b560138d828da71f444a443fd90720ff2367c37506b91aae4668a610fe919764ca865c8d4b356438388e088cf25ac23346a38b162d722b2cd450cdd134626885648c63004c00783da8287111c0a140618376010403045418a82351446d45f59c2a17d2316c9b513721c92244ce170911142e15b898889bf2a0c28544d189be13422f3c34115e1031617f8942815b03140564517816a232a202c5c30dc22a843b743fd8fe61f52188c7571406145c3aa43078bce2b4212bcb350f6d07ce17482ab19f107c6685862c826704cc37040919396119c046c6171c5501e6013809100f207a40f881f304ae1b5c56b87e306f600ec3188909088e2654568895d086e21a404684ed094600cc5a2408d9212173c5528027099a2f1c4888033123e0c441838a2107fa101426d84d9011a21c2318c07903e607c436b8acf08be10da03cc0270c6201e400983da80f301e43f1463186ea024456b80270c622424567409183b6235a03cc091068201e2344c2d916851a0e2db895b169111ee4ad847a8cf71e6c4b44329877a0ca2243c61f10da283a174c4870f1a0ba458982868c6309e4410461b8c62186a1e5ca83079519be4738b5d0ba219ae2c586388cd306fc3c64663837e1b82330cad305b2116232eca61118e294a32dc85b15a111e640084788cb3009c13746578f360eba300cad30dae18041ae4655932a2b5a328c2870dc1192e3ff89530e49127e5698975093d18e66ac86e08c672b4429c895b0d75017e4be8a5080b7017c02d437f86fe1e341748b1313b918b62a38d1505d20aac67c89dc893716fc3718cf90d92126a2aac3710aa9027e04f8ad686fb151c1be44679c8a119a314ce45125d0b8672282e08c3b390c49742ed945e0bb2301ca2f1c6117ee51282ec8beb289471845f19af2248a2e8cd790cd50bde17b8d508b8f0bdc6a9400b85ee002a05bc0b71aa1171605b800a88d311a433145c388d21a0a2dfc4691a9d121e243865c8af7121c2bd437f86fe197206ac8dd01a90c7e585831e81a7034c1b045b983fe2e321edc3db15a90ace0f782b28b5b07245cb45a98b8e213a2d0c1ef132d167e38e866e8b3b2a942e142f18b6e0bc2198c8d30661043e0878ad48b2b2af456b421384262b420a5c14b15ad108e4698422882f298442842898512105a161c29b0585160e0e488588afb235456b456f91a62c9a2b5c71d12990eee1dd8ad08ac32b4c4be80288abf20fc46888348abb265457d45558ec615522abc27b0ae1155613087788a8f0dfc2bd45419ab21adc063453d85ee35140058d510ec514d64ca892c89bb2b3c3518acf0f921372294cb2915a114961db80ee8a2f1b3c56744fb8a6e1aea173c2e715a513ce33e875089e3020452044e5872e29aa17ac89505e9138656886eb0d76200451b44df8f6a2b9a26bcacf143a1962150c2a1159d0d661ac855a89a339643da861c89831e4c4eb44bf816a240224fcad31076127a24dc1bf159d08ee11d839b11d5123e41d88dd0fed12360408b3a88b32b4c1978328861b1d8418686170d11112e3e6867908f910be2e48593155110b64bc80be883b202c45a441995162d9a1fac7fb073a1ca21f8cad3096612f450e85490ff90fbe4be856e87bb298450243db8d8e21a21e9c4b515ad0f46040842c879713fc36d43af85da382c512410f889a2e3a085c10f007e042a1d5c1e503c617bc1ae86d700662ab21d3c4ed0a050e3e4598628871b15142b54355950a2d521a8c8410b7d0bc63e682f086630d0c1cd839086372b4c16e831a864b13ec2be431f87221ccc2cd8a8d0ea10c6e17d831e85e315444be882c85572b3c68586c903ad098646d879a84b3112c2298ae084ab25f44ed420995a207d429a82ab0df6095435e415382a60bc458b89c6804f009c56b41518aba1a0a013caa5132a098412c825f041219fc0138b3f013d009e541825904be265456a80b9004e00a437e87c108c22c140a8420984b2097c0138aa5132a02e41308acf0f822cfc04f415b8ff62dc2013c02715ad00ae0a48400804f00ac541825904be009c230899b00522594567867f13da0546567867f0f862a9406b809f03a626bc4d589ad11be24cc49288dd111a1bd4413820907e1009e01380b8813f035c2944027804e0414552899b15061c640ad402784b2097c06b8027151a266c55286270976027c5468029078e054438581170099027e4be8028804f266c01483c70f3e096412f85d1154a25f401380d70f8a)) (q (ReplayFast.packedGroup 6 0x2d74351895908d113de2ec866489bb151427b42b38b8207d44a642558ba629e211acacf15a6287441d85cf0aa2137427c825515360acc42e85a8846708d41198a6691e32b4c50e88f092bb15b4763863b092d256658c876e92a31a6443d8a4a880b342c4ee8151163210123f8ce0b15a22b4c71086930fe11bf637e8ad490ab25f453d482385c6026a3cac1e90f2a11ca3f8c8ed12991c36216844b12290bc64b7885484332b4c5688acf03e6208c63a870d05e20862196c4890c52224c19646fd88aa1bf22e0c2e11cd225344a0873f0b811ed64a987f1120d0cb63da894082270cb40894949929207ca28ccacf0f7e14624a6ce690e161d944a08871155d208e6858acf03e6075c4118c748d0b39a42b6868492971bdc644494988f631d24a2caaf12831d141cf40f78ba603da23bc5d308ed24be0ab85ef0bb924b62a0867a8fdf02040b084ab0fdd245e505869916d2245a24bce6915d2024424b492389120c3205ecbab01791c464638710825b136409649218f9a262a484c9cb012225a45ae89091c45242e41d825516d20d82484c0e310f1241e48a83ee8cb309dc32c868a9207224c3a2869f0f6a0e7a480c5d9073d23ae09d8adc91cf1fb452d48e584ee2b121cfcb790f260e7a466c56d1cd21c2c4388aaf09321a7c46648e18bb21aa246acad7119e2362099c1f7040614cc09948c18d3e14cc34346a98f1e202224bc745118110362068e6d11121d1435484970f431e3c3d048c18f5a21c434b8aaf11820d92466ce6d0d522332404c491073f19941cf88088f4317643d0408b81160cc2215ced508552346332834c8ab329f42ac47a189221e82466c84b0f621a5c1b2834d1197176433248c1916a0d323d0c6970cca1e82215c84b1d8e176421548bd932a2b5a45acb790cc9002e17b800a8b8f171c005470f8cd2171a351c6e30c731a8c31c85d08a6707dc39f851e871b14cc1c6462989121c3a170c629167a0b82453c02d124214aa441c6251105225634f8b4f0e1d224e2b686288aeb1c5c2ba488f8d3e1ed2427cacf1a1a06fc1e6449b9a8a126a3f5cad70392213a25ac1e103d612d2232c2a5098a11923d2c57b0f4a07ca334c1f10a8e19a21cfcee7073d199677386648c07385c30146979dda1a5a3b2c7eb0ec90b861708764881b10343b247898fd61e223dbc2e10f111e2e3f5878a8c530b843c5430d861a18a2390c30d1cbd096612c8ad48937126c3904405880a19422b2c49b0ac9198e42087b683df198c0a841e783ce07ba24dc37d093522363cd85550f3d15d62ba83608d7f2b5c52c8a770d7d143609d822a817f152c05f437d86fa07ca0abc3ed02ae078c286487f8ea221c2411c89d10462b4a328cacf1a1a194210ccad1107608622ddcad7132a16ea438ce690ada22222b2c1bf0ac919460df86508aeb19e42ba486395ae218c36d4355847a0d52436c23d0621074e0e98ad68c9b193456b460789921154171804d0c0d19364ca864c8e071c0c568463595a2282c3f9863490c72ebc277485187aa21a20e3c1f70e7e154c42884ab15ba083c0a081c690bf07dc42846b385c601321d3c3a715ad0e26117823107110fde1fb84ba8abb2b5c531855c8cef1aa435986768f6b208455746138c26183c3ad46778f6a19da410c56d131d00a6014882090b71dc447244cb93f2132a2dfc59b0ea50ab667c85bf1a8a1c84156485992f2219a337c87b166219ba428c73f151e154a115c21f04562b72416caa108d11ea613b818e8eef12e457b4761808e22ca356cad508be1d821f4cd6d1ade1abc1f9877707d10e3631286e7071917063d48aae877728fc1a884ec811b2b3c6a2857b016e07cc46d8d591a9a35846858cf9050e20b471189690cd6385471583bb011906960e481a50b821ab2427c1e70e3a140a3b0c6d7086d19be34d853a88971c7422544679396119c0fb873f0a3e2d72335cd4503e635346858acf19f20a1c33743bb87761d840fb8203118117c65ac866b0be115265678549158221165678a1d108719fc27b4087959e2874043482d96b2268441641d3932a074a416cb590be2230c3b786e08f3b3b2c3ce42598bda096421f47218cde20b4390895108d120562ec8792896b205425a483984ee099225ac4b5143a137a416c6a30cdd20ae567867f143a15443e684f69053224c33984f690470bc44494817847a28d2337cd591ac22d7458e866e83e715ec0f9442b9dce3b2476b842a825b0d742f3812c88571e4c21540e381c60ba2408c0e3050d2036071857a8f0b2b4c4c0878490170b344b04809869a0d92403c7511111200e16783728fef1f3455447f585fa2ab2236c979121505a623681688a0f141c63a4169853a05a23f7c3bf12720db2274c0b509d11f5648a84f88fa717bc3c6440388060de23dbc5cd13251ebe3e68d0c858726042e6854d05851ea635388888deb00dc37a4465879211923d2c1bf03ad0df60df837c8f430d341b2478f9d921e3a3cfce2115a61e0c5a785fa81832b4470580c0892312443d7479d89223b6a3c9ca6f0f5d1e3e5378eda8ecb39c43c745c58b8a1d921b8c3710ec91d8e2e287628017002c3b146c586e21d8a34bcf170d2d0e7e78b839e869b3c5c1a64349927e0d244a045a1954a2b5a187c30f06c10f2e1e58ad688a7114c362454f8a9e2b4a159c1eb0565167e0f385a083df) (ReplayFast.packedGroup 6 0x1c1c4b488ed112622b434f874502ae20845678aaf1512249a202cad715063b5474488ad129a39644a988f9176613fa18ecaa11632157413c81e515a221d40f18ad703d212040408289021e191c64f8c9d125218dc091869d1b06351467c83e5016e0ee417488db0f361554644841905da2a6454f8bab080a2a0c0408c9f193a18dc3158b191c4625f441d873b017623144aa8b03063a1f444878a1511f617f4175473b9632327c1ae80a70e760fd2202ca270f6a360c2ae8d4519f20f9405b83b905d2236c3cd82791252322464f8c9d0c6e048c20c8a2715422c64568887503d235642aa82ed00220dd41d58ec71d122b3c2028e0b0d0e23b4214830d11261c843a28821155e24aa3dac3db014e3b1c46c8e591c1623b474488ac8c8f29d40ed80f30d150fd64ca80011c42388c0408c9f193a18dc58c8a830a2a11bc26586470bce2e6c4dd89070f6a27fc08183b707ea0db2328ce2310762b5c5528d831756157467c83e51a8a02dc3b18279001e005c0f18473130204ec5558a870f32382c50085ff09562b740718c890f9e106c4ad80db11b631d4115879b1ab217ec43c85d10bea263c244865115ae2a0c6448cf90aba35bc1038acb08e2213c5548743132a12ea328c687080a19442e1819b053a12040c5498f95ae185c38588931c42388c05d80b912320f6c7448e591d8e1a7c3a28821155e22b40538157159e2a24493418b8bda062a2e8c5d116ba0f042e14941801a005455b492b8f42215c34249278d0a1e82456c70b1daa176448143098172157405d80a70bb23b541ed8ec7016a322467c837f1a8a151c05b8d830aaa3a2413c8c9f193a2a8458c8637024621d418487830f222504557898f0d3e106470588ec8833360c67c837f1a8a156c2bb8d590d3a22b21f8c55d01022b5c2f789db1d8e00046a2895b18ea15ec05b80b5191233e41bf88db154a360c3cd892712563a2405d89531cb22e841db82790bce382c3a8856d19f20dfc6a2857b016e236c6c1888d0f221d1456986931c42020410e8871155e1e84342869f11da156c0df85770d4635644ee83a110f2343458c8b5d040e0fc210ecad7132a2b4c540821d1032106427f839d161a12ea4edc3df09620c1447e49d9928e2eac56b49d78ba6173c13247998ba61e6413249a78f9e1f1413148ef8f9e1f24131402984f200a4477407186d6013c03889a68ee302443b889ca864f351419347718a6611d22adcd0b19f227740f88acf1a8a19ac2c5855a8c37163430d46738ce61dc43ac49d581b6059c0b88ae091372b5c541889a937b2b5c6c18aa503c6265459f86cb8d962b5a391cad711be1c8c36d494586fe21e45ae84751b06170c5528a3f18e9248e76a895c865b248c19648cf9cd221c42b68ae9128922ee22a8bda8ebf236c44646cb950622ea283cad714c2233c559434795ae1c6454188c7154a218a0d8c1b31cb209e40d8826503662b546c18d590aba2b2c6a28c890a8e02dc063879b06f63a242b681e303ca125c0538ed48187282c1a340a98152030a1a3c55d010209e405584b11cd22ba46c18acb1a8a32242a380b7018e1e6c04888711d122abc24c879317ae008c34b836506020d343af86650f1e1a14314869f0d0e23b43708e230a0e0f62177c55d04f2020456681410892110c10583bf048e26f20d8cad11ab22b5422f855d04f2020454189d503d2274412d89c9016202b40d887cd16d205041778b070eb21b2c1a349d5836602e42b68d830aba2b2c6a28c890a8e02dc063879b15aa3a241bd84971daa2ae409b86fc93a307a42ff84ba939b1f5c46f8862814f2ae437e40a3814e028c10549c98146157405389c50415194e011801f00360a0c0a0820b0492194c52149bf913e1d620d9c7190aba02043e28aa504f22a0c4e289bf016202ac0a0820b014e09244c5825d036527164ca8bbc937f08e40ed8210937b24e458640b1815202c24d2c05300ae03b24cbc8b3149e0d724b1cb7f065e258a360c6c1061a0acc72c8e0b0659264e05a8264873f3b1c4ab839e864f06fc2f8413d93ba0f6467c813918e90136193804d02790e2e033838a930b32241be452592b61492191c0b711b6031c19181d68383008c00f81c116ad260e01a81bb0f511b4e2ae88d7059622ca304c361122a18222f0c5e10da603aa4c0c55d03c613c2037c8b300dd1fc62b68e0b15a23a247348e2112d21e243f8894116ba2abc6c18889154a173c3a889831cb125c60a084b10e9602c6058820a92b32a942e784f8927709e441d87111232292248dc76715a1246641d88c712a6280244cc563107622642e783430ece150a468caa5097d1f960ed89708dcf32246a286a316ba0f641e0c20707810a3610388c30d3a12cc29b86e7051904d60f18134823f047c0a387e4901f1a1c31486848d6f0ba443c855d1a891a9e353863b101d17162e287630d6e351405b4671806a19c242ec919123614aa2e0c4471275156e67c85c0852f1f3c14b898a85e30bc42ad430d8d820c32414c7070c2e272a186ce0b06191ede4b587b68cef19dc342480f91121eb4557869716f223441b2462f9c1618a2253c4a715a117ae459813688072b4c56785510f9a20a2192c62f0805077e5ea85eb0649021e569897d159e15440ef89a5101e2454043482d92a60fba30cc83b0e21021e56984bd010e18622e0cb5d105a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6447780a9014e265418081dd017a02fc01a817f16d502a6552855d04f6020403e843908860a2402f8647032a15dc567897915a22b4c07d85630aa2061405440bf8766046c09080e8817b2164429405f800e0404400807d0ae611845688a9f1532017c22a858115a62b3c41d8a8915361f343ca835480bf25e42308ad101022eac000899500be25e4552844b010e15fc48a85a7017e0c3a02fcacf08be25b45698463043a19f448a890e800f01f42b98aa515a210e434680fb0306110c1448bab153e2a640038ad3154a0a242ae827b002e00440f4868b12762b740be80db0bce1fba003c99515a625f441d8461002e00442f387e9058e0b9402f8713159e2294451845d062a001c46c87ee81531574040827b14ea076c13989390f3223bc08880e8810f02d41d4879510ad01f60008aa51336040c08281290022005455c808700fa057c541810f05122eac05480b511ca2d0423f829f0f2a274457088d907322992054cc8900020f7c4cd8103020a04a400880151572021c03e815f021e2b447638e0b019202f453080a8817b1f446448ed5154a0a24040827b1b062eac00b8001024602f40f480d704e20a743d540bd954a15746a28c890a8e02dc54182891b0612ec2ff8a65073221f429d8bdf0196327405e837d04c102f6552855d05120e6443e853b019632745ef8e590fa2356464485470b8a360c20d85d91daa3a246a2827b175617ec092897910ae34343348879017a322433481bf0aba360c3738b5d17be193c43e88fe817b17d4048832d017a20ec71183d911da05b409988ac82db2b5c05d80b9014e15742ec8ed507b63b1c6a280b51912151c05b8cf906fe236c5528d830f361554744827906120e8415682ed144e382c476832d1206213c0fb82030a661a5434383cd0b86342c2bb8d58824b1f44744855d1a8a360c467839910fa14ec2e98bdf01960fbc64e8e2306fa25a409241239cb235642a385c5083615746a280b715061764744808104f62b3c68581f10afe236c43c879b0bf605b474481c91766241c4678e23024505b627f83610976248442b86990bfe233c67c8a650122277444f8bd90c7103260008aa507be266c08181050252004400a8ab9010e01f46ac8c890a8e17146c18e0b083615746a280b702be2a0c08785d91daa3a24144808104f63b1c20b84bb03d2035c27f8799015239641b68367095621f456781f107ee152c46d8879085a1e6c2fd856d072e032424b412590f2119a091c96908cd032654b8b5c8153040c5688001154a0f7c4cd81050252004400a8ab9010e01f454184bb09fe210413d81e90f321c7438f80d71ab2151c2e28d831c16106c2ae8d45016e176476a8e891d8e2eac54f8a991276254c3ff88bf1346388c32d83dd078e25bc67c81970aba020464f8c9d0c6e048c0928481154209e415382fd05f62adc5438aef1166260409d822b019212ac56e8187031e17b4597844301520a741288471159e094c377816c854f360c2ae8d4519f20f9405b83b905d2236c3cd855504f224a46448c9f193a18dc091841905da2c64550831d11ae11cc76380bb017203244ab8ad110ea0a9c58c855d12520c7446b8c9f193a18dc23980bb0172005c05387ed00022a8413c8ad110ea255c76381231b06351467c83e5016e0ee417488db0f361554644841905da2b5c5d583f5144e101470588ec854f0d744c0865111761f6c7058ad70bfe289c59c88ed175626543f689c70fe610120cbc6f114fe0c6c21d8a15018e25145588a1116c61e6c17685f50d822c1c63a8687032e05420afcaa51506043c568828904f62eac1d98417097607a406b871f09fe1c743cc8ac51082057c052845f1276254c3ff89a3142a1c9419a85e882bf068c0ce8195159e0a9c2a582a9085a125426783bd072a0e4a052c1a3032a1fba03ecaa5021e2b44144855d010209ec5d58bbb0ae2191c1d9809b082e2a0425d807d108213fa03ec9790766020413d868308ee254c1b6807d075a057c0528372810f2b44552827b1756005c569883b12fa12dc302857703b62b3c28588ef010d142e13c879908e60fc44a344b795a625f40818ad1107604a44cd8289010209ec5d58017150612dc2e989190bfa243c1b6882b082e0e641ca8b91097621f406b44b79506040c5688ad31076004400a8ab912fa153c094899b175600043ca84bb1606105c285890f0cfa2452043c589010d03ee00b8ad115a620ec4be85fd0ae615746a2827b19f20f945d58d830ae223fc3ca8d590fba15b433683230f3609ec2b88a831ab238847058d8319f20f941ef8ad10aba351405b876308362b4c34987831d8e3a242b180e301f6204463a88790b9217343eb84bb14c239643a887910e8a12dc33581bf0c7112de1ef8ec711da223c476869f12d222b42c0892b159d03ee2ae8ad715a6158c7058e211b06351467c83e5016e038c46d879b12d209e42b88d5910f2223463a883b0d263a24541897d11fe02044878947105a12dc4ed8e5901f63b1c3a88c890ba223b444988ad0d3e1d144108aaf0e762b5c07f8107082e265425d473b8b0224ac567462b847a21321efc3df11f917f61f885d313b1055e7108ad30aba02046a28cf907ca02dc13c8d83156e2aac5438aef027604d4644822b1d122b447058ad71d8e0dfc6ac86930ac6246446d888d10f231d472c879b0ba2) (q (ReplayFast.packedGroup 6 0x2f6404689191d122b4c04385b30dfa056422a81770892078c3828bdb130223bc56e80cd0d020bfc255835f15062cbc23b80bd0b7e1cd2099ca6115aa05ac568899b011a02ec55c8e891232021a046c0730f2a2a0c25d40879c4606fc567889d17ae11c456887ff14c2254c0398bab153e2a646c18e0b162615746a282f704f23b540438a61037e2b3c54183f6810f14ac09980870a5604cc2c2408791ee31d415d82b10f4a236c3cd8969011a25e42dd80870a5a07a43cc408d9cd206fc56786c919f22c4c1438e0b0aba35140058d83083622745688bd715a62c6c71187830c763b1c47185d517b225343c488ed0e8a1a9c156894b011905ae009894082bf292456b415d91a22b5a039c0730c4e2a0c56b413390ba229a08eca8315ad01ce56b807303d2076c54189c50102057c5ec8bd709b20dac56883b7037e2b3c33f855d04ee348468f86f30df222744718121132a237c46e84bb14ba29643e689210a12027c15b8b2f0b362b8c3b783790fda082c057896f115e052408e88b90e4e15ac18986c313e101ce0df8acf1a42347c37986f900e62b5c56888d304aa04ca098cb0d0262105a039cad515ae265413b81cf1a42347c0ea815d095601cc1f0816b127205c406b416b80e62a340ae85ff037e2b3c3648bd917ae136456b855d11ae26540af808104ee0db4400816b000a27dc1fb8b7103962704213841f084a2ce40a48705123e01f407f843c82d7057c0408bd917ae13641b68073151a06fc5678ad7132a1a5416480db11c622741bc855d04ee05ac09d890c82d72b7442d8a8d0452048e33f87cd0b1a1d4a04fca1b0ab101ce0ae84ab0bfe06fc567828917b22f5c26c8ad70aba235c4ca815f010209dc0e78d211a3e075404f815d0bfe06fc5678bd917ae136456b899502be09dc0e78d211a3e075409181bf159e1b240ae8e0b15a212ac1448bd917ae13641d28e6915ae157446b863b1d8e057c5898d4505ee020472c81cf1a42347c0ea889d11c60d8c03983c7017a2b4c7108693107628743fe838303962bfc3998c8911e219a46c188db0f36223474485630ea22ba463a88710e8a156c55788ed0d3e1a143c7880882470dbc09183b3037e2b3c13b815d0bfe0a2456b855d132a02046908d1f03aa238c010800509a6216c36586470d161f3c2c6867f09f9048e0e5869502462a0c1fb409f95ba052409d817502d612ac2ff81bf159e2b5c2ae88d7132a09dc0e78d211a3e075449c8ad10b9627dc34a85ff0d96027c486819305aa15a20b5c36d100227044fb8695059207e456885ef017a17742b18ad282bb2f645eb84d902be02042ae82771a3e2604108836b041a16441d987d1029205dc56881bf159e05ac56b837b002220bc2e784a30b4a13b4282815c82d705ac0df8acf05122b5c4ca82771a42347c0ea889d0b9e128c44d88df0b4e250c1e3807313aa09bc32c80b511e105ae55b80ff020610e2039c1f900e6072a0afc33d02be2b5c1a18121167e2c020afc5ef0bce0d0c0ae808102420cf4568815f06860d3c4c085ef03a6048441c415f95ae25544ad84c11071057656b899515061b6a099cad7024209dc2ca808502ea29744ca86bf010212942af85e110820f2a090c12115ad04a63eb81ac824b3564114822705b5048e568824b00ce24e439a819307862b4c07e8766824307a45418862823712ac108816b06d5044652c8ad6821f234c56b41018b9e174c13c80fd07ce2baa07ec5d30b9e099a07dcad7138a053c1b540cb95ae382c5688d830f36242474480ca81b72b5c38c86cb029e2c32065c5fb119d02fe54180be819309e427440bf89fe13ba05ec3bd0db902a656983c505cd01f62f785e700dd017e2ae8d45191219a443c81bf0dcd014656b8007800e200403e857308c2005c00a8ad11772004400080a9150601444ad85630c822b4c27f80a7051e2b3c4ca87cd0cfe2c14104831680a32a940548a831ab2017c00382c9100201f42b98461002e0054705843917723a242ae8d4507be3b1c6c18a9f1532004463a857b016e171420d8051030a00d40bd8cf901f6147c68f86b7014e0a3c0638b5916ba3b545678d0b0bf617d42ec89950cfe0a1c26f8b050dc202f43438e230d8101465528017002a01f47058d830152356463a857b0b8a106c541805f000e03f408082c9100215cc230843908862b445dc8e89051215746a2827b07be3b1c54f8a99002200040288081032a06741d9839502361a3c074815d07220e4c04a809909aa10942674051817e029c147845b1daa2b3c68581f303b217644ca87cd0afe19fc191887909be2c143cd8b5d0bf617d405e8e2311da01440fa894c80a326545418bab153e2a6418b87a7145a01444a7896f166502fe552807d01523564541805f15a215cc1ef8ec715a603ec05f8b19118603242c0882a81932a946c1855d1a8a15ec05b80c70f36382c2e2841b15a22b4c3498e210f0620ec76a85d910561fc4468898510f102fe2308ad312fa20ec1f1840308ae265428a40bd959e19fc3e68ad11076154443b8b2d0d7a1bac4a782850f4d02a602f800701fa0404552807d0872110c56882890aba020413d86470766026c1ca8ad301f62c2c2b1818502ba03a202fc007059201f42b98461154a10e42218017002a2b445dc82890aba020413d83df002225e402f86050aee076c5dd8647159e) (ReplayFast.packedGroup 6 0x6640d1823703b2356406386cb0195003e144824300ce01cc1c882dd132a003c1bd807c80e70ef402cc3c315ee062a026cad511be23742ae88c7010209e4039805900e62b5446f88dd118e0d0c0268343118e2b4c56a807300ae35640438a830392117c46f88dd1d1215747118d451cb217fc25881fd177a1b2c7638d83019232242a385c500f6166c033825700fe000c00e8041019a2b4470587d10a62282c4208b69083622e418c86bb1a1a1e0c1e383f3067619a4191832110f21e6c04e407f84ae32242a385c51a8a02dc2e6856d1cd2388c72c800706e61e5c0028ad11c162da420d8d0d0f0619a457488db10f21d143cd896908ce21c455787930d2e0d941a686650f1e1a1434f88ed16ba1b9c6b782070d3a31d43a0853f15c901ee1a188c715a62b5403980571ab207f404385ff0d96032464485470b8a360c25888df11ba396403d85470b8a12c42ff81c91d1215746a28019003a382c03f8e0b003a2b4c020873f003215746a28547016e12c476385ff08be3a2404082790ada39a4711835715a2282c4208b691a1a19a419188790aaa1e6c57e8ae90e8a25a44e58871155e023203fcad1083614c4505884116d22bf46868669064621e43cd80cd0fa222e418c83c7152e1cd45ae892280f713642ae8d451912151c05b8ec70392237c46e8e890ada39a47118ad306862b447058a0b16d2106c686866911b621e43cd83af12d22ba4233874510e22abc0688ac711722db43e88c751782017c40088ed05e62c6c2ec869f01e901361bd81c915a6117c04082790aba083403d81e5116604141e7810315a228dc0358a65009a22e202cc0590bfe1f5c0074059841a0d0c276838100b22b4c0f286d708be02041da857300fe0d9c08181070fa622ca02cc1db0d322b4c1c081e50dae07a422f808104f20d0c02c84d9020e0da4121824d0e5a092c08b804706ba040c2b94117810213641b583b30d322a0c1c0827915a629cc08b8163017a275418d85ef0e2a099a08bc51d035e1f3c24e4059950607a4569804114e60ccc02c83370a3a06bc12e825b10fa1a041278a34820f020456984d906e60da41678761119101361e3804c81eb1a1435440d19d8e3b5448040cd9d121cfc7058e23003a151c2ae8d4515a22da468683230f3625a44e58871155e19a443c8ec71cd215b400c85c508362bf457487451082282c569804108be020413c808d811a29cc17d80cd1082282c7058e8915a61a0c320863312b61bb41e3897f0ff60fa404e8b42819b013c2f7839f100a3b5204ecb5d05c6248a046c01903a223d4319405788be020413c855d03b60a5402b8229044e08941068a67095e13640e180d0810f2a0c569899b148a271403dc08104f2157410681e303ca0a3a039c55d010209e410a820b03d22a0c4e24057898e05a2029c05300ae03d2016c7cf0f8a0b0200bc07b042a025c0338734801f2a0c27f86e4800f01cc0038aa515ad001e56b8e0b162615746a2800b1b06106c0df8acf0d92073c67c8d211a3e075444e88e315a20bdc13c807317ae2f6454c8a9f15aa05ac0438e5901020a24003899b002e003c58d802d001e001c4cd8ad504f2078c31883ed013a021476380cc805b20bc36b85ef14721b3c55b810700e62b540038017133606fc5678a9f153217bc0468a5912de00b2083c1e903b6244429d808d1d8e10746ac804b0f9e17fc5148a5911b61a74306802d0f3614ac3b783871d1217ec48487fb115e041c5a985d705c628540bb87d9041624f44ea824b085a02f41c54107837e2b3c31d8ad11daa0d14467400f80e62b540038017133606fc5678a991a42347c37986f915a6003c08385ef0b6229640464107810e39646c1855d1a8a2c4c17b8ad115a606fc56786c919f2038c46d879b0ea2382c71089691d12002c20d86930f0620ec003899b00e62b540b58a9f1532348468f86f311c62f6400786cf105e17bc76381db011a356452c869d10f213d45ae851311da055a00bc073022e0142003c073010e06fc56786c915aa39640b58a9f1532382c589855d1a8a002c6c1841b19f20f946908d1f0de61be444e88e315a20bdc5ec800715a63884349883b0f0626540ad8995000e01cc0438ad501022eac5eb8bd9002e014408380ff026602342ff84d906d1056e007882f0d9e17bc0ed8ec7011a356452c82190d3a031c43c85b109ea1e6c5ae851312d21d444768e8902af224c34f882109162abc3d088190d0904ce5688ad3107606fc56786c900e60fc4500400f837e2b3c3648ad5001e055a003c9951a3e06fc5678ad50b6605dc4348ec715a216ac0b5855d11c609e45ec80070dfa003c00b81e30e0a0564543808515ba1a043e78a83165e1d4c2c6815b0a55001e04081bf159e01cc56a816b11c609e42ae8bd9019a17fc5168a291302082c36b80070cfe2cbc2f78a34819b06fc567889d15a22f5c58d8073010e39643648ad502d6360c04680b50ba63a2406686510bde1b5c02840cd9c162c4c2ae8d450016106c17b8c890cd2236c3cd85fb037e2b3c3648cf913ba22745eb84711daa18ec4b489cb1206233c4768979150216ec15683f703d231d429588ef10cd021e04381bf159e1b2456a816b15a20dd422383db0d8e10fc56989190aae1bc2043c995026629845688953037e2b3c0398ad502d62eac0e78d211a3e075447182790aba))) (q (q (ReplayFast.packedGroup 6 0x262456b416b93162b5a0b4c89715ad058e23e8ad682b7191456b41578a122b5a099c46f15ad046e2bf8ad6822f169456b41078a022b5a082c4ff15ad040646e8ad681eb267456b40d191be2b5a066ca3d15ad032e5168ad681871c7456b40a58e3e2b5a04ec8c715ad02664ca8ad6812b297456b408d933e2b5a043ca9f15ad021654c8ad680ff2a9432e40638b1a018c3ab407b8f8a164c3ab407584f201d405c80ea80ef02ac384407391a6112c59b4071815601c2033c0270ac1018e15f82d080b3141456b405795a61154359404d850617cc511400f8032007c0108062801b008c006883b15a1003600680b90176003c1c0835d03922eac01185d31236237c541812900aa040c147400f91a609e42ae8343001e076c56e823900ae2b52007cad509da356402c821b0046003405a897d1756174c4a1854d1432179463a88c712361b540268ec711be234c46e8e8906862b440078acb00ce2d7402f86b71a1a149c67c4067801a02d464485470aba351405b87630daa382c20d8d591596031c3cd85fb0f2e13b40268ec7118e234c5d589950361003e54186d5017202ec05a8081001e07a40f188b30dae117c2b98103138a257a007cc890a8e15746a280b70ec6382c20d8ad108be356463a856d1cd2020413c8e59000e2b7410680850236019c4028ab906ba1b5c3e382df059220041ad88910dd60df445088db10f22a5c3cd8b5d0bf6024457488710e8a2abc007887b1a1a0f6437086870c521a14470400f9306003c1b9406784f21574040820d1912151c6a280b70ec6382c20d8d5918ea2a0c2b68e591daa26542ec89c5099611c41be88db0d4a1e6c2fd80671912151c6a280b70ec6106c46d879b0bf615b472c800710f6125c68686e680cf33e42e8849680b3008c27688df11ba18241a188c71756008c00680b50ba6246c4be89430a9a28642f28279006e2a9c04080e915aa2a0c0268ad10cc6218458387e10fbe0dac5868bc1000a0b244e2846b125e29142dc400d91be2eac13c802306860164006801503ca01dc042897d150604a42e6854d005a211a02ccbab00b2291451986cb07cd01665d5855d010209e402c81e3041a2a0c4e2405997561574040827900ce016456a828f02060eaa033c20d1506271202ccad115062b5436b845f11ba2eac463808104f2008c2ae8343051e28544cd8bbd0ed6082c51b806b14ca0e7402c83eb07550166568883b150609e426583fb00ce000c47d885b00b1019e5be8373036628d433e87d480b32a0c27c858d020101362ae8279091a079413c855d010204d435640239756234c5688ad300ce078c56a81e5009a2a0c4638279010207a44e481db00b206cc6c18acb0046007c22f88df11ba3a242ae8e5900f617fc10580b1015a092477080731d8e382c03f855d1a8a35641b88a8315a6117c2b68e691c46001c3e7829b15d61d64644858d0da2151c43a80b7018e1e6c1fc83af15d21d144b489cb10e22abc4a88d0d03ae21e45ae88ed0d3e1a143c7880880ff1ee40da804b12a101ee0338a8303d22654372407388be2afc3f18bbf008e1f3c4c581ae80cf01640268ad303662a0c46f855d010209e46a28add041a032411c85ff19123564094806710f2382c02688c715a606cc6c18acb0aba09e456e82391ab235140648c890a8e02dc063879b091a3b1c72c85c507f20ebc46f8a83010208342ff8129095e091c120805916ba2b440d980c90f2e157404082790ada2da44208d0d15260a742a980c280cf19a46868b6915a1016602688c715a606cc6c18a8315962b5446f855d010209e46a28e59068633e43588bbb07ca382c76387971ab202dc2e280c708361e6c1d780671d1209e43588ec71cd215b456981b31b06382c67c83e50aba2eec6ac85c508362b2c6a280b7018e1e6c1d78ae90e8a388c4b481b70f5200cc541808103d2078c0f283ab0dae0b740548c8906fe21e42338871155e2714105805901a1019e1068085019204a4644837f138a21e45228b5d03610166120808104f215740568a8313922ae459584c5132a0bbc5a5404d8aba020413c807f009a33e41f2855d1a8a02dc3b188c715aa382c46f88dd1d1209e45698e59068601cc463898309b20a24569845f01020d0c0f181e503fa0eac36b836b05ba0b3c08383b3151e090c0338059066101ce246808500e6004c4de880508363b544ca807b134225cc6ac86cb018e03243cd8c89075e0dfc43c8b5d12b901ce13c855d01020834255808513061364569800f00e60a4432c407395a6260c1b982d904f21574040820d0956021426c828908be01cc58583910726166c5468129010e0bec33682c90cc2266c05286cb13aa1a2a043cd5904f215743cb8257091a3b1c0428cf907ca351405b87631c163a242b68e691cb20dec1ae86430b9a32241bf88db090a2bf45748745010e265436540878aba351467c835d0c8632241bf887907ca02dc46d85ef005a09e42468ec71c16260c7448e231cb2001c6c1879b12d2119c4388aaf0f261a5c1b2834d0cca1e3c342869f11da2d7431c85d10d3a277463a88831a1901fe10a820b03d22a0c4e2407b8bb2265476a82790aba020410684ab010a260c26c828904ae0dcc16c807b00e62c2c1c8839307c21b2c064809501321354267829d01ad01ee2ae8279091a3b1c6a28cf907ca02dc1448e590342) (ReplayFast.packedGroup 6 0x246c07d4019868e396456a8ad1032a15b42ae8d4519f20f9405b86c51c1632241bf88db090a39a43e28283159606cc0a185f3028206dc5698e2116722c1c4be869310761e0c574801911121d445ac887904ce356200cce8915a60e14568833508ae22042f1854f1109003e1a38e5915aa2b440ca856d0aba351467c83e5016e1b147058c8906fe236c2428e69037e0a0c74485a1112200ac1d987d112362b4c711845f001e388c56983b511220d1c72c84eb0482168443181010aba351467c83e5016e1b147058c8906fe236c2428ad515a206543e281bf1d12037407285c11d8e00644d0823b1ab221e45ac85fb015e04f46868827074619e40e5800c8033157456a85c11d8e2b4c22f8e2311220d1c72c84eb04821684431810115a206542b68d4519f20f9405b86c51c1632241bf88db090a39a40df8e8906e6095c57e81bb00c22ba40a4874506a234341348a4d027a3564371826f12d2272c4388aaf06c61a1434f88ed064e0a744b1400f98ea11a41d0826f0bf625a4574803b13420064705855d1a8a33e41f280b70d8a32241bf88db090a224423483a104de17ec56a845f068e39642d08ad1032a0904275814f10c61f140df82831d1200340a38ec7015e019408c804107ae0b9c6ac829103b6003a020c56f15ad00ee1b987e704ae010476389cb0e8a21c4557833506c60b8c342869f11da1a8c36a89a514e61bfc5a1402b8b422b54568808100560204141803b0b420904040804f07360e4c06d404f95aa2b440c98ad308be0bec1418373037601040a48a7306a2014c12f8a4c807700ec1a385a1048213ac040839b01f500ee1b98067009d00ae015837b17860c3c26c81bb0292016c0c9835115a6117c526825f0075016e040895480572b5456883470b420904275814f01020a0c08f886302021f1401583470b4209042758081073603ea015c373009a1f7c00181bb167211240a4813b06ba0aa404c80fb12be0e641ca880103a21fb42c6802b03260d445088ad304d20cea015c035000615741418241050219c402d844f0c3e00ac368875c87af168456a8ed5158e12e4262841f018a1872057ce690ada2ba43a28969047635641cd89a101021b84189877111da21c455783630d0a1a7c58d82eb0b362124057435189d609042d088630202209c1a883a31786161a173c3e5016e0dfc46d887916b225a4734856d0d8a12142fd8ae90e8a170c3b88871155e0b9a070c5a101c10f3e44a8603105220821e6c70b05c10f2e02285e680e701cc56b413d827a2b5a1ddc95115ad0a5e14b8ad6876f246456b43ad8e1a2b5a1d4c91715ad0e964858ad6834b069456b43a387762b5a1cfc6ab15ad035606a8ad68727265456b414d829a2b5a1c7c62315ad0e2e5d58ad6870f0f5c56b4383850217b2199c42906650ca6569896306520762170c2e10661003e2ff800e85cf2de431d82e686671c84199437190961ec4465825486df282c27d436d9a8a21e418986a31ada35bc5ec88e3165d0da617d805086cf19ec233404d8fbe01321b2c4d90a3e1a7416c8545135218941e3848685d339a422a845b05d20e8c44343638f1e205427b825486bf1e7433240eb804a03aa12dc547016e236c06383c106f907be6a281ef04b623b4460862e86b704ac0978b4286ab35646858acf0a82031c3c381d6869f076c4c3434d90ea272a1a2c0910f210cee1b0871709e50cd67638aaf09160ba676a8ec70bb20ba2199ce6d0ced06b6120824303590b9e3d682e6866339642b68790865b001c370858b08e90c9e43c8312863b09e409a41d1882a0742107c33700c108361e385cf128500ae107820d0056216a035c06b04150c563e8895b1035047646b81e9023a218a189c475000e1b82187c24101b5011e023840e8613011c020880306b9017602e802d0d210c0625984e085df19d44fc8655120906ee14181bb0f450ba63d688b504a90b9e332825480e301c41b342db84f2264a00ac0b9002a0e3a12ec1e30aba0972009c0131281095612a869685ab08d444c8ad685a3251456b42c98d422b5a163c7a50dcd0afe34d8574814f029c56a4129848204a456b42bb8aba265a037c5ef00dd0ac62ae8970855b09e44194131810204c456b42a9938a2b5a014c1db005100e64cc8038854f1c4456b425b8aca096a148c53515ad06b612081ac850b1684391403b85fa00ea09ac55d026909ee2ae87f884ef157454e42738aba29d2137c55d064d099e2ae8bba84c3236c2aa865684bb09dc475425b9a162b3c1ec849a84ab0d341b242539a1a157429e42519a1a15746a282f680ff01fc56b424b93922b5a006c00d15ad008e0118ad6836706cc56b4243939a2b5a05fc0bf15ad09065418ad68473256456b42358c322b5a0efc1df15ad087611a8ad6813f027c56b408b81162b5a10dc66f15ad086625a8ad681c7038c56b421588962b5a104c81115ad080e4068ad683f30ff456b41f58d062b5a0f3c59d15ad07762478ad683ab0f7456b41d18a462b5a02ac05515ad035e06b8ad6827304e456b41cf88462b5a0e5c5ad15ad070e59f8ad68363128c56b41af974e2b5a0d1c76b15ad024e0498ad6833b079c56b41998ace2b5a0cbcb0d15ad06565928ad68327158c56b418b96222b5a0c3c69915ad05fe56c8ad682fb28ac56b417b94762b5a0baca7915ad05c62738ad682db)) (q (ReplayFast.packedGroup 6 0x3c56784eb0aba020413c827303b62b445698ad507c2133409f84c704222bcc06a809b046e17b41448035039a29c201dc4db0e520f0c1de81cf01aa0dcc1448035039a29c422185ed164203cc15a402b89d602645688ad3001e2b3c2d082410366074c33f86cb050a0404040882704f2009c01582d914b612844d789ad135614940d8818b0c82169c37a80ec80572b4c275800f159e168404c8241004e09e40408b150366052c04983c515aa0e3c1c8816509b200fc0858b4305260a7c19b893900a5006603f8018805318bc26887b30922124c1af82548033168456a803b001e2b3c2e780810b422b542ae869b04f22b445b480290fa2246c08b8ad300b22afc09a8079007a090456787c903ca00640348461005608b201ec48d0292003c56785a1023606c41d34029801e2b3c5688b690b420204014851b068600f40f481db0fd6046c1d3403d92c2157413c8415091900ee1ba8ad1050612c40408067056204d413d82d50fc62b4a01cc187170900ae08d83d280532d1c040800f159e157413c84b10052019c0f3807080532b440078acf0b4209e404081e90b6a019c2a181b30439006645982fd086d003e00784eb04822b442d0886301a2006438a85a6803313ac12085a105522b4400780290b06012c27582410b42218c0688101103e173c4bb853106f62b541a3801915a606cc22f806704f204e43e28343141602042a187d11286083418c860b063622cc13b885b0eba2bac5b040298b42003c275824110c61c545c240198032003c27580670482168443180d10202207c2e7827902721f141a18ad11416020441d883d123625f40ef8bc3170a03bc5de819d0c360c0200ccad1001e13ac12085a110c60344080881f00722e142c1804b02fa0a6c2ae82790b4e0d1c1548343010204e406a861100ce2eb439c8542801f173c1a384eb04821684154800f003206ec09d8ad50b422b440408043005600f40148ad10102010c11c402995a6117c489831b0c860d7200cc041005200ec040800f15a2006411c8ad080332b4c0d984d906e602245b2824d0031010e3e88b9e8083003c014803b00822b5456880b312260c5411c8ad2808313ac12085a110c60d0c2ae808105062b445348a3700ee040c459403b8aba00ec2d0899b0d962644275824110c60d0c040800f15aa0a0c568839703462be4167813105122004095802b07661ccc58583910b36023c1ae89fd008600cc2198435038a062402185a113361b2c275824110c62b54568883b128625ec568883b012a0a0c120837b016627f45c28435062208f43ec89ab026611943bb403b814213c2014cad5001e264427582410b42218c1a180290ada39a42ae80811cb2351467c83e5016e1b141418e891c162b44020839703462be4167836b0512200409583b30e66012409d803b02761ccc0b782a507920e4421f808f012605dc261835c807700ac58583911ab2166c047835d14720dec4fe804300662b4c0d682ff01c602544a188db10f225ec242877d00760bfc1208ad1167210c4436872480772ba40c481bd15ee076425c803a809313ac12085a110c60d0c4c887330aba020456a828315a22c241058167009a06e457b844f00120f241c88bd3095a166c04c82f505161b2c5978111012a1d6c18887bb009213d4569404d8506063c0c68b071672144438082ff0151010627582410b42218c1a1855d0102003c56a82830082003c086823b16ca025c126808100322b42020c373009a092c0a080ad088611240e08b090416026432982470d9611744ef8939032d00ee5ac8807066900ae1e286fa8053157404082830d622c7c2238147096220c427284d904fe0ed41d984a914ca113c203843e80331f1427582410b4201ec30987590d9a2b0c33e810114d222e2007c4eb0482168400780d110c5003e27582410b420d1c0a78019001e1dfc56a8ad1032a39a42b683471cb200642ae8d4519f20f9405b86c51c1632241bf88db090a003c010802b15fa2ba456982d91c46168412084eb029e0e5c14481f701021f140df8e891d8e1d14014803b008200640078ad515a20e5c0158ad305b200a427582410b42218c080814f010200340a482a90132167c0d18a690b4e16a4097820d006e2d0c0cf872e808334344ee826f12d2272c4388aaf066a0d8c342869f11da0aa407d82cf07660eac13b8125065a0c9c4248d6f0c9e11c4122808318ea039c0de8af7017a21f4229403b95aa117c2ae83470b422b440ca824109d6053c1448863010233e4644837f0506351443c8d590466026c58583c3001a01b414a827302762bdc1c981b5177a0c22014cad1032a2b4c16c855d0b420904275814f072e33e4644837f1a8a00ec43c8d5916160f1c014403b9c462b4c0fb801d00320d1c72c85a115a2065412084eb029e15b42ae8d4519f20f9405b8c8906fe236c73487c5037e382c01d8889139625a45ac85f1040e27742388d0d07420d9463a403b95aa2ce456881951cd215b41a38e59003215746a28cf907ca02dc3628e0b19120dfc46d848500422bf45748e891d8e1d1456982d908be168412084eb029e0e5c3cb800510c602043e28aaf0f2609543328b79055202640d18a690d9620040978111012a00340e8845113f227cc36f832500760f1c344848680770314445859680570d1c2d0824109d6006400783970102) (ReplayFast.packedGroup 6 0x1d444388aaf06c61a140608b5d058e35b456580b5019207f42a140598292013c5688009141602041a180591ada081404c8401152e068c57c847880b3003c13c80590a2e322202cc0091d8e3a240878e69013a39642b6800f1b06382c0278ad116d2094c20d82511ab2031c3cd85fb15d21d1468685cd00222b542ae838b06863514334887916ba02444388aaf066a0d8c34280c10302050409d80590132282c12b8b1b00de2f244fa40598d3e23b47118193123601d455c87c08023003c05d827904ca0024027837b170a061c12982511a1a02742ae8ec7021e15b472c8e69001e360c7448d45000e35645688e0b083601640fd8d6d018e1e6c2fd8ae90e8a00445698751040621c40eb8aaf10f22d74060868506c501661bd801e80232b5400883aa803f3a2404e810f1cb200340078d830012013c5c2818704a2001c6868ad10046080c0eb85410f361d444388aaf1d8e39a42b682531c16106c3498e210f062ba43a28d590aba351443c883b1416197c120838b01a20404082803d178602041a1840106c61a140608b5d040e230c54b83f309662be41b740098aba020413c824109622b4402c838516f60514055800d004607a441d805b009600241bd891d170a12f433e8967096500262ae8343013a2b4402c8145004620ec2588279010202ac0f480a3015a0704272801b095202c40b98b7b15aa007c13e824111660b2c31e8961146e110404c83b3127212ec4e7887d0012044404a862d0f7213d43df816a80b709e42ae809d010201640a284b10686139400d84a9014602c4056817301562b5413e805b0aba12c413c808100b202ac0f48b7b04820dec5c2867d0eaa2dbc3ac405b91660b2c31e896108820ecc4e7887d036901660a3809d0686008c2ae84b104f22b442728ad5088e064426c837314ca282436980bb0066064c076404f813a2b542ae8081068609e402781470962139409a827b02861b3c105850f0559013e763855d1a8a33e41f280b7013a043c2b68e591cd2003c6c18e891ab212fc644837f0a8221e43cd805915a222f40078d830aba351467c83e5016e027425f8c8906fe15043cd8555021e15b472c8e691d12382c2fd8ae9009e016c5068a150bae259443f833480b7013c5c8810f1cd2027472c856d001e360c2ae8d4519f20f9405b84bf19120dfc2aa85410f36382c2fd8ae9027605246ac887900263a241a1805b0bde160419a840110e21d4404887c116ba040c6b68a97040a085a02dc10f1cd2027472c856d001e360c2ae8d4519f20f9405b8ad5097e32241bf85550a821e6c2fd8ae91ab221e4144808107163a241a18241131a0f9c47f8483040207ec372829d02c235b41df880103a22d740cb8091076624e443880f909720cd202cc00d00461d7c3a88ad115d221c40c98745155e31d42e880c10d0a0d8a029c6850855013e7638e89021e39a404e8e590ada003c6c1855d1a8a33e41f280b715aa12fc644837f0aaa15043cd8e0b0bf62ba43a2813b1ab221e400986d715a61d440c9887118ea2abc2e880c10d0a0d8a026c73d0da20172024c0c10d09010e34383c1081501062ec8028807b2f0c5de403b83c2152c1d6402b84f2020432182cb0575009e56983c51572115417187cb06360c8436b88b3026e23d200cc58f15a1005655c85eb0bdd003e2d0800f09d60054120886301a2040400c81c909ad006627585a10032090443180d1001e2b3c08088270aba02041a182790f8600540948243170a17fc15f819d0b0e19e40a489b30eb20adc21087bd09a62c1c568883b060100662ae84eb001e2b3c2d0824110c603440808827003213ac2d0824110c603440078101002a072426b401984862e141208587177a2f3a00acad30366382c0078acf0b4200ac2ae8d4509d6001c01d8d590032090443181011912342c06880150b42003c685802b159e13ac00385cf0aba351401d8c890cd2356443c80190482218c068810100822b4c56a8e89132239a41a38e59029e15b438788db0102171c5688e231d8e007401081f705b20e5c3cb8e0b090a2bf45748745004e168412084eb0551009e57c836b07660ed401e896908aa272c43888cf155e0d8c06a815b0d0a33e42cd89350d3e277456384c507ae23b406281a106520c9a00ac891027a1b847638ad31d120d1c72c856d132239a433485c70e1e236c43c804107f20ebc5748745029e02043e4802715a2388c4b4877110e22abc19a836305c61a14021801913223a240158ec7068e39642b68e6915d21d144388aaf06c61a1419a8d5909d616841208863020232240078d0b01a204f40a786691c462b4c5678ad50a66147c34f878d11da0db40ad89bd0b3600540534043862623b434f83390e7e095c58d84d9015e0bac49a8119098a12e449c80fa80833224334870f11b617c45ac8769027900ee2d0855d09d609e40ed8241068e2644431834300760aa401f403b801e2b3c27589910482076c2ae808104f22b4c3e48041000600ec27585a104820aa201dc211047e089c33f80990076053447340418482168427581db0aba09e41548af2807f02041088217044e08a40d5403d80321e5c01e800f1a1600ac64486690b8e1c3c2d0855d1a8a236c1fc83af09d6388c7638ed50afa396470589d3119d00f60ca8ad0807716840078acf010209e41398ad115a62b5401d80990b42)))) (q (q (ReplayFast.packedGroup 6 0x21e42fd834506da2d74104802719f100ae2ae8d450d8a106c0048e2315fa2ba43c88e69139625244964027816a09e410388c30d3a0a342598537022a149400c401b87ca02dc0078d830bf62bf43cd80e311b500465a883eb0669003605a829f0a75002656880090aba351468582f7001e360c008879b001a236a008c55d013a020456a834304f200e402d801109620ac457a83750056051c0d7803500d60dca008c10f1cd2027472c856d001e360c2ae8d450012342c0058779068600e402d8e0b0bf62ba45688ad519f200444388acf01020e2c0688e8904f2090402e8ad3078a006c1438c7512b616dc3e6833505c6013402d810f00ba2b4c1e28343013a3a240808009002221c456a855d00722b447348e590ada003c6c18d451a16002c3bc8e0b0bf62ba419a8b5f19f2006c1438c7512b6244c32180b504f224cc307804f03d20414136852f0212009c00c404f8012055c567404d91622db406280c30cf200f402b89bf063d006e02d810f00ba2b4c1e28e231d8e027400888711d122abc7348e590ada003c6c1855d1a8a0024685800b0ef20d0c01c8e0b0bf62ba424c80b5000e33e41f281d715aa2b3c1c58d590dc20db402688ed05ba0bec02c808b0036013c12b80570d3e014a02ecec7013a043c00888711d122abc7348e590ada003c6c1855d1a8a0024685800b0ef200e402d8e0b0bf62ba424c8ad1000e33e41f281d7159e35641048363066a1b841b68685018218a41e282e30d0e00245678a1d0cfe2b2c1a1810f00b62b4405a810104f21f342a8819312fa0a8419f88b70d3a1cd418f82230b360abc310405b9ab215746a280070012342c01c8cf907ca075c04e810f159e39640078d831d1232244ee86e106da2b4402d868500ba064c63a80431c1618a202ec10f1d12027402d86850aba00e40048acf000e342c67c83e503ae35640078d83191227741b68d450dc23964711862f0d0e14cc4b5869e80b7027401c834300b601747638009021e00444388e89155e39a472c856d1a1600b4574849906c5017605d8ad509622bd436980ce80b70024567803915a20274087801110e23a245578e691cb215b46858d590aba35140038cf907ca075c0168ae90932003c6c18c8913ba0db43708ad5010209e402d819318ea010c70586290d0a0d8c76385d9096204d41ba827b00521f8c294405b80122b3c01c809d021e00444388e89155e39a472c856d1a1635642ae8d45000e33e41f281d7005a2ba424c800f1b0632244ee836d0dc22b541a18ad31c46382c4768059009a2afc763804f0e7e1a7c3428362809b388c47680590036003c02681e308e5013671188ed15aa396402685c11d8e013c39f869f0d0a0d8a00dcad5010209e400d82b11d8e013a02cce5903ee1a7c34283630efe3b1a027ce59001e360c28f86870c521a141b1404d806600d4037837280730024567801f15a100b60078d830aba35140058779075d008e0c98c75058d007e5b480388023027472c8e0b01222b440048d0b159e15740078d83071604046a28d59001a21e41b68b5d0a66272c4b48e23041233e40c383a4801b00246858acf000e075c1f28cf916d2061c5c240098046007c0a080091d8e3a240878e69013a39642b6800f1b06382c027800d170a061c129841b04a2343464486690a821e6c2fd8ae90e8a35642ae8d4510f209041c580d10202041401e8343009a00247638e89021e39a404e8e590ada003c6c18e0b009e00345c2818704a6106c1288d0d191219a42a0879b0bf62ba43a2838b01a2090408081050aba00f4568801101020d0c6a280071ab2064c63a805f012221c4557805b005a3a2404e810f001e360c004804f001a2e140c382511a1a322433485410f36382c72c8d5915a2064c63a805f012221c45578ec71cd215b4129841b0bf62ba43a282410716034408081050aba00f41a18d45000e0b3c44883d90dc20162016c55d003e07ec5688193107600345c2838104820e2c068809d0202041401e804f14160044040834304f217bc016835d00e20e1c3e8859b0eae0bac3ba84b3088a23ea02dcd6d04ee22cc167889107b21b8434386290d0a0d8a026ce2312d2119c4388aaf00b63a240278009001a2e140878e69013a39642b6800f1b06382c0c382530836094468686690a821e6c2fd8ae91ab215746a2887915a6388c4b4846710e20cd456a845f003e0e04120838b01a20404082803d15a200441a185b712b605e40c1818100ba200443282ff12662e94026804f15a62b5422f801f07d6060c21e404d957222cc2f7802d009a0e1a02ecad5051202040078a6512be0b7c1ca839909b2037406c82c1041e21f202dcc7500be23b402d8891059e00345c28381013a00440048ec71cb2043c744807d04ae1a7c342836280b73a2404e810f1ab215746a28009009e2e140c38d0d0cd221e472c800f1b06382c12885410f3625a42338871155e3b1c734856d04a6106c2fd8ae90e8a0f640f7868506c501660278009170a197c0688bc315a2282c7058ec7013a39640078d83021e3a242008363152e203a00fc00d003d008e00782790a2d00367058ad100123b1c027809d0aba0204087856d1cb239a40078d8307163a241a18d4504f2001c6ac8b690b9a343412882530836016400680231c42064c3498203123631d43c181d715d2150443c87450f36) (q (ReplayFast.packedGroup 6 0x35140028c891ab22b445678b690072041431a8c751632054434386291042342c0f88547016e15043cd802d06623a245578499030e02942d38021010a021c3e68009048220d441585d90cfe048c7348e230ada20743b986d9005101160028acf0f9a00845688a0b007207a406680cb16d2041400087f3009605ec0c380a50b4e003c6c1855d1a8a32242a380b703e215043cd8e0b006e17d4685802d1cb2008c198804480970204007827905e604d448640398aba2b3c0c38ad1141602045b487cd001209e4120803901ea1fcc37485ff009621bc33986670416051c4e1404b800a012c2c68ad1159e382c5b480211cb2008c685855d1a8a32240f8800f1b06151c05b85410f3600b41988187006e17d401c817b107e1f34022c009008a3b544f1876d13c213741bc404b959e1f34083404595a21fcc07a883f1416382c7448009060e011456887f301ea20fc0f5800501a60de423689310515011646688ed1c46129c39b403982360d8201bcacf030e2b445058021000a2da46ac855d1a8a32240f888790f9a342c0078d830012001c5ae82c718ea18d429c895b0b6e04141b085930a42220c2ef83f30a5a24dc18c40239c162b440078d830aba35140028c890a8e02dc0f885410f36356443c8d0b000e00bc011809080432b445678b69001200840f480c3014a04142d380010e6223a44ad803680432b445678b69004100de040800904f209045e182c9030204ec32440318aba35146ac80051912096c7118ad3005e1e6c1be896915422c641a6402f9c4615746a280051912151c05b8d5910f215041b3402b8c561c92013c00904821e0437440258012090447c4005816a001401285ff00121e545804025800a17fc004824101321ba2002c00f0aba00140128279010202ac05681e90162028c0028acf016a050447f817304920a5a002c0050012090401381e911f1009e00782c4804b02d414d853a8043002408d8502803b2ad40048aa303d602fa00dc00904822ad4283808d0dd1002e56a8009048206640288862800b2b5405a8279000a1284568864300b2002c2f3801d0dae009400d80ec803b02d4007800b0a760b6c0f484bf159e01642f3800500620dcc5b2824d052d002e321805915aa00142508ad10012090401082ff0dae009c07f800b003a218a013c64300b22b5436b80b5001e09e455b8025003603b2010c02115aa0144007800902422392010c0b500b2003c25f8acf000a2adc16d853b006207a41b98b65049a0a5a00ec00f03d22392005c0b50f2a02d413c80810a4a008405a80011cb2003c6c1855d097e342c6a28d5915a6080c191879b0ea2001c0eb88791d1209e4040852501da002c00e8e6880172b4c349800f1b06382c2ae8d451a16002c20d8e210f062b4c0078d830ada2b5472c80090482026437485ff14ca0e741fd8a9716ba03042068ec715ea26e44da863e8043021c042800f097e00dc5698acf0426229411e88a30012090404c816b0dd21efc0888ae2803b021c042800f097e2b3c05a800904f2090459185db0b7a006433c88168037064c569400d820a218a002c03900b2008456a80b5001e360c705855d1a8a0574685800b08360bdc56786430ada00145688e5904f2001c6ac8e8900363a2401c8059003a1e5c56a80b5001e360c705855d1a8a0574685800b08360bdc5678087010a001456880811cb200241208d59004e02d401c815d159e003c1cb880b05b6003429d81e900560a4c166855d0962020456a800904f209044cd840907fe2e241ea820b1362295c33f829705ca15e412782f915a60cbc49c402b816a2b540078643072e15742588a6b0a760a4c01c82db03d2003413c8081026a179c40583b302ba2b3c0158ad5007202d400782db03d2057456782790e36008400e82410762287404c867f0a920c5a015cad30dae01142d9802f082623cc14b824f01bd009e763804d0f36012c2fd82031076009c155802b10f21d145ae809100ae013c22a82d9078a02d441d8643001209e412086d702be07a405386fd008a266c19588ab005e1ba4454803700aa1f4400c404f8182208455787a1013219fc0ee8a1d0a921a1410d851905de0de44ba8819120a27cc110404b9d8e39640fb8e0b1c462b5405a800f1b062b4400e80050aba00e40ae8085010e01343cd8969139615b40108d451a16002c20d8afd0f161d1456982d9078a2b3c0c383970c8609e40af800d0a761c6c0f182930dae013c02d83b5127212ac025812f14ca0cf42f3860106f6014c174404b95a61b5c1e28acf16860b4c02584611085016e56983c5072e020402d84af02261dea02dcad3078a0e5c56a895f06d60f2c1ad401b99f206641f2801b0e360d540eb879b00ba016c1cb8ad5096229ac19e86ce80b72b4c3a88ec704121e443a2836d00b501761b48a3880b709040608821155e1e8433f8a1d0d0a0adc177849e80b3003c0f182da80af396476a89b7119d014e2d1867f02e1013e569844d08b101362ae8d451a160bdc5678d5911b6031c0f9869d07d20e3463a403980122b441208863018602942d388e915a200240908ad5007200241208863018604840ee8b010c9a070c098837b0bcd00e656989131602070c2f381308057003c6c18e0b0aba3514362841b1a162b3c2b681f7000a008400e8ad1010239640038d590056080c1aa81d70f36) (ReplayFast.packedGroup 6 0x12ac2ff8085010e3b1c00a800f1b063a24002800904f209046ac8ed50132176437481e90186029406b82710b4e0a742a980251cb2009c19888cf066a11ec2d1882118ea00ec34f8d0d00be382c47640279c46003c6c180051912151c6ac85c50f06382c20d40258132388c005800f1b063a242ae8d45000a32242a380b71ab2171400487ff03aa22fc4d18e6910e225bc19a8a7f018e1e6c1fc83af0eca382c4b44021802a117c00780bb05fa0f9c013401d801200742ff8b00803b3a24008801d000e35640028c890a8e17142ae8d45005631d412d800f1b061e6c1fc800900161b344be83af0662090443180c3014a169c52f8ad302ea21c41e381210102005413c80ab066a0b8c5e284d906d626041a08ad30dae011c2f3401181020c7400a800b001e002400986ad15a620b40c983ef0fa225840078279080e0b2c2088439156e17bc075400781020054007802115a6001c009831d0d59001e0108ad3004600a40128c750056021404383b90042388c5698015001e360c2ae8d45000a32242a380b70012001c1208d5906d2382c1d58ab7150e09c41c081c30276097414e8289100a217c04c86e9014a169c01680050012002c4ad85a7128e25bc04c802b010a021c644855d1a8a35643ff84e303aa33e4008402d9cb2272c017896903ae0dfc3cd8d0d19f2031c1fb83e90e0500a60128c75005600845698023004a31d40108e2315a60054005800f1b0615746a280051912151c05b8009000e09046ac8087010a0da470583ab156e269c0e1802912d21e6c04c88db018e1ba40eb837f1ade230c3578d0d19f21d0c1788a0b1106054a015c95b001600241208863034a045c08240258042388c569800f1b060014644855d1a8a356412d879b004a289c3838e59003a008c014c015001e157413c828906d2382c1d58a8711da09c414e81c70e1500960108ad30046005c67c8a0b002a003c6c18d59000a017c686818716d20084569811b06c2169c0008e0b07562adc01881c31cb20ea435a834a8047005405d80330fe900862ae800b001e360c0028c89001235146ac882d0326396463a825b0f361d44002819318ea00540078d831ab2008402f87af003500860078d830aba35146ac80051912064c63a825b0f3600240058693105a39644e58e0b0be9006e004800b000a25f436683ef0fa2064c63a8081002a003c6c18d5900be34342a8842f002e33e41b4895507760eac55b813b100a086200bc00f1b060014644855d1a8a356435b85d08017003c2e9827900160992008ca7f05a1002e2e685c9001207a4281801700223434498893d010a021c0f4801b15aa07940f185d30dae002c00a83ab15a9006e0078d831ab200142db8c75002a017c7058ad11c4209e407e85d3160617342e4800904822f0c00d86e91cb203040108ec70c5a08f43ac8aeb0b1a28c2010ce89001e360c2ae8d451ab2001464485b718ea096c3cd801500be17d434988ed0e16208455785470b8a0fe417682e10932174c58183630d0a07e40b1867d1229005e00a8ad503ca078c56986d70756174c0054011802a09e40028ad501fa06a40f481e303ca005c56986d7004a396421d828f1ab232242a385c50aba35142db8c7504b6003c6c1879b07f20ebc49885c91d122b4470580310662004400a827901fa069c462401191660004008807310e1005e00a8279000a2b5407e819b03d2356464485470b8a15746a285b718ea096c0078d830f360fe42e685c91d12006c72c80170ba62c0c498893d010a021c0f48241030e24545688a0b0fe600aa00bccf90e961adc2e88ad11c163b1c1768693006e17d40488e6910e21d94557849906c61a140608369075500562ae808100522b4c0108ad5001209e400a811d096204d41b4827b0d9d0056568855d0102008c3ff8ab512a600a45698005191207c45678d59001e360c685802119f227741b68e0b008a23b46a28547016e15043cd85f5000e1b8456a802d1d12002413c82411d8e23e42ec811b013e17dc04c8a0503d2030c3ca85a7010a0da44868799017602e423b81ed0276268c2b68e6906a60f1c4b787b714fe1d14343830d056621c476a8aaf002a005c1b182570665007615388410039008e0148ad3000a32240f88acf0aba35640078d831a16008467c89dd06da382c02288ed1a8a151c05b85410f3617d400386e115a200b43e68e5900460cc401c82150076014a01ccad5001e360c7448871155e126401c85330d0e18a4342836306e23b1c4288ed480732b54744869f007100a60028c8903e22b3c2ae8d59001e360c685802119f227741b68e0b008a23b46a28547016e15043cd85f5000e1b84568802d0f9a3a24349842f03260f340148c751cb2010c1e7803708522abc24c8e690ada0102022c00f1b0615746a280051912151c05b81f10a821e6c7058acf1ab2342c0108cf913ba0db42fa80070dc22b54568802d0f9a3a247118e210c2e10bc0c98c75008612241e680291cb20f3c3148aaf093200dc01cc8cd0d0a3b541b188511d8d00de002855103f20eb2014c009046a0edc41687950b9a006a010cad100422b3c5b481870052041446a402995a205ec0108a0b107e192c1858acf16d207ac00d81e912a621ac07a80010ffe2ad402583790f9a090433f812305720af41cf40219cb2008c01b8e0b001e360c2ae80451186))) (q (q (ReplayFast.packedGroup 5 0x54003800f001a174c0bf824104f2076c0408017000202641208ad30fda296c00786f70f9a04041a181db0e9a04142a58615078e0e243454017855209dc10f826a802b000400786f7001a174c12080170f9a1fdc1bb88550e9e005400082790aed005600d8001001e005400b401b82da28741114017800209e42bb8ace802b1324000800f001a001c2e98ad50dee25f44a187cd06ee17942a8817f104a246c05c80bb00230004040827904ce0564338812c801b000400786f70482157404081db04f209b43f287cf043e2b3c10885ff001a034409485cd0022000400782790aba002c3f28acf0dee076c040826d043e08442ff800d01a204a42a585cd021e08bc1a1822b029208c43e7824114ce0d5c04c82a915a2172c3a689f713f2187c23585f901e100465698aa90e9a0aa2006c001001e15740ed8279010209b410f82110bfe2c02005c0010aba02040ed82790d72087c56a8001001e09e40408135000e076c13685d3017602e42f786c705961a34569891b01ee2582003c0010482003c003827903b60204068810115a22104082803d04ee087c135400980020a6455d400795a2210441f800584820032000cad515a2007400d8001000a2b4a000c01d00360004002c00f0026008c1b4898106b9000674480111d8e0024002800b105a001c0078d830aba35146ac8c89032631d412d879b0a8e17141fc80130036000417683310e8a396400b800f0012002c1f7801b003a020413c8021003a001400a800b0012021404383ef129e16640fc8025002a09e401340258b76044441d82410f9e2bac03185af02d20c0c3c28a1315c5008629d826b017622cc1828050802f21c4557804906c50006002819318ea002c004883b12fa243c0408015001e360c6ac801700be33e4686895513021f342a8842f06ba00041dd401b803a0044003855d01020054005800f1b0635640028c890a8e17140048d4504f217fc012897d107620b40c9890f1cb231d412d879b07f200a46ac80051912151c2e2855d1a8a00940c98c7504b6003c6c1879b07f20024005882d1cb217fc0088ec7000e005474482790482006c2ff8021002a003c0098ab9014e078c409401b9daa02640ee85d90dd207a406b8105134e0b0c00d82ed119d00a63cf8331005207e401385ba80533a247638745095e12ac2ff8009048221c4557833506c61a1401481e901321ba2014c01508ae31d400780130016360c00282791ab2057c13889a704c602ec14e8ab9087e030400b805f19f2343412c818506ee049c074402781ae0b0c0824025803a004400380250bfe2b4c0108015001e004c55c80a703c6204a012ce23095e) (ReplayFast.packedGroup 4 0x21142ad400780023964734856d001e360c2ae8d4504f2000c1a78d0b05ee0384644866911b61e6c2aa82ed15d22b5400380011cb2003c6c1855d1a8a09e4001834f1a160bdc0708c890cd2236c3cd8e0b0121001e438833509920042002c001001e09e4001834f159e076c07089d710e5000e0008007001e15740ed827904821bdc00685d302fe000c49f8349078e25fc4be8ad300120054000800b0482218c3a387490e9a087c112822709b6026458082e505c6296c4f28095135a11841ac872b0c3e2d34002401581320552005c0010482076c13c855d045202640aa40098002003c56782790aed000e000800f04f2000c2bb8ace8007000400a8ad30686001c56a800d0ba605fc05c80bb04f215740ed83d10102000c2648ab908aa208c0e780090016007c568400b95a2099c144815906ba1b5c16b860706e60f1c0e68035128607d439787d10705000e001801f15a1000e000800303fe002c2ec8ed5001e1bdc00a8e2315a6027472c8007001a174c0bf8e890aba35146448547016e3b1c6c18cf915a2099c1bf8b1b11b609843cd88cf1396382c4b440038002005c000809d0686001c00685d302fe157404081db04f2000c00d8001001e1bdc2a287cd000e00342e9824105521d3430f8615054609d44928018803702ac01f8af2802f)) (q (ReplayFast.packedGroup 2 0x3c0ed8006800b0004002855d03b609e40408b80800b001441d8ad0800f014448640058002003c13c81db04ca00141db8ad0800b0004001838b001e09e40ed8265140200141a78acf01c223bc4be89d7106e179463a8aa90b361f4405d8e890026001c000800f04f2000c1a78acf0aba03842a88c891b06) (ReplayFast.packedGroup 1 0x4007800515a62b540ed800305f6001c48640038006001e000800f04f2076c131855d0a19000e000800315aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000800000800000000404000004a010000820240020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000800000800000000404000004a010000820240020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000800000800000000404000004a010000820240020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 45, 53, 59, 76, 85, 87, 90, 114, 122, 159, 183, 219, 229, 231, 234] 0x4a00800000000800000800000000404000004a010000820240020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j16.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
