import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d21dac3b509250f762f88a9c87ab25244aa8ab6875f23bc1d743b9926624ac55b43b7838a23441d7c8f303e10eb62fa8a9c87570a3c0f443a58cee25fc32b43858dd62cec372438187760f545548a6106b90dce2678093035d0db657b873a86bb1f041a9c9df13310d46189831103d10d3e0db8aef03650d361e0897b1551071655388cd038a2342186c30f061a07a21a5c2df05ca07ba1a4cf1f1e5d09ee13d8d7c868f09ec6bd434584f635e219fc27b1aed0ce613d8d74846b08d464d4337846a3262197c235192d0cb611a8c94864708d4649423d847a3232190c23d19150c7e11e8c88863b08f4643431b847a3212120c24118e10c561208c6e8603090463642ff848231aa17ec24118d10bee0058c6085ef09cc60442f584e6301a179c27318090bb61398c02859f047c5f3425984b22f5a166c25917a9096e12d8bc884ef096c5e3423b977209dc11d8baa859709dc5d341439532050a12bc2570f8a2aa2164ca530b061cea078ca9f012a0e7c07842c785161102162c46b058319d437442bf8dde198c35d42858c6218cc55b428395521efc4ef899a85031efc4ef87f480cb01940f4427f83f215ec44e856e81eb03d454f427d9b1e3644137c26f154909ee6b880011ae509d6444888b156d00ae54f80f1005603da020c2b100820ae2138caa10d762c7c35c425197be2f8403fc58500fe2a9a120cc65041a319a11ecc810cf2320a11ccc9d193e08de34a8aa0846b323c10a8c908177170405d8aa2846731446278c2315ce3092071cc3901c230ea005c00b189630e461d8121001608fc1398c4b01c62fe46048c1b001609cc08f8c4b01c631346188c331846309460b8c0704f62fda090cc0d15ca303a071cc3b18722fbc56c8bf0801709f40718273181608fc5fe827117da09645ee8121046a08dc11c823d0466002c7968f2b16d9002e0058b7a846708cc5c4423d84822e4a11cc23d174108de11c8bb0846b08d45e0412184a22f3a071c273047e047c12c825b183e30846068c0f18122fe45fd8bef17e22fa45eb8bc901c608ec11b8ba917562e945cc8121172d038e5dc8bb3176a038c13a427d84e608fc08f8c35186e308c6128279183630245fd827b97ce2f7c5688be084f330946118c0d15c2303a13bc277172a07cc5cb4277846e2e6213ac609153d09ce5ff8213180108fe08f827117d5047e1398275047e08ec11b8bbb177a2ed45d48bab174a2e6408f8b9684eb096c5e5427384b22f62138c27104b609445e6427184b22f6a12dcbc300062f1212ccbd103f22f4a128c235047e2efa11ac239046a2eba11cc23d04722e7a11ec241047a2e42120c24104a23cac7948b6a84a3002c5bc424184662e1a11fc23504762eb211ac239046a2e7211cc23d04722e3a11ec23d047e3ca47938b68847f002c5bb423d84662e1211dc235046e2e6a11ac239046a2e3211cc23904763c9c7928b668477002c5ba423984662e0a11bc235171608dc11c8f231e422d8a11cc00b16e108de1198b7e846b08d411b8f251e462d9211bc00b16e508d65c0823395322df2005ca9516dd00260048b1d001508be0048b1b0015087e0048b19001508760048b170015086e0048b110015001e0048af9001500160028ac7000d08560028ac5000d084e0028ac3000d000e0028ac1000d00060008abf000508360008abd000507e60008abb000507ce0008ab9000507c654d8a97156507be54c8a95156107ae54b8a9b155d07a654a8a99155907960058a930011077e4b4800a83bb1fcc00341d98fe2001a0eac7ed000d07163f5800683571f9c00341998fca001a0cbc7e3000d063e3f08006831b1e84001418b8f3a002a0c4c685000d061e3418006830b19f400341838caa000a0bec653000505de326800282eb192400141718b52001a0b6c5a7000d05ae2d1800682d3168400341678b3e001a0b0c59d000d056e2cd800682af166400341558b2e001a0a9c56d000505462b28002829f1584001414d8ab6001a0a5c559000d05262ab8006828f154c00341378aa2001a09ac54f000d04a62a68006824f152c00341258a3a000a091c5170005048628a8002823f144c001411d800e14440024113800e143c0024111800e1434002410d800e142c0024105800e14240024103800e141c00241018006141400040ff8006140c00040fd8006140400040ef800613fc00040ed800613f400040e9800613ec00040d7801213d400540d1801213cc00540cf801213c400540cd801213bc00540cb89d60022063c4e1001102d626e800881570ebc00440a5875a0022051c283000902861408004813f09fc002409d84f2001204dc2750009026611f8000811708dc004408782ae0012041c153000902060a8800480ef053c0024069829a0012033c14b00090196094800080c7048c0004061814a001202fc0a300090176050800480b7027c0024059813a001202bc09b0009015604c800480a701a4000405180ca0002023c05f0009010602d8004807b0164002402f80ae0012016c055000900ae0298004805301440024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2427641218602048462c8c5b18a2313c11985d7024231641198c4f18a2316c3148a9f187630fc614825b181a02ec60745d7953a041c54f8c39187e30a412d82f3981a174460741218bae0bcc61d8c3902420bcc61c85f10bae17a412d8c2b18220bb42d28251059a09dc2e282cb17462b2c5d245f185e630e42eb8a9d184a30a42f4825a8243308c614812104b517a660680af181d179e1118200852b0a4c14a81e88bcb333c37b8cd0882b105455445e3877e07a22f0c00909d903de07b8a9e85831bbc1604185870a061437981f08bbf240c4858ab68b8b17145db42f385e6310a239c4731ded17762398ef48baf0bcc622425184a22f8a2d2c5a517e5175604a822d035d174e0cf8aeb0345116e236845b1569173e3e188d48b93378c1738de48a3f38d447a8e3688d7355c1138d54887f34a46838d0e86cf241455b4363953a035456e80d285f70004182859c85eb11ac55242d785722b2415a42cf88c209e621f8b03086d09ce554825309660fba06ec8f111da2ada06cca9d01ba2b2406c42419552094c24f83ee847f135c0d742278f1a089c551423d8a8e08d616b8aa482672aa41dd844b07dd047e0f9851e81c704cc55040df913a22640f540bd86ce0d8c55a400b8b92173c11a823d04b231fc12082f5059e002c08f823f04e631846278c63181a09e406f8c0f181a31446278bdf17c202f42eb8a9c81bf2f9c5fd80e3181e30346288c4f17de2fc406f85f9153d038e6048bf7180e307461880e3188d0b3e1678c1705f608cc61642f585f608cc17a8c311892002c63145cf847232a22e4ccab19750c5611c8ca684b30c542e482f31892096417a8c328b93317c1798c43187230ec62e8c5115d2313a179c259185e30b413c825b8476304a12cc23b059e306211dc2f30b92173c12c825b0b8a08ea2e7c25117c917262d28bf48b8b171454f8bb50a8e2eca2e2cbb3009e2ed22e1cd63000e35922e0cd9d000a367a2ddcdab052e36b22dbce650742399a2d7caa10b5e2aa47638a0b1d9116be763844d1d9111ce2398ef314a23bc2239caa908e516a6787822f1e210bde78b80091e310bd61678c1d05ee169411f8bf8859f0bd42d48251059d16a62d28bf684a32f7c1288a9d00fa2f822d3c1bf033e01e403a8aa7126a2a722d2cbef012e2fc22d1cc4f18a2190c31e81f08b4301cc035459f842607ba2cec2670526090a2cdc52b0d79166633a86e68b2f15f439d441f9d56107c75645958b5e149428f45938bfa0f722c6c679012e06ba2c4c5ad0b5e07aa2c3caa913362d244ce4161953e05840b686148607232c55341858dc2061437242f986060be40f7458589ae15ac2b6c53b011a07ba2b5c13b0a7915a671a8e3706d6243455342c788be0b1a2b3ca5115511596552834b03de010c209409d86aa02741ad45638d6e2a822b0caa5073e0124168455d953e185c0ab855b8c4607c2051c2b900822aa41f983ef0146020c0f74559949a2aa22abc447089e2ad22aac5f3153912ae25581c1033d04b60de812d0345154e05880b303d115461e983d103d1153e55282db0741153655387c31262226c5268544852f0a5c552454b954e23445a488d282af2a7c30b81570c2515261a582b28a8b23345534543893e0eec2494541932e2aa229ec1bd036914ee0d781b300d214760df81ee8a3718fc3208ab68a3327844ee89db13be07c431c863b156d145e75589e31d591456484890f03e1144e0ce8acf0341144621f8b050871013e0278aa48a1f133c249434d869a10e20e7cd1b039e3472286c6450c8e2ada285c7fd03d5136677c84d91df51176551876908b911ce7788ef308e6295455342dd88be0b72284c6e9164a1b9a22ecaa30d2216c43c4845c8a0f27944f58ab685ab0b54552450599aa339a281cd1b0386347216ec26d05b903e607c8a9e8a030f1c22f843689ff235455344fd943213c227dc15102ee07aa27ccaa10dde1a3c32c86b889ef1f5c0f544f583ee2a8a279c4231569138e44184e289e310dc589843a858b11a416244ef9db6087476e44eb8ed21df40fb8aa289d3197c0f5436b9c6a0dac71b44e79d563ab44f889f303e1138e313896c81f703ec54f44358ed210d2270c1f10f7a235226ecb431485136e7038e1c89a339c410d8e7289933bf4264448d954a11a416a448b8bb6177c246848a88e311c478344c988e23c1225ac9dd13b62ada1d0c3a11549129e2d985ee88131a3c33b8408894729a45328ab68923123430c448f953a1da42d885ee891b2c9430d448b8bb6177c30c418795421adc0c386b4891316b42b744838cca07c223ecaa508d20b5a23dc3bb155111e62b881ea88ef1bc437444758de21bd455b441b9d56106c75644739de212d477944719e02087c78144638ffa22c43d787ac888b111454f443d915e10f222ecb430ebd11163098b310c2910b62168a9c887b22b40f5443595461df40fb44338dc22cf4371442d8bda2cc42f5441995421ad459e86b2882f07740f841c79a36071c68e44158f8629344cb43b7876e2a9a0fac1f51545104e55282d916020b5216cc2d9154904ce099866b155107fe0ff8aa288170a3414481e887570a441d54409841a1c5c32e8656880f2a8c10381fa86cb0da41b281ee874b1a3c1d243ff948e29941fd43fd8ede1ddc55b43fb96b6290a1fcc97d12fe07aa1fbcaa302c6) (ReplayFast.packedGroup 6 0x47a38dc2b315fa0ada389c1bf011a06c2388caa70af62984386caa70f861b12385ca9d0afe18841ee4707955217fc30487bf0cce07c2382c60903aa150237bc92d127212d2376c97112e607aa374c7b70c651b864ef89e103e115be2c5856e80ff01fc54e46df836a2b6c0db45e3877a178a36ec24704851b6e13582428db301bc06a43cf8496090a1e6c3cf079a07a236bc49f09251b36412882b0a8114f6049806f0a790d364b7834d08962aa2365c97712f207aa364c937071a2a9a363ce411c860dac7148e0b1c291b1655389310a891b0e22583b3058d1b067468ea08d073a3474e433f9d02397419f46819c72392a18ec31d1c5519fe7088e2a8cfb3844712467b9bd237fa339c27d1ba519be6de8dd28b7736f46ec446b88d616ea336cd211a6919ae6908d3a89131224685465799ee342a2e1ccf71a210c8e1918ce68b8332c46634239847233022d7ccb1198116a619c86831c750ce618e86811c4d0c7618e867f1c250c76166867d1c010b3616685c31bd50b3613e85c11ba909f613e82cd063a0ce46c3427d84fa36fa166c4ef059a19ec6a644ef89c619cc69b44e389be19bc69144df891219b46864489891219ac67c44898646195c674432386360c8c66b431b84720c6c661423985fa08e46594031801e00340f98049081600c21d4c9410436138a035c1f9016201c40354319915e15dc0fc87190b22122218ac3a90631051626f8144847708ec18a4277847630fc13b85af18ad0bf611d82fd0b523102239c4ef08e51a1634284728d1313bc34446bf8d0a1a2235ecea91d711aee7538eb88d733aa475b46b79d4e3ada35ace871d311ace7438e968d6339541a346af9c66391a356ce311c8d1aae7198e448d5338c472246a39c0e387a34fce091c3d1a766ef8df48d3737846fa46999bc237da34bc32f1b9109ee6a0827a8d2b350c13d468d9a2e34aa19bcd191a590c866788d028017002c6704315987e0bf211dc3150476305218acc1118550bde78482f685973c2478641218242332a005c1210016333212cc2cb196904863468315066e0c84090825918f91a361658cb88d170b2c65b42f79e160bda238ceff08e111ce77784728d133bb423945dd9dd61772343cee90bb913be76284ee8d0b3b0c27745c59d8217122dbcebf0b89169675e85a4868f398c1a343459cc20d12268ce5f09a216dc73544d189a239da341ce230d03383c33fcdfd0cfb379c2e1cdd10b8309f46dd432f9b1a0cba196cd8b06590c7e6c4831e8b77361418e427d867216ec2e08d8304fa364a2e0c5c11b4116ee2dd8dae84f7354c13d42ff9aa20bfa176cd4f05d911ae6a582cc867319ec19c85c31a9211ac6ac45c38b86359a33dcd330ce7347c337cd090cdb33d4335cce50caf334c191ccbf063708e465742fd98aa09da11cc5af04720c8c18d8c7718a60bf211cc239194116be61e85a99822309a128cba504a10d265d1825085ef0d2417b85a91e290bde17b8f1c86930d242d785a91e2516be17b8f1a89df13bc76c85af1d9d13be2778ee28b8b171476b85af1d9917162778ee08b4b169476a85af1d9516962778ede868f0d1c2db8e6e868f134473d4345868a16dc736434589a239e219fc33f0b6e39a219fc4d11ce90cbe197833f04fa366a19fc5c11b510cbe2dd8db6865b0cb4197827d1b310cbe2e08da6865b16ec6da431f863e0cb413e8d96865b17046d2431f8b7636ca18ec31d063e09f46ca431f8b82368a18ec5bb1b6109ee13d831d08d6358218ec5c31add0bfe1a382ff08d6357a17fc5c31ad90bb61a282ed08d63572176c5c31ad50b3619f82cd08d6356a166c5c31ad10b2e165832f024231ec18f42cb8472329213bc277065a0c7417f8c7884ef08e4651425185da169412882cd04ee0b2c2e245338a6600e454e43c1878225d455446559da20bd476946539cb639643298e59071a396a329c937154d019653f8aa3087611040b280648ca307e4047806a86cf38d471b856906cd15be0fc85750add166637785988c9f07e4037806a8b3b00042ce459b95421bcc2cd40a983f202a4047806a8b2b07cc2ca4559848e2a9c12b82490ab2233a326c1f9012601aa29ec1f900d5146e09c853c8a33276c4ee851b0a31192e0fc8071061201aa245c48b153d118e00084628c9307e424442bf857e2a82140c00505010e9610683a48b4302dc0fc8091061216822f7ca9d0bde2cb41d6440992fe1022053c213014d18f6003879e8c6f1af45504327864e2a9a319c0010f59087610e8a248c632664554421f843e29ca272c0050fe908be11784e48bdb17b454e45eb8bd62a7230ec5ef153916ae10985aa8c37233c55341438cf2050a121c001048518664688aa68abf000c2af4617843625b21f7c3ef155104ae106812a864b0c94553432986522a9a195c32b154d0ec610d83b08c2b0854346461383f201aa069c0d31539035606a8a9c81b7036c54e461183e600c2143c005050d0fce1f98aa887db0fb455443f187e22aa2306c20d0cad0b4e1698aa48c17266c5544609933a2aa2303c6b9154118163598aa08c071aec55046018d6a2a822ffc99f15510b6e16d8aa48bf30b4455245f5932a2aa2079c0f3153d07ee0fd8aa283fb07f455145f38c322a7a2f8c1f90add17a630e8a9e8baf184c54f44ed8c362a7a180c615153d096e30b8a9e8013))) (q (ReplayFast.packedGroup 6 0x229445481ea90eb2aa4527880490db05940068291006a21b2439c0350561150e18384cf0a8521c60fe8adf03e90b56552823515fe0b52248c491153d0f3e1338305079d21be11181c1098a02540d946db87921b6a436c1e90aa6184208fc6930a4a047a435ca9d127614c430e42af8d9224ec15745958d261652433c0b710cd13ce7558ead083e13ca3a2cd1b0e8a3472434c2b515f60aca2a4c44b0a91219e0488612908b10940f789f110890e1e1c38ab490cb20c47494863812a0d62430c07b0a990cae57d832a90bf15fc0f8485d85ea117c53589d686b70a2c552435986b62bfc1ac485b86962a9242cc04d0919213e4278aa890af09bc136885593ae2cec4e84853955229344b7884e8ecf025454f407f8ece160c2f6407d80fa01fa428c2d505b20bd413789cc909f18c459b85fe909b243c370884b80060dd40f74849806e15261458548908f04bc0cd4845800607c2051caa904a6028a421c7d70c6521060da8ad503611ba63fe86e8907f00dc1c58838907b07ac1fc87d70ffa18ca41dc09501e502be05785d1153d1d3e2e3874e8f571e1c3d5455b8c42156a41cc25308960ac23fdc24d057109ae182826b0db9192e049864a8fc3282c145843a8be7089c11185f284e72aa422582728f8b08cc17e87d918710abe1578b03056d0c9e553832516120c9a3d4c21503e11d964a08947156d095e5538a5304ad195655387c50c35194e32986550f51194e55486551d4a1af43fd876482c3195432987e11be638146f68160906f19543b246858caa1a12358c6530d610cfe3f08653067d169632a85a489a3194c268468b86921a2a235c78b08d509f61a4878b04a209f46ec431f8f160c7a271c34904a2138c69d432d8f160cb234bc78b0d2d09661a4825882430d24090467384a20d243c5867289130d24128848889bf0d2412884de867309443c5834906710b3612883490f160b346ff423984a20d2411c44ef86920944277483584a20d242718d3486470d24128832286370d24128831a85fb0d2412882fc84670d2412882328643002c190431d86921e2c128831c8d7f195435f44738caa11ca344c6550d11171632a85c48b6f19542db46b58fc21ad2359c7e10d650d163298344868f194c72b834690671f8474148318fc23a120aec13f025505660ac815d03d1207e55381eb103e1ed42a2482d82c605940f4482b8a06349a411ca9f021a14e42ae48119542166c29586f310211d163a4874503e103d654f839f01ee03d4048804903d1208630d8b450c31207e45088a303d51ec652687b090332a8431b8811966e158a3e3c9350f8d0dde11381b286df0dbc1bb8ab4901331443148c4e900f038c33481a2900b25bc370860890071b2c3f181ea90032a8c0af822103f91fee28b8eb28ff31f040f847f7954214943ba86008feb2a8c11180ad03f51fce12883490636179428247f188722c5421d47ef8d9224a23f6c2e105c62ad23f5c07b00fa151229ac5350a42047a3f4c075037e068a0ffc22103fd1f9e55285c91be11f962e48dec8fc72aa452687df8f721502005c34919561f7c00547e19cfa0f0473f434998e6038c63a42519542094429983488fbf096409045cb88be110a294c5cb0a7e14a23eec3a112ae0d7a3edc5cb0a7e047a3eccc51020e313a0d5c1ab13a91f562e385cb03d504d609a814b06011f4e2f981290bad1f3e54e86230a5a1d4c3e6cb2b0c391f263128627156d1d4e3a98a9c84af2a9c12b87c78b0615123e2cb2d09fd1eee551815f045207d23d9caa1141219a420c444d889a2aa2134c26904850e361c68945154d05260a681490bd506ae0d589cc892b125424941558c5a18ac55b411b82aa046a0b0ce031c3638b40b047b192de290a3d7caa10dde198c15f8b230c6d01b6042806c8f0b2a8c11087848f5b1bbc0f847ab8de21b923d4cea50d7a1d943d3ceb31d6a106c74d8e9e8f4b1ec4319415582ce055418047a38bca336213bc453095a08ba11dce291c7908ce11d823304ed1e866f6879f9b82375a384cccf0e123342164c77505910dee71a837b1c6d1e7626b826d06aa2c3c1b0479b9d1e3a7a3ccc2cb05ed1e5e25084928a2b38d428a8e3682d713fc0b585448f2b383470a476b999e1bf466846af8f86268232cc20b040a2ad2306c6590c19058635786c70d62394435983450ed5046e0b08618822f31446278117023607ba3c9c60d03d51e3e7168e4080db01b4309478d9c8239423c5cd7f04aa36023c2c15f03e91e0e22f84408f03051c09383008eff088c0fa47778cc207aa3b6cb350ac51dae35b8e850eca3a4c7518eb28ecb1afc2db84710d0e0b2c26482f68ec719a430247618d1e1a4c0f5475f99f6343a3adc4610e8d15de2bb85f0831315040c485fe8a47148c08f47558bd22cbc12d44e1954e0edc1d7858109c11d4e29686230aa91d4654f86210b1e17ca3a7c5910be11d3654e89430a621d2e54e85830eea17b23a3c15f086d1d060af8469086d159e5518205042e07ea25bc4b70acd1cee26b81410ba91ce655385810e191ca60a681490c391c1e55486e10e0d1c9e5548aa10cd2282c304425584ae09545534725925e24f425a472395521824370814702961812390c1b115da06ca324c2f50875164e54e85790b26192209cc1bd02721b7a38fca9d0a321b8429585ee8e3b088410045298a52) (q (ReplayFast.packedGroup 6 0x13c04a839f044603e407980f100be00bc05d81ef02c60efc040812a92eb178c416843883b32aa44ef884e832f065c0ec885492db07644f585070f9224bc4a5861692d72a9c2c1830286a70d4c55449699a36072468e496599e6140c67d887e891b338c4b482f30b5e32f42468a9d12c925a628285e51541259e4ef8854833306640ee885492cb2d0c49247c58226043407181310c621b8455445f588a210ea246c5f505e616bc65e848d04de2a941cf804d154a11a414585f8891b17d417985af197a044c08688550dc22aa4552848d05162d0c551815f118512365528005035619e41cf822d0dbe0134145848d05ca14722fac0af153e30e4404831a85fb14740db42f3815e0bf43e240af981a303c17980af153d075667e8d0f0be9063e0c781d510a9240604a890092c71bfc6ed47599a621d6469741d38696074c3f642d1809e2a7c1cf82d086072a9c1818b590c352586098819c85fb0bf41198809187505867028dd70d3e05824afc5e308812576553893109fd14a63ff852892b327ac42a8199043d255622583bb0881254e5528263073a0b6a38ec15f0e39254603e807b0c351f1e4e98b4f13a9011e12a825309a100be0178047056900a60168029056910461ba890908210be66f182f91bc90d5e04a83568f530bb46928d388f170c140f445a98f0e096a1abc35516120d5a268c7c7154d0d2655385830d79094641884d106921e2c12885a91c9d0bb641882ec88d720c423542ff90620bfa34ac8310d2909ee418827a8ce720c433942cd90620b3235ecaa714a61512329ca450f9110463d481ee84bf097c12140a19d3620cc75186530d7a3a3c41b8e8b0a2e3aca02cc3a10fba0164050435f82821042029c05100a60d5202cc35f00b20d524a6cb5b1251252654e89430a6217b24a3ca531126290a4a2c46909e11f9e6ee87e69283147c710493f8966066a49cc4b7149e066a496c4510896161a492caa310022b7c3c2470f999e1c3c66845f58a0634922edc451089617d22ecc5db0bb2206248fc49d045d23063c68270917b230445e8540923b27345ae89ce922f255c48b47939d563ab44f98792922f1f540f587ff1251180e31b8b230c05217e42f8aa6885710ac16d490d95421bcc290881880d3088c0d98069035d020e04183f2921708dc28849038f5a17ac2e88902920f16442eb4903842207ea42fc85f076d232e55388ef1195240611181ae91070224441447d954a0d2c23e48fd838206ec55a48418e3209fa09dc1bd02762102478caa505b62b3411a47178e2e1c640f5438787220e1a464c6df037a15b2385ca9d11922c7c38546398c7218fc27348319a8e08446a24121906204844768cc48243048466e48ed999e334457a8cbc861737ec6fc830b113e2a9a3c9ceab108a3ab2365c6cb0f2523a655486690f8623962fa88e196ba150246fc9e1154e1b842bf83b68c5f18bc31a81f082fb0bd421b415382a605f40f5415d879605723c1c2f508be2752130c2610485148e3ff852280bb0f1c3c1405b955218c45a3860880ab07bc28e807900b6017402a80a691b733642f28aa083ef07dc55148d9954e24dc30c477f8efe2a8a46ac7b501be18ca469ceaf1d3e3a3c468c061119f38f471f851f1c4219f2466caa3040e154c27a454795421bbc3328602809f151c0278a9e91971f0432a48c9953a15fc31085548ff32aa452686e1100a214c33287f8918f068456981a2896312c411748c5954613d457181fc91870bd42784337866e341c68946b59552293c2a046b38c3a059c2f64201840e0802276ca7f09e907fe551815f03fd04de0a6813709d91ac635886b4868f0d1c35a431f868e1aca176c2ed063d20c60908cde8d6b20c435a483390623a52197c4d11c72393a196c32d0f160cbc6e5477d865a371a37fc32d1b8913462688832868b394c1a2436786d62a9c28a87010dfe0d9a2dac0af0b6a2a7a2e8c0af0ba22a7a108caa104221df454e485188262142168caa513aa274450c826f05a12236082888c84d3005413443cf852a07a42f183ce900b2014554480390062aa23a7c88f0af61d3a458c3d1116114a6349852890470414411472788961c9a1aec35d155112e625b84b884d70a3c1e4826a8b2b14fc2ca48a991521d3a422c4271089092e1de830504961672438c871154520864108aa684ef0e2413b47a38f46170634585c081f319e411181b681e72a7c07c8ae301e522fe2f1851091770f241e581e89173115c23283cc916f154412148b5912629ac3d848b1878222be53583fa915b0eac455c44b087122867288344911b22345544897809618421e6c20904062ad2134c3cd04d1225629885330561223637086670c611bae110813d036d19c60a581290dd51836338860c81b7081c0cf40d381b62b7c06943c587860f140f440bb816e02e40f440af815e02ec54e40fb8d621aca07bca9f01ee2b3407d405580aa015c0cf48879c7a01864198e4d09a1017602e8061033d016e02d805f033d220e0108019044614ea3d6ca9d07ba2c7c2aa478d8de61eb2085c021003e3144627811702162a744048a9e8d031e341a2433f8d020cfa285c7ff0a15220654f822301ed180655085310efa1802050c0a103dd21fe6878d248f8b2a7461287c48f8f294c3e3487d8f8e2a9a28ec1bd0a3921ee252849290f32aa4332854090ef) (ReplayFast.packedGroup 6 0x2e671800b19e2341218ec30b19c602bc418831c88e3136423844c989b21322386c30b1c051b7e6718cee8d3f338c67546118616381201dc03b0c2117de2ad85f68d3719d44f087c68c970e3415842cd99c60c2c0578dcf05990c9e25b864b064d060e5538aa90f8605dc0f580df02a21c320bbc17703061502335c25505ad192e526807b154d16a633582ec864b095419245a7825e24fa2a4c39d001114ce0a086de891b1f0c4ae443f9a2a10fa231c85915490fce1ee8b2107590fc66838d1310550d4e1e0890a85a30fcc57583f083e714742e941ab80ea174a0bcc923123213fa07cc8651d45028607a82b0810b0ee427f403f871621ca017caa913be17fa014c199031e28ec014895d1542076412984b3089600fc071812f014200bc4f883f3077a29fc53a8a791546021446685530c9620b2042caa3033205e454f8223017607d42d0882c805f063c0cc8a3b0052257455081d9007e04bc552824b14fe2a8c07c802910aa063c51d802f15421f4401f8a3f1c923aec3ac8ee51b9e388407180a11d1632ac6fd8ce318460bcc3d18ceb1a0e02120bcca9d13ca27ac2d9896d02c31f243b9886a82672a8c11180bb03f503e646685530c9620b202fc38b00bd02864ef8a09134100fe0c78199032e28ec0178029154202844ef8281141209bc3e589a103b2257453f8aa3007e2544103893e807f29fc5518aa503b2092c0bb828b08962a7449d8531105e1ffc49381eb09f607e42f6882d042200fc21c40a1805206640c78a3b12ba00bc55081d904a612cc2258dcf1bf6338c745813307da0fbc77289f10eb229fc42a8aa31d7609bc3e88e211c9232ac01f820718460bcc3d18ceb1a0e02166798ce304b204846778cff0642140c0cb8de51df6044c08684e71d361a3413d8d131a4e34f417f832d0d3a25942468d390cae0bb4336877d08d6376c6e18df102c100fe1de8aa50516112c25980f90336068413b82e500e6178c032803f08ca115c16c8081872e23f201ecaa904a604ca014c18f00520764550402988962a94017818f033228ec53f8aa3005206f401e87c509660674039807d1a0e020201ec65506062a7403e82070ba500a653f8aa3005e28ec0cc818f000a00a42598aeb0caa13fc54e86c9040e1fa401b402994fe2a8c0178a3b0332063c002803d051628fc7728ebb14fe2a8c3ac8005010a00a402a81ef00f202841c18a7f1546092c26288b909e201940f383090c990286129828b05720b8417184d5098a0f32042c28b1d760014014805503de028403c82f5118611040b281e70bc602141848612814306ac33c8712807b195427f8a9d0d92081c01e40819b721d64017850319c633cc190868d04f61a5c1458a3f1dca3aec53f8aa3147637ec0cb8de5033238dc0c7824b00ca02042348a9d184632f41798e490d1604846628cef11b633fc6758d1312ca349c69f8d3905fe0bb437f8dc10d361f9c702869f0246383470c86ab014238547018ded0b7611ac336865719561232091c93511ad047e336846a807b169c01b402984a60a2c6dc8dfb19c6010401482e51c920e2c4348c23007a0bcc5508cab0f4633ac08f81971bca0bcc345812119de34046798cfb1a2a10fc69e82ff0dfe373c6ed8df106420cdc13d86970d36381434f8ccf0a0619e468389651a720bb46e08123197a11a4110815f02f1048e17985af0a0a065c6f281991c6e373c6eb8ded1c06386c35580a11c2e19ec337846b0cda341c32b411f83560bd416a40f9800a147402a87c5034100de0f780370a9100be01787170f96118c51d818f0226043442a86e11552112c4f289eb154a18cc14b80010e2a2a8c0cc8a7514f2248448c892709fe020454e80f90f921d9c28687c9153e0e7c44080b9016e25d207cca9d032e066430b85070ee21cdc1ee40f58a662a82040c44b071620e401a897a805f1c54552802f010220dc0f98aa304960a2c225897a8103063c39a8352805f29e453a8aa503e603bc38a8aa30e3228ec0cc818f000a2a744b585bd051602040c78199153a1c544b585bd03e62a8c017818f153a2a940cc896b04961cd41a9402f805e245449080f5153a149455040f581ea01f439983530bc60c244338a9f0b2a2a8207aca9d01f217b2017ca3b153a16f407c8123031e2a7451d871514ea29e407a8727154a0a2c2de8aa3000a24ec48c8aa103b2047c2ca8047005e0b42091c7370b510206550876103b21dd4292844b008e092c4ba84410612020417a81ab005e248448c85a9024601f4395873310ce256431b8977153d20de0cc818f0e6e0c0a050c1991c6e3bec089810d09ce3a6c7178e4111420d1c35b80a1106e01847598e3d1d4638a44328e211d161f444b3497b92ea01ae049830900d525de37a87c8824724a4091861d0e5e15522d4c929024617b207cc775154103d6552818f153a16f40cc896b03e62a8c089810d13d61b844f28aa904960efc2f1830901f2063c0cc8a9d12d60c244f289eb0b7a2a9448a892101ea165455040f5953a2a8c54f82230176219c07a807d0a1a1eb455040f981f2088c05d886703f601f455082110a4a0eb428687c901e903e64f289eb0b7a2a7c29f896d0f9216a2043c1e90aa60d44326407780ee021c36f40f384a60ae2040ca9d0a4a16f449d85290bda2a7c03e886680bf00dc15d402f8cf216f42ca811f153e)))) (q (q (ReplayFast.packedGroup 6 0x28aa52cc4db0d51295e2bc87ac94ab1f844014a5181020b6a525c44705c60b5a0e8c2df05ca0742387c51d05de23f2384c7090e1e07c2523c29f05a9075e554866513c2161a0e8c1d703a128ae13182da92f3223c4ab8a2a85ef25c417b48e98de6181a418ca6111d1120e55486e10c1220c424148e995522824474454989aa152212dc25b02ae267a1afc4d704da0d7a470caa91412197c4bc84148233147408c88fc8bb7045408c81ee83b723842ed41d783b6075c0f74a41995628a251dcebb0b6d17be29585ef0296206251bc71f0a3215fc3d64a35955219944f0860a89ef13dc47545358a6a07aa4cfc9db13ba267a263c4c70a9128c61378234945724c4285892890ff33ec43f8966841f113c1074a298b8217944e04a2787f2210a100c0ad040128965058440845306f41144a238a2615b24f4c9e91d55144e02282e505a908a609885128403057c114820094430eec220482f8a5e222441742ff9a4a0bfa48fc6ff123d14b654e852d0c46187250dce291b86286a50fc8a10d6128766f88610939f2a946e785c9139d26166e089849437375c4bd434992860d22362c7b50d89286626783510925285e46b86e085db341c17644e3820a138a1a2ce3d0689280e50189db0bfd1b8e4d686e2942b1df46ed4a119c7e0d1233dc5510cf51ba637686e903d51436628850d189d235e2bf88f311ad283625283070a1d0bde3dc884285970b2c17b4a01811e06ca4ffc5790a891bee628862f189d1be637c86fb156d248611985ae923f376c46acdf10dbd137e7178e4083a733cc26f8503023d07460e981d10fd921b6088810310bd1bf666786fd19a1199e33386148dcb14e437246a38ffa040446a46958022003c436432d8d2a0cb213dc27b06591a5e34a869688e309ec34b42cb88e20b2a308c6110d45230e3088e1a8dbf184470c412182421b7a17fcd3f05fd1a7e66d869e8b13162454e405992ae01623e5c7cb15391c5638a89208f471e8c550488d923e2a9a336c5d111851836088888c84d3004413443f387e62a720a9c68f0c190496092815288d719b423549fd80c219fc71e49fb8a72096a4fcc06f03351f9e3f38eac8ca301cc32845058a0a11aa4fbc079014d248e4918eaa93d327a47564681830206d202bc1af00ae06d22d4cd250b5117a6717868083ab341c0ea44e5875e1b8427281f089c72a7c08685e885db138c176407f80fe2a724fac00113b316e42de81ea8b87163c2d544d989b2170a336c4890a0619b24d7c717128d1e6674f8eb31d5e16dc2d2879889cb1f443e084e4847708ec1a2470d9bde1c324bbc2c3057516262ad85890aa91e863d08976821f31440878c4e822f314462789af022d26661cf8998936726cc54f459f93b211aa212ceab1d5a139c21384250b3d212e2d186729073085441c41c99a3634740e4884a93d7208c0f849e790663a8a4f2c0f50bd927662ee866c93af36e45528dcf0b92030a4e9c9e70f9122e645c85ec908b27cc42249cf9bae26d21bcce351c6e0dc61b883791569271e10a81ee938b34f417f49c199b21a7a3fdc2df0ff526f624c8492937723f40cf4999862626624dcc08d037126de1a8826903d126d66f6870c936708b407849af842a18ba4cfc2850dc126762d784d893370b7c143499981220d522eac13d0ba9248e4918eac932f136467e498f9322263c2a245dd89b2195a208ce351c6e0dec20844c98bba1322493c4cf124d243e6e18dd68823243c20849958afe243c2a5498980fa174a4c2cdd712ff38a44bdcded12ef1c3470a47e58fca1c324b6c2270ad925ae714888692cf34e4176496583de0d2c143495d89b233f46874069812a01a24acc2670485249e1e2879689df13bc2354923884a109c0f7491f8f8629340b547a38dde1994303467b8f4607a22f3c57b0389083e1078391123d14de05682070bcd148e29b85228ce719cc2e4867a818719bc33d40c18186030415841cd9a36073468e49219546088c0fa4919827215b2044c08903dd1f2e29586230bdd1e963e587a485a30b445544915858207c429c81848c6f2a8437786630c6d086610c820303f91f1e33a89f30f8d242e55086f30a56158a46dc9f109c9230e2df85b30efe2a7a45cc14707b9027604e853a8f43373c5528db90b921e82439c9350bd9219e1d7857f0a95216633c80e30255212e0e681ee8f3311cc2ee879890730dec0f783759c6a0dd471b47e59b9e2a946e18dd70fc920de3a881f0906b38d471b837b109614520d0c1a10255069655481050222199c40241a1834a0682418caa90f8200ba381c8cb10bd1bf637e870303e117a62ad88230a722cbc2f441b7812e06da415c55b07b9207e094814b0dc9192e1f9864b07b912564a1881e8077130424a4033806600ea3ffc6730cf51fce09485ea8fcf27a44f78ab68f8b1ee443e479988e213243cc47a386a21672343c68709911d9e49a888f06151d6623287ec861716cc128c9571251014e121805303d102be1858ce3015e0942395cce3015e1fca33dc30b0cf509f667180af106209f2271c0af19c6138a351c30b0d45136e18584da8ce702bc6718672891302bc671848889bf02bc67184de86730c2c67180af10620ce211cc0af047113be0578ce309dd14160578ce310690c8e0578ce306450c6e057831a846702bc11944d999c61412190cce30641) (q (ReplayFast.packedGroup 6 0x24a20f2c1e509690406080843d144d1f7e5548a610fbd2aae7068aa70cfe2aaa54bcaa9149e25bc54b81f1168e18324fbc3c104f11ace54e85310d650da60df836913ed24fe03d893e95e729fc4004af1894a1c361e384928cdf1c346e7866e95d705942804ae99552197c42787b703d5196e4f0865a94072aa45268a0288870a2c0af8442920b0f1c269407f953a16fc03f46e3934a1b8a3e6c7cd0aa921ee5548a0903ad194605b86508ec711442258aa915421dd43b145e19c6a241471b44d3860e21ea1d3c22308be0e9c26985e095cf373c55285c90d392b964ed80dc846308c400442eb85d60ba2571c5390abd2b8665e85e514ad29ce1f889c48ac729cc2b148d9838606d2459c44d058d15ce459857280ab006401080548caf236432b4adf8a322152563caa10a4a206234cc6991b9e376a4e3c04d08d217e21aac39f012a099c1aa45af85e616ba087caa90f7e277c305410b8216043c4e385a294af33144e0460b8c162aa21ebceab0a2e0f5c55444ff953a24d42dc8a5684870a3c12144778f0e11da06ac2f51581008e55384ff126e035200ec023003a2b1a430c07d10c121ce4398a9c894f2a742ad84a692e3085c1128ab491cb239455447df955225c43ef4add954e223c27f45cb8516172a56dc6f30abd2b666898d2695af1e1c3c88ab695ab0a7c6dc4327949a0c9a569c55114190ca65538307094a0ca2568ccf30a0613ba567c28b15492b36499892b08e92b2e1b58aa6891f156c24744b1871212c20f2c1e50c56267a12dc25b153d2b261268964958f0d94126899a873b0e7455a49398ade1fe243dc4cb10f500be554896f0f7e0a0c01780e3127127ee54f86e1133e27ea36ec2670db90a063e88199032e0a02169c04f05a521de55085310c09170e0f5850b10ed15fe2bf85c2958b0f2405d460b8bfe2ce4305499d88d21f823aac755153d0f7e16f82e500a90f6e1ed83df03350abe4ce82ae95872a9c1b283288b97112c2e54443889611a4221438d85720e34561464b933a192a561c2b501ea0b5c30e45c38c4223cc2e14ac1846e10da55fc42f07a2154c0fb463184aa094c55486e112de18c255ec4690875251614589449523073454843c5878a07a41a88abb849225621dac4cb076909960108023154a0a2c1a5826508be23c2207c40f1d351d3607184188bd72a743a687750b062cc42f54a21889628820edc44d03b51ece55085310f652a463a2800312d207ba380c5390de60e1222dc88b0e022a420acc295086d035e059803502b1034606b80d108b6131a117c20b045d21de43b846e9573282444b4ab387461782558c9a71d35035630d865500fa0352557c227036906760ce81f0912f225c5544aad80c22aae1b58e3c93ef02344fb436184da0e7c1b04a9b8c721f9a1e5c3cb086d267607a83ac8b172a7449a857914b515ce2b9858b0be12366179899c8fd3081c3f44079896601e2395c72b15410ac646c825505612a2e553810302220ebc449861a9513044c08887d90df62a7a525ca9f0b66255c24840a18516028244fc121195609621c9caa7126e0e4a18bcaa7113e0c5a511ca23154902160428aa68bdf17bc550464b8c962a72191ca891545075619181d482b300440ac49678646259a513c0ff144d29065208aa094171da4545491794162aa2421c917154111be4b8884286bf11bc1af4a2b94562a92514c28b1495144e2898aa49407280c554434986922a9a436c11310d912362468aa680e30c3c038432b86220caa351c0ef0d451b9e5148aa082df19e40b786e68aef22cc2bb46bd84aa1af2016c2db005a17e254cc6e103e21f4442a465b8cb6016a54bcaa912de293c3834a9584aa091c5538a4d0a890106225804093ab112c22048598c1221644ea4a938cca1852548ca0f0439292650987c883c7112c4ba41a183c607b40d046539492194a547c66504e128de51b8a9c951b1dcc38f494f905a10da456c8850439097e1de88ac848b091412f48f784221da40fd43a991ee253c1d44a8b842220020cec665100901e603c819c91f323e430b4a89844607d230fca9d0a621dec30e41078bae041c30f48b795421da43488810815322dc0f4407180e202a2505c669149e1822079c44b01e521e61458aa4882f21e420b85fe874b197c1d24355802e00441a884cf06a91136505844c950f114421c4a85846e10e24ceccbd154232ac2f2899c922f1dd431b40ed81de03a4076891690871edc4214a8385ea2552540c529081207aa3e7ca9d12761f3a53ec51f1c19027e04f836084c30914130496783aa259a53bce3f00c129ce359878c94e32a9409d81ef0696099447842e985d223f244bc6690d6920f6453883c8b3b027c04d87dc89a32a9c44d84d0810b0374042432b87a216720acc159112d0ca6553832b065129be33c81ae87bb2a742c1893507b90cc6129833083ab0bcc3458cc5138207524d5cc2508d522764d58e9a88b3116421d45059a0e14123f3c7e71d550b4e55282d3160a0b62388caa7113a1c42309caa70c9e184c54e807d126a152a536c00d061a29a6039861294cf1794550419183222312532caa3040e1fd229bc82d0a6d298e2978818906320c455445eb953a250c29885ea944704e45158a22929315e44a44a5f93ae19f2041c08307dd297655487c103b1296e2ad87ac8987130c0da4a2b85be) (ReplayFast.packedGroup 6 0xdda440c51710c920ce74789f70a2e219441943f38c420fca323cdc11d1638844ea86c706d638a407d88a1110e0e667458aa91d1e27dc3d385b70b962c9c1654109902a1d32015c09509e60e64440802b0212248a283c6470a0d2ce61b58b2e9483196c52048338d0e3acc41982ca966b1ff41f8405f85ca017a599c5cb059521066e089d50d8e2a6a24dc49b045d116622384588b8f171c420436f80de021a08aceab1d5a1f9c21180070fda107c3c984f3070e0dbc1cb811496630a140f8499b99560bca29ac7d50a690dfe0af82ce86fb266c1be837f15692cbe35584df15352cb67148afd12f52cae65582329653172c1654b2788e62c8e35d886508363a6a581c8870b6e3a3c3d346bf9d1e1afa54dc0fb11421adc07c86871d660b2c419c5b70b9502be19c8e3f015d0cbe71e832e8d071a0c75846b990661ae24fbc8331d49219643286b88d7f219475246ad9c5e390a346ce2d0d591a2e7168e428d131a2c34643378d160cda005c00b066d0c8619083368d0f3b9435f45f19dca1a222e5cee50d0d15de03e85f083b7112c0ed44d588ca1522175c5b90aed0ba617582e8819f0ecc2e540cd819e0332118c4d5046115ce11b89f6860b15cc55442918e320a42144c2890609035e00680d68c9308dc324490796062a922e0c2f30b811efe37087bf03e118ee26d86aa8c732a7c4ab8906895b3094282407f953a24d403f4467953618ec31c444988ce08aa1c7c449095a0e3c1174b219b721e7a58fcc3b08d52c76123867a8d8f388436386f91c59275671086ad0d5238b41b58e0b16151be64ea88c286cf15a42f083668c8731443218c4e86cf1be41b34b1b86e60f1258ccdc3139d2c5e68e81c31a352c5600c801b05f126861478a24928f30e423544c18982124a3d2ca6b128d037e06f87a48f7f1efc4d04b118cde3852093c12703e12c066838b00961f265c5394b0d936a230a581ca1516052c2e6e086de9603265c5804129932e1362093c129024d1b7e45286de923f172448f42cf878e0b3a2d2c095099e1c82093c127075913262648ebb0b492c260828111023a2a5a583cd3114fd0cc62598330907b05945518a7e8b3f341c281859e8f6b1ed441e46398c72139c32087e69607172446a487f8a0621fa580cd0f0933140c3d4406189320182555c88f09c1298e5508a090a8e1e3453181f0919f147c7108e2888572a94145829f0855227e6e0889e83970d2c0e587ec8f17370c2dd470d82be2a8a25ec351076912664678aaa86130c243c542fd897a1264386422b89aa08aa044c08905f92bf62e48aa495e327543084a69842207ca520c2f315c232b21abc26d09ae0e7c1ab49ff8bca24842ee4961837a25824f2ccbd14811b7e36f89d59b9e375a015ca9f012a00aa079c44b01e621a436489e491db112c47640f1953e012407849c185be2c024a6c2f508811316049830914d1072e04684c5039606ca451caa7114627fa476c2df049e0ad23dec1c50af61e9628587a503d5052654e81f10f1a14ac0a486430abd1a7e113878903e9045608a83b08c6f16cc49d894c861724ec18545f795422a9c49885b30a620d242c187750c6e1ef42fb449f8766117c14589d485b72a94170839705b500f607186691552127c01e42f385e6270434f88ed0b5d076655487bf03b12ba608f8a670bb92aee26c85030f5108e654f8c39101208e241dccab046508b654f822d10751abe50486ae9333283c502821c8e1f0b5c1f483eb03350bc6265826d13310ba617482f10a390ba6174870e91f7177c3c6421f843e23fc47d81f09573133457847b38eea1eca1d1c5af0bb908c61d1823082d305a40b883029567070c30a48d98cea236430a4a739a0e140c68782fe892b125455342338466270434f88ed1241290656c8cc50d3e2b8465689208dbb0c8436e49738d161cac19b83f1160d24e645189388dbf37cc36f48c39be6230a308cdf30c211df66f888c28d331df434c48a58efa377237fc6ff0d31227e37f8ddc9123227c67f47fd913e3402005c89f001504860908cfe8e570484680468b8242002a2e0c72b19f90bce17985c08cb70bcc3454233846617022c5c45105ea1102205ca090ff9076e0ed8aa881a32ba402d40cd819a03421e2c40b07890bb62e3858a83ab075417645ef8bde2a722b9c9730cb5015600f80548523171c2b9428d85122aea115c22b1565040655c8aa881af0a3406b40d381a62a72077c0ef020100ce05c829102ca00ca3e6c7cd15390076131801c85ef224417b46c5954e14a406f86c503d51ff633486e10f8629844d0446f8ffa229423746dd866e29ca13dcb03187208cc345812114821b7453f8d3104f62bf44e24b07938a09ea539ca7304f52c0e53f8a6495fb34041f84ad984661a2a100c2011a5e11c444f8afc8dcf341c2818ad8840332ac12c81210dce32ac12c81211a0e2bf428186971a4e344c6808aa104022b82373cc3904661b9c36e8d0107e21a5a580c24f05ad2bf6683800b0a061a324dec1210dbb002c6808336860b0c1436e44bf897e26f2301c603154100fe589803f0bc529b60098a6c8fe7049c3f94afb8426248a4e3c9c7154900fe129803e95f3024c327400988ce0022467c67f119d11ee25b8a4d08f6124a4d9ca9f009a26ca3b7c76f0c792bde0108019040e147403a85d295eb1c5c3a74a27852e))) (q (ReplayFast.packedGroup 6 0x36e42f2850319e632f470b8cab0371020e0418a7f1a61020e54e8aa51552023413a83990b660154589828b0106308c32d8cf3024229041f883371b721a5c55085e519f632f41de83bf0146136459f86ff1b8222945788ebb077620247248e9b1d16042437c8b391c2e29fc65589d703a630e411185a102b9010659c807908ce163c52540259846196c679812114820fc419b8db90d2e2a74552808d04ea2a842f28cfb197a2aa402a83bf0146136459f86ff04a60a2c58983bb073216cc7248e9b1d1629fc6988abb1b8222945788ebb02122104070808300820b94655802510d104266dc8dc1154a17244da8b450b75028e6118cab0b5d020e1298eab1d5a01e421389f113e6040c3a94055953a0e64552808d04ea2a842f28e9b19e6308c5208cfb0cb604841f88cbd00aa29fc6988dcf19561b744e285af15ce2aec50a87a70106229c18582970212023413a821101462a92084c399153a01546e78cf31846290467d8aa5011a09d455085e514fe34c465e8cab0b5e2aec2988e9b0cb604841f889c50dba2b9c50a87a70106229c185810904e5020e6e78a15155232ac75d8aa11c42150c1b586a90106084414580a39552092c259844b04e609dc4558441025e0594416846508ae0c24039819f037623f405e83830661020e1b58c230b5e2a74298893b0b66392455484b31d1633cc296886b0d6610b431484e700fa0da454d896105f21e3c3be859f0fc90156552808d04ea2aa4259828b089609cc09780830422015413b80a3070622ac220816508ca115c47e85d300e60f3a041caa9011a09cc09780e304a6112c16884b3010609d4552828b129a2a745428cab073216cc2cd8199095629ac0cb834d0882079c232845700aa0f7c13b80a301e60e0c03e89ba8957308c32d8cf3024229041f883371b721a5c54e8aa5011a09d455085e519f632f42d784d9167e1bfc5838abb1b82229457885c9073220242818e491552092c2a180bb187214142dd89b5037236e46e088a51c2e3aec3234199811a2a9413a8aa90896092c262882d0a2100966dc8dc1114a0e0c54e8aa10ed234c4554821104ee17244048e4909663a2c6798c230496150c0998c390a0a16ec4da8199004a0f3c03984ab033e06ec46d841f09e625c442548db9d762102425c4650a9106662758165033106e668381b8833313141e741978f8e1d4c0cc818f032d1d4e0f8855b04260d2c1c646df8d2208dc0fa439984ea2a7c1118aa5011a2aa41258a7f0b4220b40fa80b90176178c09782728683163c248427594fe2a8a070cafb00f1029e0e989d6811b2aa404686c31549023654e8aa11096117446d8aa7155202342508767052e2aa41dd8b41115502367058cf31846290467d865b02420fc45398337065a140c6838d0f13122c1c3d4869909b62a742da8aa11096117455388db0a3e3a6c7458aa91c9224d475d870b168a0e646e186df0fca385459784e70f2609d43a981bf011a220c070807d0682029a1cccdb9161637044e78e1509be0e6433f89d6968b140c6838cf318460e8c08f4275953a250c38585311d563ab427389ef0de6188c29c87cb09c6187c2af87730f2209d24c4caa913120eec2508a9d1542212c22e8aa505162d0445549899846196c679812114820fc419b8cfb14e60cb46838d0f153a2a84425850311b62a9c28f8e9b1c163a2c4c4894314fe34c43d483a30d32136c08f8e491b8616cc75d87e50dbe1c2c70a8b2f09ce1f2c5a2823709d52d1654e87cb106720cc38049899846196c679812114820fc419b8cfb14e60cb46838d0f153a2a844258503154e236c28f8e9b1c163a2c5548aa51b72172437f84db1c9224d42d98a7f14f229d475d870b1a621ea41d18b0b1b82047c2dd89b51c2a2cbc273879308ce1f2c0df87ad042226225a1c7011066242a425c84b154a0a2c5548b43077612845a088aa968729fc5514b3b81862bf2425cc230cb633cc0908a4107e20cdc67d8a73065a341c687850318762a9c46d851f1d362a842f28e0b1d162a9465e8a9d1d7632ac1d185a90d32136c53f8d31023e370c36f8dcf0fca385426f8e49165e0e647558ead0cfe27c44f9884a92932a742dc894891b7236c5528a7f1c16308c32d8cf3024229041f88d31138a1b7467d8d071a1e140c3d4869909b638841d1811f1b86229436f868d1d762aa41458b3b09420eec5a088aa9677370c7248e0b154e2cec3f24b4195520eec41e81631431236e53f8aa2832f1f440cb88da95df08243f64ae9817603c21d1ccbd0745195e6118656959708443e541b998462a7454f8c390371007e111801f0042220c57780888473308c11c8a9c93ef33cc58b8ae88f4f172450e45b79d162aa474d88a101f20d1c35d86870596172c2db87a71d1e27dc565888696773a6c7108e8b16762aa2433c86703e104fe4168095027d2cfe28182fe87472a8465585e507452cee3638e151c5227da58ccb191c292c9e71086c70d1a2a6a581cac703d52ae60b183ca93ef03ec45080f90d762a6c3438eab1d5a0b2c21389f30b9620d4581439991423a2c3558887063e0e621ecca7514f22ada03cceab0f260f640df8078827f2a8c111813e9067089c47b41b990120b320bdce9113ed057641680bb03e904fe46281f50176057409f817b03711e6675d88331d1e2ae44fb8e9b1102145c3cc49d591fa) (q (ReplayFast.packedGroup 6 0x19d454e893510f216cc16e877507ba2aa413c8a8705ea075c376827f0b2617ec21947cd85160e66554815f133a0e643a0463381f21dda1c6ca9d153e16cc1458775020a043429586f308fa188c29c87cf0f9a1d8c1c6893d125e095444b884f140a277456b855d070a1b8c48889130c661d821d6ca9d0a560eb2181c3710605219e34589f71435212e28b8e8a8017002c3fec99b0ff9211641d87fc9083228471480f9110e1e6c3bb8eaf08e6132416543ad8c460eb241bc1290931029e7108a770cfa299c05346a99c420dac55285c90d511ad633f84ab0d690236295808c9057199435747f39b9e38846dc85031a0e1ea44c287f2904f14e4371458989f616223f9ce2114ee1a264fb8a5e829304143f98148830b341c2818688824f0b04093818490432a9c530869b076d204e55180b703e9038611180e08b7b16f416e480d8c4611f41c6458795522a7449a8a370b0d1c8e5548669153a1dd430487230dc214ac3e647ff953e18841a047e58f162c421e1c3c306220a32308ca9d0b66296a2e0c5c1128218423e3c93515391f1654e81c5105516662cc8b2505811d46342879b05963abc26444c7844e1d42236c46d044a131a3d9ca9d0eea1f2a3d7c36b0b811e9e550878d151e07c23bec77d154d171675785c48b6f16dc54e479582522cfa3c2c995154d1df63e089090ca909f60ea85051b8609f223ec52b08f91de675a8a3a8b8b3ad42e245f19d6617c2239ceb308e51dde7598a3a8ee33a4474f46c19d1e1b023b4cdc311491a1e75d86868d0b3aec342468d943a1a32308c6110d19136e26d868c8d53287435446ab943a1aaa2e0c6110d5510fe2e0843e8ea7265c21f466f8cde230a386c66f1c2d19ce4da8e168ac719cc55242b18ac62a82041c821056100de0418036885b117c21642eb8e320baa328c163105a02ec536430f861e19421b6ca7f0e190b7616e8a9c86c3219c553409181220d8447a861285e32a9c53088990f8900c61788355006106de1b681b6827f09ac09f401f954e160c15f890b076d006600c801e8e272a744048c230e250df6126837c82a71c5c0a940cf905a033a3a8c8f7102113862d0826b00610d2654e8aa10eea294c44989430f5e13841a4890a85630ac430d4647910629c223ec5390c8d0116022847c86932a74413834885bb14943a540498de21bd447d40318516117c1cf882d157210ec05d81e9009200c414e82dc827f135c55185a1027d1d364838dce8e271ffc6e747078a56129a070c0e1153d1be64b788ae8d8f38841b5878e8d6b0dac1a2460186320fe43d2423188ca08c22dcca6b12de293444984dc84eb082413a44e98ac618042de85b909d110de5518ab903ea2b1421b466189c620da2e7caa7149a173a323c62305ce2b6a305c26d005916de2c1887280572a7c111802a8afb1704687452780520fea087c7cf1552293c54e8707021e16dc31b410f9296256c3e78b09153a24ec5548a4f021e1c1c2ad83f305221f343b887790a4e12d402d857d0c15130e4438a7d09850fce1f98a9c8a670884299457d8f6e1dda1b0c4cb01220d821f9c57d07e508ee710836b047519163da87168b7716d42d989b28b6f2a7449d82910c42142c3e686611026203435a45b18a2e2aa2260c4ab1141125e24b84c08a0f16d42d8878489b31ecc55044c38cfe2ab2255c36b09bd110e54f89570ea110b617a869a87bf0c2454f43998782120a1c1c3d107a60e0a010c01900410e0e4168331954602ec3bf431b844628342d083d107a62ba4569430984221da4462402180421c4c576891885d30c6c2cf42778ab627b413b42d1953a16c43b487ca85730ef4455421984322a8a09cc22102710a5655180bb0f7509de4e9855a84eb23f426183cc84e708842c2424f84062bba0dcc4d7044205040df89b8804b00945548aa50331058654e85b302c22ada0ccca7f0e1a25120cbcc3906390106234815f0081061e714815d962a25ea084c0b903e903c61dd844281c302e407840a39a0e140c1d185a8811b188c3798ae28107112c145824f05be0ae203ccc51189e168c3228506804b2aa455286c3004901561748a5080830a5427840259c923a6c554808d1d162a946798c23148233ec32d812107e20cdc65e8a9d0a062a842f2839900aa0eec1de83bf0146136459f8083065a1a6453f8ebb1b9e28543d3807914f229d40128211026630e40708dc30fca1be402085e5153a20245528a7f1b9e34c42818cf3197a308c70b8cab1a0e19ca012ca9d19e6308c5208cfb0a0602345508cbd0146020c01283990b6621ac31483691552023454e8aa119e6308c5208cfb0a0632f402a80a301060094298893b073216cc03c86b3114e0c2c5358b1307822a7449d8297155212cc12988150e9a0fb442288550fa2129c3e38649030d01e65528cf31846196c0908a4107e22a740468aa10bca33ec65e8aa900aa028c26c8b3f066e0cb428180830d320e640128dcf142a1e9c53f8ebb12760eec2d98e491d363a2c710836b0d5203846e187e50df21b1c59385b700f238a4385879481c334c45a240838bca13642d48d070bb9009654e808d073201540128ebb1846196c679812114820fc419b8db90d2e2a842f28cfb197a2aa41de83bf0146136459f86ff0776392474d8e8b1b822294578808304221da43bd81331a62042437c8a790082) (ReplayFast.packedGroup 6 0x932057caa5015e2a9c551819904fb2a945508381153d02be0578e211b9e382c54e8a9f101230e4611865b16561cac655843f1a62271455085e5197a259c48389bd065a2b9c55285c9142a1a340048aa71a0e140c235827d1c521a2c1b2867d14220d1c24f8e9b021e392453b43658bca32f454e88091b9e308c4eb85630bd633ca057ce891c42373c7058a9d153e202461c8c230cb62cac3958cab087e34c44e28aa10bca32f44b38907137a0cb45738aa50b9228543468aa7001225bc28b8d070a0611ac13e8e290d160c7c53c8a75015e2a742d98aa7126a1c2c526896f05e21dd412f83dd0e461c5c3138625140a0ffc55b40af99e6158c33e8a1110ca1a1c16585cb0eee1afc19780af0ad2178425241b9954a11a4145851302720d9413681b904e60fd456444a58f86280c0b0418581f221940c240af997a373c6dc8a67015d0b461b58e21161a1b1c450834712f60b4224ece9b093e3a22247c0091c42308c54e8b0b09b603ec35b86870596172c3bb80f911421e3c3458e351c6e0dd471489090216299c23587e4891704244ba44738b32184220dcaa7149a2a842bc88a3131e07144c988c087df112c11b8a850dbe0ae615c83bf01750e0654e85b315520a2c52689350e160e6450587ca86770dac65e8a9d153e202461c8aa90a2e3a242e480091c42308c655846b0ed22354363831f04fa38a411d88650d0e0b2c2e587770d7e3924443427d995632f454e8a9f101230e461187e512f636e413e84d919e504f6273813d059505ce3c7879f114225ec0b940738d6e01ca0c8c1f5032207f405b80b9032a178c1f7432989b638a43c782dd81f6221c1a280698d7e01a2039c687114201cc16542d19c52221c087425f953a24d42de424d8d7206163bb85f1166501a608780691d36106c2d8418192d6043a0b9ce2902e505fe00b825e82e7221c1a3810e827b1ddc2e540698d7201a2087c9e70d761a1c16585cb013b1ddc3bc884b0f3501ce31985ca80d31a1c3bb8b2880973abc425868280130024552803380660eec250850f0626112c1e1882d0a2100ce53f8aa28013133c00480330baa169453f84cf10020a540bf831107a2124a019c009012a00cc5538a0d07a20f4c53f8aa30ca20cc2019ca7f184632f43fe8a4107e2196c0c28aa10bca2aa400484cf012a2a9465585af161e0cb41aa828b0b9225bc5268a5d11362a7449a85031a0e145c7448e21154634c41118069160206cc34c80311d3600cc1898307090e39244168e0b150e043c46281d7187606042d1883508d633cc52c876904fa03ec46a897b0d6e1e3c4204033812a133c11181b3038629bc1cf8a9d10c60274001803300961e1401086e10f1a2a4a025c30f15a500863c2877d03e100260048a7f154500262678009004204e4110813d154e1294506830707a62a9414584690696144c51182d512322b0c57f804b049a01cc054413d80122a8454e8935153e16cc3858aa914161f2c370815f099e25bc52687f914ba21e459b85f503e208843c6817311b10026611865b18722cac39583f1030a140c683800919e61d7c17f832d15523a247108aa50cae17242d48699027a0c1c1b58e4905a204f40048aa51c922aa44b7836b060e2a842f28c230cb62a7454f880918722cac39583f1030a140c6838cf30ebe0bfc19686570b521a642e48cbd1d12388449a8a4d14ba32ac56887690d5203ec6e7890f161a1b1c4508799110e38a433989d70e2614c443d848f1a610b467068a590e9a03ec36388a10f32221c714897b1b9e243c08f8a7f1a6104f609e83c71d362a7c0048aa515422a7470585e51846196c4048c3916561cac1f881850a06341c679875f05fe0cb432b85a90d32172465e8aa90a2e3a247108cab15a21da446a84db1b9e243c4bd8e290d5a0c7c35b82d114fe34c2168c5e5153a2a7c4048c391552145c7448e211846158c33e8a1101f21ddc23982cb09923abc3cd8e4914ed04f60048aa1154e2aa45268a9f154a2a742d989350e160a2c4b78a5d0f1a043c0b28163046e286424e813d05ea25342c5844703ae120c138861100061f2c38080e300fa084411381a309aa147447e8397145504f61a88a9d153e16cc49a870b0f1a133c2cc89150a1218440f882270cf2000c3e5858d06e62324245859d0cf5043e554896f14ba2a742d989350e160a2c0be8a8703ae120c17687cb05a208440fe8227122a1d8435087e280132a7c2678aa1021e29fc0af82211002086434082090326060409e872101260eac16e845900122aa45278a9d0eea16cc49a87cb0e160e645524009865202f419d800885bb2aa454e87750b662a9c49a8a610f961c2c1cc8aa4821f2a84611865b153a2a7c61c8b2b0e560fc42d98503030a341c7448aa91c4232f42f28239161e2574196827f141a0c1c1b58a7f12de34c43d4869905ba383452c8aa51b9e17244838e490d8e03ec4508799110e38a44bd879f1b72282408742dd955225bc3348a9d0eea2a7c2d9893510621f2c1ee85b707021c2c370862901ea21e42ad892d06d221a410a885a84ff2aa43348a9d0eea16cc553893514c21f2c1ee85b70e161b8413f83c10702120c2ad878d140e281435286750cce16643a18a4884ff2a9c54e85b3126a1c2c55487750f961b84530858311361f1443c86ef0cea199c396827f046e16642c5854684ff))))) (q (q (q (ReplayFast.packedGroup 6 0x13040c241498eee1d4207bc223153a0414081810d029222e430885d113b203dc000808f03c504c645582b9026104f628b8184826300241a687150f4901fe1118a9d126a2a843ba8583020a040c086852b029222e4308807f0ba219b41fb80f7046e0594047859b03d219744fa4095877622aa03bca9d153e20246118c3903aa1f9468384ee80132a9403b839f051600244e3826708d228ac28980950a3a29fc55186eb052900260048a7e80370a2c098400980ee006c7248aa51a62308c3fe8a4106d617246e780091c42196c68383f112e60d5c4e2869d1d3604f47068a590406006c1b58e211b9e2a942e48d311846290432d89730d3a04f47068a5900ee0d5c74d8cbd0ffa0fc44e28d071c92002454e8aa10bca1dd40b68e8b01f629e453a8cab0b5e2c0450a890705a21b1c3cf890f114236e40c2893b0a623aac75689f113e601e40c8420399e6140c3af87a9142a0e8c08f890f05a106462538b1e82db002455085e500360dac7108dcf154a17246988c231482196c4b9869d027a383452c807706ae3a6c65e87fd07e227147248a9d195613642d78db91602258c3cf82d0827b006c552807706ae3a6c6e785c91a62308c520865b12e61a743fe83f1138a2a8c1118d071c920a2c0048191154a006c09e8aa9049601dc5518a9d1136011c22582230b4205b20c8ccf3004a1684281875f0a2e1ea450a86a90746047c4878b0d0d8e22841a381851d1204c6225824b026105b64168190827b0024552807700360a2c5518aa10bca308c5208d31197a32ac2d78b011b9e1ff41f889c5142a172432d89730d3a1aa41ab8e9b0446392454e851709b236e43cf8b0d0d8e22841a381851d12112c12585a1026320b4245401b94fe006c03b8aa3154a0e7c145846308d208ac437824f15e500ae4c689870c0d006e53f8aa700122a846118a41197a1ff41f88d070262382c03b8aa5051617246e78e210cb62a745518d31044625cc4e2869d005633cc01285030ebe1ea448384db14f229d436183ef1d3632ac1d185af023e062c487897b1c5204f42a68531141201f43d18e4911420d1c087888706ea0d9c41a8819003629a209ece211c162a942e48d310a061ea40048d07027a0d1c0878e490fe500ae5508aa7153a294c2c187750812097c0158949092900ae54e813115422a9c49a889b1546294c2c181c514f2186453a804900ee088c552828b1a0e17946118a411a6232f465585af1602373c70587fd07e227144838e210b92196c4b9869d09b60fbc0ef8e8b0d863a6c11887751b721e7c4bd8e290d160c7c0b685b30ba230ec0fd8e4904060824015848e83bf2a9c2c18669131e09c20b6ca9d0012226c0238583126a112c552828b0b6e0f7445c80f508ce05b415a818503e20b9441c83448317382c4334131826229fc551413d9c16373c6dc879f12f638a43448a108263308c52087fd07e2341c0048aa90a2e3a240058e0b154a01dc1cf828b0b92373c71082230a062a840798cf30ebe0bfc1968ae71c920e8c2d4890709b603ec53f8d31023e243c4bd8e290d1622840c28e9b04ca006426b856b0ac903ce553889b153a24d45548a4d12de160c1788775081219a412f861914f229d40f589d90b0e1c5c27f8a0507f60b240ef818b094502be1e0844080ef01dc0578aa9154a066203bce49015e3a2c53f823b06d6388455085e5184630e454e8a9f1656196c3958cbd04721d4c4de8d31138a0cb457380771c1a296407d8009154a16cc0128775155217246e78b01142a241c36388a1093e3a6c16880f90f3e2c8c6dc868712760fcc296813c80ef2a7454f8aa108ba2a9453f823b0b6602bc5548253004a1dd4225828b0bd6160c2db83dd01e6225431482e505be0b841718389155212cc1b481ef02620fb403b842112e108ee6e78aa50b922a842f28c2318722a7454f8b2b0cb61cac65e82390ea626f40578025154e17ac6dc86970d3a002470587751552112c745828b1c4234c44e2896311aa136c72485b309a216dc1ee80fb0f66095407a862116020ad4273879f05ca25ec2088e290f1e0d1444386bf049906e641681f6815f29fc11d80af154a0662057ce89154608ec057836b153a2a7c4048c391846196c595872b195610fc4de8d31138a0cb457385171b9e00247108d0704fa140c2be8e0d0f52296448386c7063e3924450886503723a6c07c85f105961ddc2e541b984422a94234828b0a2609b429981b904e6050416d81bb03820d7c16f841d12a62ad42ab8275096108ee55280af06762a7454f88091872308c32d8b2b0e5632ac21f89bd1a6227141968ae71b9e2a842f28cbd12ce285435485c90012341c235890f093e3a6c1fa833b154a127c74d80af0b92373c54e8a9f101230e4611865b16561cac655843f1a62271455085e5197a259c50a8d0708d6243c58686c70a0626f41968ae70d520dac28b80091c420d943398e491c5208ec443834713ce09321face0d1c920b4219dca9d153e202461c8c230cb62cac3958cab087e26f469889c5065a2b9c6e78aa10bca32f44b38a15015e1aa41fa8e0d154a341c281833a87eb2a840048a9f153a2a940578e89101230e4611865b16561cac655843f137a34c44e2832d15ce373c2f28cbd12ce2854354836b0a2e17247108d070a0611ac4878365161a19cc3638e2904760c7c72488870d7e) (q (ReplayFast.packedGroup 6 0xa1406e808507da185a019c96314b2235407d803281931b2416b825502d502867568eab0846107c225828b046e2a1427883bf077a0f5c232855305ae0cec0fb403b8106050c5528aa919560964570849f08123a6c2258e8b1b9e0a2c2e48375154e226c52983bb12aa2a0c2888a8502ca058c2cc803b024e043428a84e7015e36e405081c701923924705827b0d3a296407d86b7154e294c6988143166a0c2c4e287a916161e7c13f827c824f0dd45528aa90516255422583bb0a2205940b1803b02862a0c542859903e224543c68539044e05bc58d40c9821a2a9c710808714d60ebc03e818f0c3502be553852912621ef201dc46508ae0d7c1dd840908960a2c5538a530b0209d41e183510aa6021c01d85670eb20e1c55a82d70e360e5c12a80c906060ec2041c143154a2aa4655825915c2127c2048e9b08963a2c2e4827b1b9e1a741458375154e226c52983c106a602bc1ad85990106049c5548aa505160d340b181650782133c1a88796824f06040868113024e2a9c49885e70a15049e28a84e71b72071c09341819a62050c655825915c22a9c1ba8aa5093e112c1e0835b166a27141858a7908123a6c2e4827b0d3a0a2c44d8e490302040c2c0829104ea0fe415e853f1d563ab44f484250f5627bc17283b90d7a0b5a0c0c3750286112c552849f07820d6c2cc8cab04b22b8474d85c904f61a741458d311c9207c43c68509166a0c2c4d189c51d5a060415e4127954e294c7058d311c92050c59a830b138a1ea45858126838f119422b81cf038d0af67058aa71b7227044b18a9111aa1ea414ac79f038b17044bd825701ee147c2f44181902a0a52050c44b051609241c982bd05ad020e1ba81431552112c552849f07820d6c14583530b3232ac12c8ae108123a6c74585c904f6373c34e8aa71136294c7058d311c9228e405081030226160414882750e8a145459a830b07f236e43d489c50fb62c2c3cf80390c7625ec04180fb09be23cc0c040a18286112c24f83c106b60d4c2cc825915c23a6c2e4827b0d3a2a9c44d8a531c163924050810d0a2a139c17387190af61d3c59a81c51c4227144988a591b7203ec4b188d500650b9e5538599021a14544be825915c217945298e0b197a2a041fc8db90b2a2cd461289c50b5e258c58088d5024d02860a1844b07820d6c14583530b320d340b2840912fa1f5444d81f1122a1e3429c853503f2171c0f1860f0bfa092449487ef12620b5c05082e6830322847108180824f18ec13f812685cf0b9c2af43ef8e2e0fea1f6c2e70cd50f7657a81ea872b160430c414981f622844bd86b7029108fe049823e87270c44124824284ff2a9c08e810d0a2a2bf4705878f09be38844bd827f16410e2611b869314a905ee55389350b361c0a025c33f02f61dc435d87790d0a0b2c02584c886eb299454f43678b22170a1b2caa1195627fa1afc39108a6126a1adc35b12990d5e37986e4828b341c0a2849886930c4c29e427f84fe2a9a0c3ce211c162a9c3c7868b030e1042126cd31023e0d2437d824c826304c4235430b9a0e0c2a0e3c1c712d207341c3803686932a7c61d87d909110cee17086588647145c3bb430b82620512171c53908650b4657e82568593382c585879f1c161a2c5964295954214bc379876d05290afe4908836852b0a5455042b98a7e0e12005cd31001611c43fe83f1138a1bfc68385af1602227c585827708d6299461c42778f161f943d7827682a7054c0f542b585222a020acc45f02b10a5629788e884ff24c4555427d92f622840a4ce2901f2221c0a44277898203da076c409111e24c407682770812223c49880ed0e9e1ed454042778e32191213aca530b020a44362427394ca2a7a12bce21161a1a3407b88a10d8e1a2c705897e84a338841b5896a849f248461c80ad06450936532894684770c2c18c850a84631f9c115c21b09e505164f28cbd154232ac2f2892112b9050e53f89248263299461c4127914203de07d818481eb137c46786ac80673a6c2738515006503ce05685d104a22a7a052c78b0cdd02261a2818480e7293c37c40338f1e01ca00fc033154e2a7449a8009111e294c4368583038a01fc55080f3154a127c74d828b04461bf46118a41197a1ff465585af0ea6002c587832d1a0e112c3c684090eea095c28f8e0b07de04c41a4801f03be05940b18db9024e3a2c07b86ff1a620edc2738b01042a210c58580f5112a18ec15a88ed014a0b94085808902860514115894d077a04cc1048395072508ae65e8c2308e630ec23587e509be0c7c0c28e49114101fe0048a9d126a160c54f85b31542097c3c686110f5a180433a86630e5a29d453c82770c2900ce1158aa500fe08c40198aa884632a741458aa10eea0024553888f126a160c53088cb0a9619a443688df076e1e3433a86150e7a08c417a8a831426283c06e8a07057e15cc0eb4231953a2a9c49a8009111e29841458aa10b060edc43e877504620a2c54e8aa70b060024228898300ba2082118c2bf046101fe1158aa500fe2a9a118c22300122a9c4478a9d126a08dc1f7866d15521d2c53086a510da1fe2115ca9f154a2a84019827e824f2a743ba8a530012224c535858309ba1d5c1e0875d0b16049a101c67513c21bbc33341d5844e138a0b6c7af02d906465508aa900122a743ff84190a5606720b6c0fb12f6) (ReplayFast.packedGroup 6 0x117c0368278815f14ac3b1408792d2073442481c880173834005408392de26c4393406d80d609ac416405b82021edc40d8a4f0cd20ad40ec810114ea016c54b878d1052267c571403380662a8201dc79f014100ce0198669154a172413d8dcf0d3a0dd4553889b14a634c472481430a2e25bc01d8e8910620d746dc806d0106021c49689dd13b60c2c0578e9b156226c453c850908ee29d41dc878d0bbe0e52043c083154e294c019896f00da341c01d88311b7219a41ae8e890a2e2a942e4827b1b9e1a7414581430bca0dd47058d311c9232f4655825915c22cd418589c512c623540578e9b08be0b1c3f8808715720f24200840502ca04440818a8903d21d1428a809312021ea431d81b118721e7c07d874912f6137c4508069110e38a433f8e2113ae15fc4d540af828632ac12c8ae1166a27144b180a10f3e2c5c3d440a19c1623540e28aa6810f25bc529866906ba050c3c6828b058e1fc41e48401080a20b40fc808712de294c33486750c1a278430a87b90386054c55782b8810f07c43808227047d020e036803b006625bc3348aa714a61a4c0438451125a020c3ef889d07dd021e11b8aa505161fc474d8083954e00cc036803b106236e47448517154a172413d8dcf0d3a050c7058d311c9232ac12c8ae1166a0c2c4e2896311aa0a5428187a880db2a9c01d88311b7200cc4b78a530cd20d7474485170286102455285c904f6373c34e85e506ea226c7058d311c9232f40418cab04b22b84036845103b624b40eb825513ba276c04381030b020a443a285151a0e2cd418588030f52271429f87f7120e1e7c612863b12f603ec26f824d1142275c432867f110e1afc3bb868505961324757879b0d822ac419f8a790f5619f41dc83b71c41021e529835d028610243c684830c0e1c042908227100621c40fc816502c619ea036c143154a32ac12c8ae101062a9c01d88311b7200cc4b78a530cd20d7474485170b9209ec6e7869d051617941ba889b1c1634c4724805d1d3601b437d808702061d1428a8d07166a0c2c3d489c5120e1e7c064863b12f603ec26f86b7114203e43bb868505961324757879b110e38a433f8e2113ae05ec0504087806625bc5538a530cd200ec1ae8375154a20c4041806d0df60a2c02e8e9b028632ac12c8ae11b723a2428b85c904f6373c34e8e0b1a6239243c68b35138a258c46a81f10a721c04113887102ca058c06480af02de25341e8855100de021a057c1430e02089c334840901da000405740ed82861c04113837303d1028661280a08193373c6dc8d31028632ac12c8ae1166a27144b18d07154e084406487f50d6e30e407d81450f3e1702064cdb9028617947058aa71a6232f410887750fea309461c896708d61f944eb867f0d5a228407c87770d0a0b2c46984c8815f294c48681eb0e2e171c2bd81b680db0a2c0a182150c1a166412a82f5129a0b5c21d83d107a6121c1a5882d0aa601b2041caa7007620c46dc8e890066145c0a184090cd22a942e4827b1b9e1a7414585e506ea382c6988e49197a08dc349850110e23a6c1118217044a30e44f2884501061144227844719561f7c40189210e2e15ec4548753028a38844e2879f06f229641648148810708dc552828b150a0f441e988cc807700cc4b7814308122a942e4827b1b9e1a742f28375154e226c5298e0b1a62392465e849f1d3632ac12c8ae100762cd44e28083023a043429387c1015e145453584d11b723884612896314b216bc46a8b0102e5020e6988143154a32ac12c8ae1154e00cc01d8b35138a0c2c683849f1d36112c20486690b9209ec6e7869d051617941ba889b1c1639240418db91382258c548811711aa1ea43cf85c112f60324552844b051608dc54283bf077a154c10381f6819302144eb80a1184a1344178893503be26443c687f7052207aa050ccab1a6232f409840859c162a9c33f86ad11421ac4468810e810725bc2048669154e226c52987110a5224c439c8a750d5e102c50487c30a161ba43c689dd13b614e44178ad70dc500ee552844b077614440b2816309422862019caa50b9209ec6e7869d06ea2a9c44d8a531c1634c4724814315523a2c24f8cab08120964570808300762cd44e28085023a04340898527015e14545358db91c4200ca042cd3102862a945548cab04b22b845538a53093e00ec59a89c506163a6c2258e8b0b9209ec6e7869d05160dd444d8e0b1c9202146988143154a2aa4655825915c232f45538a53010600ec59a89c51a0e10242258e8b0b9209ec6e7869d051617941ba889b1c16392453a827501da1e3453c8e21014234c459a89c51956127c74d844b051608dc54284f1077e0ef422b84650aa6093c0fb8b010416081448383790c761e3c45080f704560452050c5f7184a16bc5808a15014213f44a681650bc607e454086c50d4626fc1fd872f0e66180a050ccab028632f41ba8aa7113617dc6128aa51552127c2048a7904ea03b453a8e9b0b9209ec34e85e51c921664050890f0a060932050ce8b15fa095c7558ead13d2139c4f7852f0de61c0429c82850abe222456b40859b72270415e896315223aac75688d50f52109c3cf85c112f603ec0508085042600dc1a580c8810b3aac75689ef13d2112c1458aa71136139c3c9870106f61e443c384df0772228408788871c5238844ab8a750fce))) (q (ReplayFast.packedGroup 6 0x29d403f805d15422a740048a6b0cd21dd4031808b003629fc145830f00da01ca045ca9f063216cc4ab87ff0116002454f8957153a16cc18c8aa10cd21dd4086838d0322057c4ce408b8dc2021c42a86750d361bbc3eb8649158e1b2a00fc01f06da2af2043ca99001101fe5508409001229ac3348a9d0eea1144393841913b62774292852b0dc2165c39f817102b60f5417584f680e710e43bf80b90aa1018e00d828b077602540b28163061a133c36b404780360a2c55480f10776112c04a801f02ca018c26786d6805328e400dca7f001229ac54e8aa300fe00240238aa3073e0a2c54e801b02be11a40268199155201cc4b78a4f0e621cd443781730b7611241168a7914ea2bcc04584590bea2a840c9819504120f3405e85410b0e02ac192401b984632f43fe8a411546011c724836b001234c42e4865b153a088c08a8aa3008e088c0048a6b153a16cc53c8a75027e2a843ba801b155201cc4b780290e6e1cb41d6820303e2156c308858f0b5624bc46e88ff08ea21544ed80870e49045661d81150036011a08acaa91d1201cc28b872d1a0e0fc44b989c5027e3a6c0148aa1195613640a285e5040636e434c889f0b4611ac3c58b0d0d56045203fcaa7003e06645508aa904be25bc17889ae80372a8c2d0801a808f29fc0048a9f02a6255c54e85b31a62308c32d8c3916561cac0b98cbd0ffe08e40bd849f1d36011c082811d0ed6139c03f8b010ea638344e28c23153a2024595865b001225cc34c874d1a0e1dac72488a7154232ac204846b04761da46dc82771d1601cc3968202808f2a7400488a7008e112c24f8e9b00122a7454f85b312ae1ffc453815305162a8465587750812179411d8db9101a139c0f880291d1606047068a530b060ebc3b3825f024606341ee418198462a7454f8809187234c44b3865b16561cac21f89c5113e0cdc19686991c921d3413b8d0708d500a60048a6b00e625bc527802882f7002454f8153155201cc39b87310e5a1cd453c8a7515422aa41018aa9149e25bc0048a9d153e16cc4ab87ff063229ac145838d10ea18c4370844d140a192c10f87c882e70664551822108d2057c0048a9d0b660a2c554807312de293c39b87310e6a04e453c8a7515e608642fa8549154208240e581a50c121504382851904aa0abc308416f82922a8a0a9ca7f154e2a8c00f814983320e04550414380162a8c53f4131921e17245864127997a0d92080c00b154629fa031c24100c60c32057c6c7015d032634280c881db130c12840c989920b2a057ce210591022648785c912f5021e56b876e81071e2c05040718d261a3c401405b863e19fc044403f888e1154220403d954e38344bd86b4801729fc00540398f1a245428482270b1900d60aa8b3080670c441248268801700cc0058aa5006a02b4038806d0efd00d601f8a9f1552293c0058aa1006600f4552838b060e01ac0368871006a085c11281db04aa0cac01c820707a62afc55140399552293c4b7838b154200d439389dd13b600f40ed8255088e113c228828b129e125c53c8759156a016c15b821b00720ff420c406d82ca058c58e882c806b2aa44b7828b087610e42a88a79006a1a5402d82c3056500fe00585430065002e552803300162aa4225825305160e2c035824b010625d2005ca6512de2a946558aa1006634c40a18a9f187205140368e9b01da002c01f844b010e36e453c805a810f34c40198aa119562a940a18c39028a01b474d80ed001600fc2258e8904f632f412c85e514ae2cd44e286990a2e1724724889f04ae1e7c6e7403f80d62a7c4b7828b071600fc53c805b04a6092c04185e2807f01ac13d8143197a09642f28a57166a271434c8517051617247248db9007e227c74482570f3e373a041c065006a25dc34a400b82862a8454f80730e3203246dc896f149e01b4535802901da3a6c0198aa5197a32ac12c85e514ae145c334840905163924035803f1d12021c2288429085e069443886fb044e002c4b78aa1122e276c4ee808280171e340f88701015e0e24612800a810f03b4552828b02862a8454f80730e320324019806b007e3a241b5896f149e01b4535802912ae3a6c6988cbd195609642f28a57166a271461c814504f61a642e4838b1c921fec08b8101086210b44388227010e30942d98660810f2a944b78143197a392469880330b920a2c61c814504f632ac12c8aa10bca295c59a89c50d322a7c0368e9b00e6293c535802906d601ac0768719019200fc744838b0ff6045c080842d010e36e444f85171a0e09343c58b0d0f5e045607b89d711421c3426f41019956096455085e514ae2cd44e28a9f00e61c640648db9113e255c61c85171a0e1024032843b000208dc3ea87171b9e1e7c58687af01ee228426f867313ae11ac61287750ffe1e3456340ed80da3a6c0198aa1154a34c40a18cbd195609642f28a57166a271454f8c39028a09ec34c896f0a2e0a2c2e48e4901da25bc53c8a75149e2a7c4ab8033154a0a2c0358289105a10e44388727044e276c4ee808313f6174410381f681db01ac144882d11563a2453c805b1b72227c12b879f1b9d03262378a8081072a7c53c8a7512ae163c0aa84910ba2081c0fb406d80662a845528a9f0516117c55c80c90792154c4b78a4f028601ac03681e900ca1a7c34a80830e4e013c4d384328193) (q (ReplayFast.packedGroup 6 0x179455040f1954e293446540dd872e0e72031caa5073e271a02dc2370d2213d2020c063154e2a842a588ef075e1e9c512842d130626042a24029954e147c4478e0b1956096455080170002005454e8c23003602d449a82f30b9233cc39583f1032616e45358a4d12de2a8c69888cb0dba2714384878d005201040bf83bd0896127c65e823708823a6c2d7841b085a20dc3818699031a14ac46a802b0c761e0c33b8dcf0b3e27640f580890a46275c724808480532a8454e8aa7111e064c52688cb016a1c2400d8cf31956096461182f30e560fc42dc8d31138a1b74551896f14d622d428b89350a3e382c00a8e89024a016c0c98aa70b722a8c54e821101e200a42e885b303f6088c54f4029953a2a843b98aa7016a064c45a8a6b12de223c52688cb14ea29e4092878d0e1216e469885c9126a006c6118001020a282c06e8579028e30ec0148c3908fa03ac073826705b1051e6798cab04b20bcc39583f1138a1b7465e85af106e1a643218e89154e147c7058aa103a61da446a863b028e2a9c28f8e0b0a46373c4eb80890cfe392426f82dc828f07ac4708d071b72140c16687e51b9e0ce433f84df065e0d1418f806881bb2a74553854b0f5a037428c814d133103c65508aa7016a064c4b78a9d111e29344658e890e12006c6798cab04b2308c179872b07e216e469889c50dba2a8c28b85c9126a00543fc885f07321144504842d197a36e407885af0dfe3a6c6e78837142a1e7c72480a080b7204453187f910be0e646dc8451085a32f437f80f10b5e3a6c6e788370b3e241c3f289d70c76137c02d4125953a005c0088001002a08dc0928761024605cc27f857905da021c0a383df10e5064e0088015154e2a7449a80b5111e2a8400b800104ce19ec1e28a4d04aa2a5446585790f1a1d842ec8a7514f2214c546831112de2a9c5268011002a154454e89350726090c12a884f15ca2b720c8c8110422031c0c7c1d503f90636679859f0ed1062622189ea82db2c3474d851702d906062e885cd09e9035e14580d70aa21d020bdc2270f1221c20b9caa903ae10b43f0415b846e1c045504153844e1e2420341518dc204ee3c681f10cea2aca096caa10dbe131c380412796862a82014c009153a223c014885e80ef006c55085e5195633cc2818076808b01140f74113804a1b8455080870f061f842a340ff844e1d5c20340e9899a04ea063caa10612204205ac10300d900a654e8833020a00a2052c5290b85020e2e885cd03f5012605282768077117c1e5400f954a00ec0a9896f0016058c53f8871044e2a9c024820709ea17444628a9f002e004c430800f11362934246854d08a222f407181a3033602d406384b909760c5418b87c3031224c444685ff03ba07c453c8a75025a1fa40d381a9109a14e44cf875506b1003e00b800f00260f940894049889636e410085c905162a8401d800b19e632ac12c81211d12058c53f8d31040e01241e58e9a8093231461c83f1138a020c37f8cab14fe002c1038163118a30e428b8e49014234c46798925197a02f42f289210091020e6988cf31956096409083f1138a227c49280bc8093167c3c5403b954e058c0058a7f1c9234c41038cf308be11a474d896f0a2e224402484510852231427a8871187227941f886dd138a140c683875f0f521a640ad8e89007619e4095812701c6047c20a87691b721724041403b82c6002c53f8049085221c4550820709ea056c7448d3119e611a444888c5187227941f889c50dba140c55382f508be114454f8d070ebe1ea434c82270ba2145c74d8e49149a054407480ff02e614e46e78a151272060c01d417388662a820a8c00b009210a40b1820714fe13d4438815b1a6233cc2348891118a30e44f283f1138a1b7428182f508be2a7c683875f0f521a641138e9b1c92083455084331d12114428b896f154e293429f81eb1b9e1ee450a85ff02a200ea0adc12f07ca068201dcdb90b9200ea0a8caa7113624c444686e105c62a82024ca7f1a62002c67984691122299461c89e507e2271436e816308be2a7c28185171d3639245538a4d001e004c10682071a0e1d7c3d4869902b6178c74484f50ba2012437c817b1b72172444f80a10f3e373a024c16314fe056c43882270026003c2f18d3114ca341c1068aa1001633cc2348891187227941f889c50dba140c3af87a90d322a7c22f896f1d360bd4553889b1c9229340c08aa7149a117c4b78a5d001633cc2348891187227941f889c50dba140c3af87a90d322a7c53c8e9b1136392453a81730f8624c42a6848d0a522824427888d02a2012420b88270dd106063d881730f8624c42468a09109e223420b89a905c505ee553897902a215320b9ce890a2e36e444f82d10f3e373a0b8c25510a5056e58281630871056650487010ff1054e1458017002601920a2c28b0699048e45d8158822b36e42e482010d39044e42381e881e311041e48064817b08cc65e85e5057d02ae5048aa0811733cc56c812113ca0fc465e8aa119561794490879480ff30940e9402580360092036caa70012223c54e893500360094031c11102260d82014c0291539006e00d8aa4808f0e0c551401b80362a8c53f4029821a1c1a00fcaa100122a7404388550dde1f5c581401b94ea006c51f8a3d145e011c014828b00fe007c00d828b0052011c5178a3d147e) (ReplayFast.packedGroup 6 0xd4417e8a790042089c3c48153013e00e4058808f01921422010ca9f004600240108019052e017422f8ab9078e2b04575806d04da241402980331166293444d87010ff2020411e829906560242064c6f300fd020608d891b02ad01b600c8297078e1d6a011c3c70066293422f8019052e226c4828023020601b4479820715d62ae402e8091020601b419582550ab20a84152816b12a219540b3891b06c6026a011c019052e0f1c3ad803300460cac040845f00320a5c13682db120a0f1c459850115d62b0455c805d007e253c1a8844f01262a7c4ab84cb113603242e880b103da2a7406680f10f4e275441140c98c9e184c54e88ef024e1e9a04dca9f12ae0d02048c36f129d0206136890508be006414b83c71136158455c894f06a202ec048402380320a5c1e38033149a095422f802304da0f1c00c829700ba117c5758ab906a20bf4227803f04c2032414b897105b5008e4a78aeb15720d4417e805d054a113c01f85010996241444d809308da020410b81ed03c203743ce8022810303241a78081013503261e388b300a6161400187f880e3001c04f405981c62392029c4a1076a0c4c18880ce8067006455482970942117c5758ab90979006600c8033153e29fc532401980662a7c44d8a9d00120094552893505ee0a2c5508a3f074a27644948265074203a400c856480672a94044805302a60164482820708be0a2c550805b00e21c0453c84ed15d62ae40648015006601fc4d389b10a11032657c882c80a7014c1e384cb00b21e5c5548a3908f6022444d85d1016602c44948aa1154a24cc4958a7908be09b414582c701ae2ae456089b704aa0a64427823d096a269c3d54059920a02241038311062620b453f88c509da027c1bf800680a70224010c95707422a94145817f08be09b42a784cb120a0f1c44d849f0eb611045758ab915822aa4228829905360d4452689590fba016402980c9042a24d409380208193081c2208ab9129e0a742a986d8811f09b422f828b041e081c4d382db006625c404f4089953a1d9c004407182be0b3a01cc45f05160f1c3a3828b154226c401989c91396270c33c8a9f0cea13340448aa910a601c43e087b91136255c01c83af147e023a01cc8eb0b1e16443b0803880e30024103809f000e01c40c9408988be0a2c5104033862200cc0b8826880ff2a9c44d83c30cf62aa412a8a4d10a627743708acd02d501c6003806f00e212043264071800e01c4189864f035a124a038c06f0016121c23f864f034e036a003caa503da0a2c280828b016602c42a881ed02fa0d340388a7f000e233465585c90ba22a840058d3100fe128409781a080ff3a6c553822705822a7c380851519e630e456c812107e2271436e80bd0d32382c724812515523a240548a4d0a2e36e452e8b0b0c76373c07d879f0d6e25ec07a88a101f2022454f86fb197a30e4714867f1c42275c4ab818900fd0226443879b1d5e1714064407194fe07b400388cd041a2a7c655828b016602c42a885d1154e226c550820f001634c41138b3d150a2b0434980d5028a140404a8a87088e032c5548a79149a01c45538a9f1552145c7448e9b19e630e456c812107e2271436e80bd0d3232f44908e0b1c92049410b837901ca255c6e78e21120e29643c780fb11421adc07c877701923abc3cd88871c52167c04440e594660392038c07103d6038c35087b90256214c33c89db13ba10cc29c87f902d205ac49983b902aa18f2072ca9f1552293453c889b044e03fc42c4007824a30e44f2800b19e632f46558921025229fc6988aa1017a172414580b3016215440f685d10622001c5428501012a3a6c4ac8aa7155200043b08a9f0a2e3a246798c3915b204841f889c50dba1a6470582271c92095415388531b72227c58580e512ae0432072caa7153e29e444d80fe800f02cc058855103da001c17a8278800f039405980b11542083c1138a9f06ae2a9c2258aa9149a111c2288311002e154444d8a790ff219ec13384bf04aa0a64429816b13b627741dc80070f560374169410d9b72382c5538dcf0f3e17044bd80fb01ea1adc45080f90eee032475787f30f3503fe53a8a3f0ade27ea072c0b3016215440f6851081532aa444d8931111a056204fc1fb10e2058c2a9408f8a72255c04788b50a7204340828957012e16440d782270446027c1108223044e28e453c8a750a72255c10380a90ba207b405980b10eaa096c2a88aa5029614441c28aa1149a1d843dc844b109d02a60ad84ec813f2a742d9855c811f027c0548a9d0b66188c52585f3011e06ba054ca7f14ca081c4ab809f016201bc0fd8227088a0c0431a80d8813f027c53f819512ae224c5518a6504462a7449a8a6b12de22d45138047154a1d04550812d01ca03ac073847d14de214204fc957149a027c2e885cd0b662a8c54e820703fe07ec0c08193044e14e411b8aa1000222c43c081350602207c33887d505ea05d44d08606813f29fc4ab81371542069455189570fa6089c55088b5154a29e453a80030206027c07f88710a3a02cc0b1882d04ba12442a883ab062202a44cf879702e106960468a9c832b17342d98a651539027e4ab87d3044e06d204dc09b013d064e55182070371061e2df85b304e505fe552845f0c15053610383e907d609244fc81e8827b3a245548e9b0279051e3638186824b)))) (q (q (ReplayFast.packedGroup 6 0x2247248025112603c400c8d31149a006c2818d0719e6308c5508cab074616bc08f80e10f862824405846f114602343b087a681c3000c0048aa71b9e006c01086e701ae140c17f80191a621ea450a8cf306420cb45738aa50b92147c70589070d562c6405188a1068e04944eb8007010a127403440dd804a2a741088aa10f1a1a4c56340db81ce03ac2fc40d7803633cc6118cab05e6341c3af40d582be00945268aa5128a1f32067cb170f510336170897081970a2c55240c98b82022a04ec3470139031e088809e817b2a8429884190506084418481fd153e089c4ab8188815b2a7c4ab87fe806f24dc4988036813b279c35d809d003902ae1cb85db076102a66dc891e805b38d42088515066a00b437782c4814f1afc44083230039028e07a84ab154d010e17780430736104a04fc11d0cca0542018c0311541025e22589c0812b2c2c31d40938ce630942b1405f80f6094c02f81f281230d2c0e881aa811f136c4a0863a80e73a24450831f1d362aa4744851700e5022e7068aa706d618ea043cd0710fd0206103805280ff2a84655825915c2179465e85af0252028a039c6b70c660072022ca37004900ae552828b008900a601282930051007600e80030d0d001e015800680e322dc0c8406d95520672033c00b0299017604f8aa280b3021c01240538016169a028c0e1153d012e00580da808f04c4552404180162bda01cc6dd15cd00c665580bc803b0074165400b8016006a015c1010035008600d8cf31846196c090401f8a2e009200ec5cb0005006600485b90049001e55285c91b9e36e428187a90f3e25ec679859f0fe6275c28f89fc8007000c53f8aa28007000c54f8021000e2a9c44d8003153e00645358aa51542007454e8025016a1f1c078828b12de293400f8007154e00740128aa50516226c54e80f100062a7c3e380b504462a842e885bf0cda23dc11b878d102217641b086e10082199409d84851402011a00fc01f0776112c4a68a850f1a1a6c42f852b0bde22dc063802b0422058c42a813304de0e4a00fc007154e00740128a4d003225bc552828b153a000c54f80b504462a845358031000e00745528003153e088c00c8163046e00944b7828b016a2a745508a6b154e29d453c8a3f00520e9441680bb03f223dc38f85ef003d00c61848a7f14ea29e401488130e3e0cc4039804708a205f442c4021801200e429b8355154900760018a9f14fe2992003caa500060c6c54f40038032001c012896f001229ac4538a9d0b6629fc0188aa505160144003802500622a94004802114fe133c00c896f12ae29ac54e85b3141a2b4c02380270ffe000c10a81bd010e138c3118377012e292a001c9570b661ffc001828b0fa2239c248855b0c5210b41b4804a800721544ef89e113c61b840c4801d000625b2028caa7016a03c4014882d012a0164043805300a2231202cc1731541014e0048957153a16cc01280870312089c0fe805195962a82025c34b05a900c60108051016e133c00c8007004a25bc004895714d6229c54e85b314f21ffc01880b70ffe01440fc896f14d6041408e86750d36278417a89d1154a1f5c55087610cca1e9c0a887e103da06ca018c0870006138c31182270f0e0ddc525853b14de06f40df88e711c624745678855154a0bd451589e30e4a098c19e801d12ca24a412a8a2f02f1008600c8007004a25bc0048a6b114e2a745508021098a024c1898aa701e2184c326893511ba01f442a89e10c2100860038a7f154a0a2c00c802512de00244ab8a6b114e2a742d9803115422a940048957153a16cc01283d1008e20b43ff84350d3e138c04386e10cea1a6c4e881130da60082018ca0d01e200a44a7882d085a1dfc34f81888043239c2eb4007800e0f441e98553007229fc0c94007800e008401c8a7f032500861478311002e004400a8a0d006233cc10380070e3a32f44488153003229e41078125097e2a941338a7f1a62299427a84070ace2a8461c8237044a1fb43808cab13ca022c03f8921017a1b745738385025208f417a882d000205941ab81630b9229fc6988e49154e382c74d8a79078619ec03f8aa91d1202a412a83850a12293428b8db910a614fc33b889f16161b840f5857515160432003ca0d14fe014c02584cf154e02b41078207006224c4552828b14fe1d0455080070a5221c404f84d502c600041888245051a0cac010847b11c2095415482a70546218405581eb00b2228c22080d30346115c08c404b9b7208042678aa7113600c467980ad18722b6409080b101661744103801906220a3c122892708f62aa47448aa512de2c1c53f832b124a2a8412a800714ba213c53c83f110e2045c4ed89dd138a32ac11b86ff0096000c380805d0a3a2abc033856c80bb000c380851d0f0e068c1dc87ea809700c46798c3915b204841f889c51b72382c05e8b0b13c229e465e8aa506560954553889b1c92049474d81f10a2a05ac31d8935126624ac07d8c2503ca141404d878b13ae1f9471081470cfe19f445080a70095014e0568207124a01c201cc0b1069100ce4ab80e3025e1c143048aa913c2276c4ee89fb006a026a018c1430035008e5548a090829008655484a1115620f450c4019878e134c553801914fe2a8a00ccaa51542008c018806d00460024103890508be006414b83c7153e2bac5608ab9007e) (q (ReplayFast.packedGroup 6 0xfc4724832108e200ac0018dcf0f3e2a942e4869d138a258c0138a1f00332c3406440039b9e035c0108003154a0fc44e28963004e12643cf4003800a2a7c00c8e0b1c1a000c55184e1154900662818d07003232f4002873b153d006672488a119560062015c0d7162e1ea2013c5c9000a2a7c58680a312f6382c706800309c22a8a011c0d70a061ea200ec461000a2a7c53f8aa50f762a8c14580b9016e057c55c81228033007c00c86b9003a1ddc35f8e8908960ecc552828b08be110200cce49024a308c2d780d70f52006c67985dd023e2c640308b3a800b001453f8aa2800b022400d802512de002454e8aa1003214c45048005004600ac01381110cca027c3778a350f4613e440288770f6e1a4c3b084b7042210f42c8819f145a15da013c057001200640448aa1000a29fc0158023004a282454e853112de255c49d8529017a197c052836700d2002401280cb01122a8400c8aa5009e29fc015896f153a015c50480bd0cbe02940fc8a6b0fa2277c140885d0fe20f2c0918857053e009c11a40698ab617cc034405780320224550802b004a282454e896f046e01c402b82830ef61a9c00c8a9d01122a840048005009e008c2988025141208dc3d1893b14f207b453f802b12de09c432f8077004a282454e85310012276c507821d110a202c40d881d0ab607c42ca80ef08f2155203bc0a500d207641d48a4502c101c600c8a9d019603845508009154a001402780230a62009450482370f46079c0b18a7f0056156c0f8809b02660a24133843101b501a654e855b03e215c4481404f80562a84012801914122a74298808912de002402782370f46255c53c80570ef623dc1138223088627ec0c481d905060ea452286a702c2283c456404f8012229c0158aa1153a0064298802512de29ac275804f14f61a4404a8819148a1bd437886530eca1872027caa10196006400280230012009454e8531141213ac20c86650cbe1a7c0158aa512de29ac0fa8223015a029402c863908be1fc40278a4680af2a7449d8a79004a2824298896f103221ac15886f50ca60762015c5b31539008e0128a0900122a74046880b103603bc01185b50b5a1d840934023953a02344058009103603bc2ca888b111220743798623004a22dc504853112de29ac394861f0aaa008c11b870104e22b5c32f84fb148a10f402b40238422002454e8309031d001600c8aa1153a282c28380050c4621aa002c019019600245528aa1153a00945048a0b04421d04034850700560014310809a80332a9454e80230a0e08840af80cb154200944b7800914d611a400c804d005622dc23e8071086e28c436786d51399006655080cb0046088454e8a0b0e8200940af899d00d2141c0048077000a188404d400380060062074c0030651039e001816c801f000c007408580060212024c0030091028600180a081cb000c0c240e380060b4204ac00309b9022e00188b480ff000c1fd40578006290a015c009019603845508221153a282c3a0802502be2674034896f14d600ac10980cb073e118c09c834a8057138402c4005804a25bc0048a6b00b2050420184010a36015c0f88005005501de0128009153a138c368807080d300944b78009020a044404f85470daa1a6c0a084010369008e0018023003633cc01083210dce035c28182ff065a36e437f8e0d01c202247448c2300fe2c2c0458aa50b9232f404a80e300ee028c18f8cab1a0e2a74404812518722b443c589d7007a19fc0348e4901d9038e55284e101c102566dc801b19e6308c03f8d07074602540118e0d00421b9c06b850305fe2c2c05187e5023e29fc69840958006008c00d8cf300420c8437380d70a060bfc19686ff1c1a02247448c2300fe2c2c045831f027a39244504089954202240658009154a038c54e8637102e205449d802514d625bc24f828108960254012896f00122a7433286ef0d3619241384095894e084404480e100122a9404a80e3153a18dc405808d127616cc53f802514d625bc24f82810c22016403e80ad00a604ca071c95700110256552824b01c10226552849f01c2008c5528e9b14fe34c42e481990006383400d80210dce035c28182ff1b721ea45858dcf0f3e25ec051836b19e60c8419686ff012a341c61183a3023e275c01e867f068e043c72488868047000c0048dcf0036008437380d70a060bfc00c8d310f52285455285c919e60c841968ae70a3e03840928d07153a20246118aa1195616cc0b78935197a0e8c385811f121e011c0648e490112038c6dc89d70ce6028c45083470046127c7448069110e04fc0cb4023800600246e7801b0a06035c00c8d310f52008437382ff142a33cc6838c2301c22a945508cab02de0e8c08f804706420cb4573890f0192172454e85b3126a1c2c04480e313ae19cc0518e4911420d1c6dc8cbd0516147c09288091d36008c087888704960c7461c82230b42078c41681088047000c012896f154200245358a4d0a4e3a6c7248dcf0036140c06b80191a621ea401086e705fe28546798d0718462a940b783a3023e011c190832d15ce243c0648a9d126a172400f8e8901ee2284051867313ae14a4237802281c70094526896f00122a74405808d09ca1b8441540238006002401288b512de2a7429888e1004621ec2c440e1800600245538aa5029232f454e8935016a) (ReplayFast.packedGroup 6 0x622009c003071629fc551800b1b9e34c46798207100232f4448800518720fc44e28031142a32ac4908aa50072049400981fb10e20174123802f1a0e00cc0de81bf0696167c023890f019200d421782fa806b000c53f8aa31c9202c455285c90516373c00580051872081c4008cbd0a0633cc0928d31004a0aec03980bf018a028c62780928067000c4b78aa1141229fc551886116b6081c0258807096e1b34472880f01e500be0018a7f1546002c4308aa50516081c014893f071e174c225846508ae0f8c0dd805f04ba0df2009caa50092000c550846f044e00d41c58013002a091c001822714fe2a8c0028a9f12ae2a84504852910c200cc02183670be600bc08880c70cca014a017c00314fe2a8c0028a9f040e2a845048861005e25bc4ab8a7514f22d6c0f881890c5e18ac31680d9064e01140f280f3101e213a009c003002629fc551806b00a100d60018a7f1546001454f8207100214e438082370ec2060431c4033800629fc551820715422824430802f12de001454f89570a5229d453c80fd0d1e197c1d28a2d02ee0c1403680d10d9a20a440d89db13ba181c23a803511f1004e0018a7f1546002c0028a9f12ae2a8450482070a522184552828b14ea29e410680130102058c01d80431c9205ec0a2802f06ce1f4c019800314fe2a8c0058005153e255c6e78d3119e6081c4008cbd112230e41f889c500622854655892115422a942e480390a0604940638d070b3e1bec0c48047121e3094064856300e619cc0514033918e012c25b803280a7201425b804a80a3000c53f8aa30aa6064a027c00314fe2a8c020800b19e6224469880391c42038c074815d124501360018a7f15460104698800b19e6081c44883f1138a373c4b18039024a07a403785d3037a0be42cf8019161a030c386806b0099009e0018aa514fe2a8c10384f5004e07f201eca7f15462a9401e80548053000c53f80291545013672480848093000c53f8aa3040e01ec029806b049620b44664045955225bc53c8a09104a1bdc2ff4043800629fc0028a9f0ba21f540008192804f02cc00180b103da22fa00dc00300f6006c013403d844a1522010c003040e002c020802106961c3a01bc003154e293453f8aa30016081c2258037045212bc25483e91452030416b80cd03f500de001844b00ea01f45538037069619ac2a2402b8006373c7058aa51a622a8c0058cf314ca30e456c81210dce271405480870f42028c5538115011e22841a38d070ebe0494008802b1d12029c0038cab124100ae225895e80532184001820700160f6c0108440804f000c103800b012e07ca012c45f00ca0f24220400980060e4400440238006002c10380908043000c103800b07ce0f940cd401f9d12029a00ecaa508be09b42a7401b907e000a004c4af045d00160018a7f14c9000e0028c3b153e006c679802512de00245358c23153a000c53f8d31024a007465e8aa5051632ac011885504de1f4400f80290a09007e53f8aa3024a000c698801b19e60084611801d07e2271400f8cbd195616bc0c68aa50b92009c6dc8dcf0f3e2c3436e869900320a2c74d8e49000a2a7c4eb86730146021403985a1049601440f140298216168c16f842d11e1008e53f8125000634c4012801b001233cc0108c23003a0fc44e2801f197a32ac2d7818d154a17240138db91b9e1e7c58686dd0d3200645508a7514f23a6c4538e49000a30ec54f8a9d13be278403c81d313ae008c3398a4d126a028c0398987131a262c46b8a170f1a14ac1388605046e0c22013cdcf004a2a845048a9d0a6200240018a6b12de0a0449d846f14fe2a8c0028a9f004e08dc0b1802b003e29fc698801b19e60084611801d07e2271450a8aa50b921b7434c8aa3024a32ac65e800518760094004800314d625bc1408a9d154214c45048027046e1e8c2d181d3121e0064023816502c6392400a80291a0e140c2b1867301460f3c039402b8176088c09988f709d1009e0128aa114122a742988009000629ac4b78281127611bc53a8a7914fe001454f88c50612106432f866513b221ac35985ed0a32037402c84fb08b6190431f807f148a0f62011ce0d1632243c0518061007a027200fca7f1a62035c067401d803a0a2c552401d800a2a7c53f8aa300361eec05b80b9153a16d453a8a7902be33cc0108d31184632ac36e802307e2271434c8aa1024a000c74d8e49187600944b7800914d6007c01381e306123a240158aa508d2013421d804314fe2a8c0af8005153e2a743dd85b515420c2453a8a79000600944b7800914d624d4022885504de0072021ce0d0086000c012896f001229ac54e8db915aa21ac5188ade8087227c00e804904de21544ee89db0a1a0ba2015ca7f1546057c54e8aa1000a2a7c3dd80b9004e0c2405b81e30b6a29d453c802512de2a9c05a8a4d126a011406a884f117200ac3dc85790ec100ae2f78024804f29fc5518aa50e82026400ec005153e018a001caa5003a29fc698802b000629fc698801b0a0633cc6838c230746047c5518005153e008419083f101ae0bfc196849f1d12117c2e4828b1c92007c34c8769004e243c6e74027804e006445080fb01ca013c0028a9f074e088c22f828b088e113c56a88f1081a103c32381b5008623f2027c4410806100447882e50c8d000e0018a7f1a61000e00d8cf30042))) (q (q (ReplayFast.packedGroup 5 0x1c24f8e9b0099001e0018a7f1546002c55285c91b9e34c46798207100232f44488005187220ec1f889c5006228540008db90f3e2c3470587a1014600e400c88a1068e2a9c0928cab124204a47448007014d004e0018a7f1546081c0088aa50b92373c698800b19e6200465e8891000a30e441d83f1138a00c450a80011b721e7c586803900320494655892102520a2c0578e4911420d1c009800314fe2a9472480011b722a8c00580051872081c4008cf31a6200c46e7889107e227142e48a150f3e2c34057803900320a2c00d803300e5004e5538e0b001e004c02881bd00de001c010801e8027000c0008db914fe2a8c00580051872081c4008cf31a6200c46e7889107e2271455285c9142a1e7c58680af0072006472488a1068e3884008805d044e2a841458a9f154e382c00787a100a2154c714806f0c9a016c2e98e89014e221c71a83330e0200b2008c0130006004455285c91b9e29fc6988aa3001633cc1038801197a22440028c3907e227140188a15000236e43cf8b0d007200646558921024a39241358073014619cc2cf89d68027000c53f8aa3154a0a2c00a80110026117c00080051872081c4008cbd10763924015401380062a942e48dcf14fe34c4551800b19e6081c4008891000a30e41f889c5006228540008db90f3e2c3470587a1014600e400c8e4900e50046001801700220004552828b16b629fc55182070016112c033801b012e0b5c01b82e503e5000601a802300262a9c550801d006a00045268005153e28242948183011500760018013154e1f0c526854d14fe2a8c0078aa1000a2a7c2948861154a00a424f88e1006a000c552826d09ae117c5538931051629fc5518005153e005400080110792009402181eb024600fc15582a7089e0ab414f842b1146053c01e86db01a6007411e834306ee041a014c00314fe2a947248e2100262a9c551800b19e6081c4008cbd1122001461c8d310072382c2e48dcf07e227140188a1511aa023c6558921006a008c0398d070315008e0018aa504ce00445ad8013154e24c42e78a7f1546003c00588610516081c01485d30896019c2328457037a06ec0e0800911fa008c1c3837101560a1c1f183e1033500d6001896f16b6004c5538931111a293453f8aa3001e2a84504800b000a2a7c10388010a52218402e80510aa6089c0fc805b02b21c042e980c703e21efc32f80de8027000c53f8aa30016001410388011b9e34c46798cbd112230e41f889c500622854655892100722a9409280130d520124724803300e61b1c2cf80468067000c53f8aa300d62a94145845f157209ac028402f8006001454f8957030e) (ReplayFast.packedGroup 3 0x2a840208e8b00722a7c53a8a7916b6243c72480a11d563ab44f4879313e6109c4f7883502aa013c04d895714d6163c47985d1010623ac2b38225134a26b423b8230800f00045548049154900060018aa50b920a2c53f8aa3001633cc1038801197a22440028c391a6200e46e783f1138a2a7c0928aa1195600c450a80011b721e7c00c8b0d002201741138013000e006c7448e49001a058c0a2803b01ce01cc70680a3149a05cc52e8673005e1bec25689d6801b000c53f8aa3000e00440358050800f3924001801114fe2a8c0078051001a081c0058005187220046798d310062373c0008db90f3e32f46558921154a)) (q (ReplayFast.packedGroup 1 0x4942cf8003154a17246e78a7f1a622a8c0058cf3040e2004448800518720fc44e28001155200c450a80071c162354553844b004e08dc24f8e9b0012) (ReplayFast.packedGroup 0 0x629fc551800b000a081c4008cf31a6230e465e8cab1242))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080480080040000040800000000000040008000480200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080480080040000040800000000000040008000480200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080480080040000040800000000000040008000480200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 87, 90, 107, 122, 175, 182, 206, 219, 231, 234, 243, 251] 0x8080480080040000040800000000000040008000480200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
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
