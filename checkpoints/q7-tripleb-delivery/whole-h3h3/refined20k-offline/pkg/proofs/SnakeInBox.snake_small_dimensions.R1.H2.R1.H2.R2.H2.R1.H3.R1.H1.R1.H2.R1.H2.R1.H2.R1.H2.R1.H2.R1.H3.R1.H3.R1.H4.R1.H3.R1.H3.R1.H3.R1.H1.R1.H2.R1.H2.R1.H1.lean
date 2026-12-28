import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14c69128a)) (leaf 0x1622b45282d)) (.fork (leaf 0x1a61cc2a853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18ff1862e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee19c31827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1181df)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x165ec4586)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x159eac556)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635469893)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15269d28e)) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14f86e)) (leaf 0x1ea2d452895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a859)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba296)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea15429815) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e879) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x63e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1696cb29a)) (leaf 0x1722d452895)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x15deb4294)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x153876)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda1a432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(finish h)⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1566a5290)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1726dd2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa25449815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c868)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be3646b897)) (.fork (leaf 0x19e27c4780f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x15687c)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 55 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d69328a)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba15429845) (leaf 0x85))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1686c929a)) (leaf 0x17a2d459835)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14a8e4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1111e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1546a128e)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234466891)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x161ebc296)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x184f022aa)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x15069928c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7506a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1422744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16b6cf29c)) (leaf 0x1722d44a835)) (.fork (leaf 0xc217c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23646a899)) (.fork (leaf 0x12e25449883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1121a1) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb6294)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e6f52a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e85d)) (.fork (leaf 0x110197) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(filled h 52 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x149862)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x151872)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2582)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021f43d83d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14ce9228a)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0x116201))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b5)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d8ea)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15aeae292)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xee15c29817) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(bitC h 63 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15369f28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234466891)) (.fork (leaf 0x112a23) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c63867)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16eed629e)) (leaf 0x1ea2d452835)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1616bb296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15587a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 54 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea1642a815) (leaf 0x6704e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043c861) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14e86c)) (leaf 0x1722d452835)) (.fork (leaf 0xc217c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1121ed)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17d6f32a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1576a7290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1646c1580)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4b857)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1887092ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1a433827) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x110a1f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14685c)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xaa14c22815) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bd)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x168eca29a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15d6b3294)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1488e0)) (leaf 0x1de2bc5582f)) (.fork (leaf 0xbe1642b853) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf61b435863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x150870)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da334658c5)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd296)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x109147) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14785e)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104131) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744d81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16c6d129c)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14b866)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x15e2444788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xea1b434865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1596ab292)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635469853)) (.fork (leaf 0x19623c45883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d81f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1766e55c8)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac32863) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3584)) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x11218f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1141df)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43685d) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 56 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14c691520)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615c29843) (leaf 0x4004047f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3d877) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b3)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14d86a)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15a6ad292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d432835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(low h 128 [127, 126, 124, 120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152e9e28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14f8ee)) (leaf 0x16a2944a835)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x160eba572)) (leaf 0x1e22c456831)) (.fork (leaf 0xc21642b855) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x1111b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 50 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f69728c)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c66851)) (.fork (leaf 0x2022043c871) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1696cb594)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10815d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15deb4566)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae15c23817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e636c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1538f6)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x156ea6290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb215c23817) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x172ede2a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a452825) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c8e8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14d693524)) (leaf 0x1da2f45682d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1686c9590)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15ceb2294)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e635c698c3)) (.fork (leaf 0x13a2344580d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x179eec2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 57 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148860)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234466851)) (.fork (leaf 0x15224444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1706d929e)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x161ebc576)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10e1c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x184f02602)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6785f)) (.fork (leaf 0x1722844c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 60 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150e9a28c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xea1742a815) (leaf 0x79072))) (.fork (.fork (leaf 0x102131) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e89b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x16bed029c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23646a859)) (.fork (leaf 0x13625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1151a1) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15eeb656a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235462895)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x117197) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469893)) (.fork (leaf 0x15623c45883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1171bf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1656c3298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10d18f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10116f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1101df)) (.fork (leaf 0x1762744d893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021f43a85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45582d) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ce92522)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023846f8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x167ec829a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d232463889)) (.fork (leaf 0x1021c428831) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15b6af292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c29817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2844f88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 52 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c234466851)) (.fork (leaf 0x116a2b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16f6d729e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842e859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1111d9)) (.fork (leaf 0x13a2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1616bb574)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1558fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 10 (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14fe9828c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xba15422815) (leaf 0x6a054))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c32829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc217c2b81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b235c4c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1111d3)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17def42a6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd219431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x10d197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x157ea8290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x164ec2298)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c698c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f89d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x188f0a2ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45582d) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1468dc)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f879) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x168eca592)) (leaf 0x17a2e45a835)) (.fork (leaf 0xfa1742681d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15d6b3564)) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17aeee2a4)) (leaf 0x1722dc54839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x155ea4290)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee17c2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1508f0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1626bd578)) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e27c4780f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x185703604)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1478de)) (leaf 0x17e2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x107131) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21c434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x16ced229c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1606b9296)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x180efa2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xda1a432825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e434839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x159eac292)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431843) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10f195) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3446688d)) (.fork (leaf 0xea1942a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x165ec4298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x11318f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x116a2b)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f42e83d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fb44cc8ab6825704ac871427f82564382133c267182d09ce5f38bfe820b041408389c484db0b7463a82d884d72cac67b8b2e84d316b42ce4267884a321c2134265a0e214648394263a18e17048644261940e32dc502412ba1b604ac86e425f8f8e2ca212ec92b04a5096e2f88acb1332091212cc887110a044212bc1e3173d094e5e287c7115d091e5268246849f220443f811084972664103424794960442122c6f704872ba455b423d845a0b6a11dca0d141e309a119cbc516c222bc440887f03c604444bc8b2884631cbc662872c844713a464384ea843b27fc67489fc842f078c0c7421594a2220437e86a4840f29145708abc840b21ec5e288ae8407293c088420186160b8a0ffc389070a043a038c4e509da01c428a811283fb2ed45d041fb8f8620e20fcc22105c507c61718c7d05b907b62348465022507ae0048be716ba2efc5ff41e998362ebc5dd81e483cf28046728a0483cb306c5d38cf51745078e5878b11022107865088a0b0229077e3e18b110f55077609f81410225076e2e7859883b31014201810e8203305c533810114d50756880911082bb057479141d182ba3c820e6c15d1e3d06f60ae8f1c828f051c71b41bb828e38d20dcc1471c6506de0a38e30836b051c7174149829238a20d9c1491c4d06c60a48e24835f052471141ad829238820a6c14d1c1106ae0a68e068353053470241a7829a380a0d2c14d1c01068e0058df88343059c6d1419f82ce36820cec1671b3d066e0b38d9c833303046be415f82be35b20cbc15f1ad505860b08d5e830305846ae414f9a9e06040a78d40832b060469e4193981225a20c8cab519da2ae20c7cbc312fa2ca20c6cc0f017a062e24e8130831329145708ab2830b210c65b884082ff04d460741639e763cf44bf415d9e2e000478c415b917a22fc46088c3022a28945148c268057303c098802b026d055e6ba8d7701571aec0558c16829b37f408f8dfe829338743e48e1e828f38ac0918e2c824b37a46f38c5f1b79046e6e8811b1ba5002e0058de31ba2374c097800b02b2059c6f181251b26368c6da800b02ce03046f181251bca37246e58dbd1b6236840c28d8e825f369c62e8da8824b374c6e88d8518a2361a005c189024a059c6d281591b2e058c6c1815f1ae605240a3814d02ae056c097800b221e4434681400b80163442097c12f1a3d056e0ad8d2882af055c69b414d829a351a0a3c1471aad05260ae8d64824b059c0ac80c102be05846dc8dbb1b4e36a46d18d931b2a36146c38d7f1ada357c092814f029234fc6a08d3b1a5e030c69641259a9e35246a5812502fd06260b38159018237346e78dbd030636d46d18d95030b35f46ba8c491aed060e6de8da718b236a20c0c1811a56045c6964181829234ba0bfc74f181d059e6cc81211b35056606081631b0103060b3817f02b2053c0a48d511aa6352c69f8d411a7634bc0608d2c82ff05846b0416782be35ba0b1c16302c205746b1416382be35c20b0cd590006356a0afcd67023a35a20aec14702b235520a3c14d028e35120a6c157029a34d20abc15b02ae349a0adc15b02ba44348858d0082bb002c687415b825e34720acc147029e350a0a3c14d028e34ca0a6c157029a34920abc15702b2442c8848cfe82b3002c6864157825e346a0a7c147029234c20a3c14d028e348a0a6c14d029e44248838cfc829f002c685414d825e34620a4c1471a4205240a69105220633e20a6c00b1a0d05260978d14828f051c0a49107220a33ea0a4c00b1a11051e68b812f9816344a005cc071a0900260048cab001504b60048ca9001504ae0048ca7001504a60048ca50015049e0048c9b0015001e0048c81001500160028c37000d048e0028c35000d04860028c33000d000e0028c31000d00060008c2f0005047e0008c2d000504760008c2b0005045e0008c29000504566068c091845044e6058c07184104466048c0d183d043e6038c0b183904365bb800a82172dd400541079322001a082c98d000d04064c5800681ff261c00340fd9306001a07dc7dd000d03de3ed800681eb1f4400340eb8dd6001a06dc6e3000d035e370800681ab1b7c00340d38dba001a068c69b0005033e34a8006819b1a4c00340cb8d22001a064c689000d031e3438006818b1a1400340c38c6e000a060c635000502de0038631000902c6003862f000902be003862d000902b6003862b000902a600386290009028600186230001026e001862100010266001861f0001025e001861b0001024e00186190001024600486130015023e3048008811b177c004408b8b0a0022044c5830011021e2c08008810b15fc00440818702001203fc37b000901f61b9800480f70cc40004079864a002203bc1a7000901d60d2800480e7068c002407183420012037c19f000901b60ce800480d7057c000406981ae001202fc0d30009014e0688004809f033c0024047819a0012022c0c9000900fe06280048077023c0004039810e000201ac07d000900c603c8004805f01dc002402d80e60012015c071000900a60378004804f00b4000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x397c0dac1a51c9106b66f68180834b075418981b5035a383c6f581a4862738e471d41d59baa07466d58dbe82af34ec0ab41cd9a72055a0d0c1cd03420cf487b41a1834243fa0e6c1d5039a0cf487a41cd834243f2094c12921560d0484f4129825242da0dec1bd21520d0484e41bd825242d20dcc1b9068640a20dcc127206d06de0db8343204d06de093903482c706dc0dc81631e8d06e61a38f54836f0d147b141b1836206dc0b18f44836f0d1c7a941b1868a3d820d7c1af0362058c7a141b1868e3d420d7c3451ebd05760ae81af02c63d020d7c3471e9d05761a28f5c800f057400383131e0d001e0038f14834f07440d383131e09069e0038f12833707340cd83131e05066e0038f10832f06f40cb83131e01065e0038f0e832b06540dc80e11c2606c20cace391c7d06060c081b7035e069c70841819c7238f20abc19b066e055c0cb8181032a0d321e9d0a116c6428a1e8caf70946303a197cc1917de14ea139c2eb02ee09da000c001065d09a660d83f70b5a09a463e85a2830f145c1834165823e061c0b24009801209ca10ac11d04290c6e0b3831a879f0bb40fc41df823e077a1e6c45d191a117a199c0e9023a02e41fc822b06650f2e2308c4f08b50f2655a8cc915790f1e60d85a318fa167206cc12101b10f162d08c1a877f108460b43bd80022562096c12d0c010eee5348c1683d72b9c0f5433f80020cfa1dac0bf181a1b521d9ca6b182d0ec608f8164875f107c60b43ad8846305a1d5c429182d0ea62138c16874b048c3ef43a3823a02521d0c11700650e0e0028382838f071c60841c183823042041c0030105070e0e18c10838b0714608439f8a7e30621cdc53918310e6629e8c18872f14ec60c4395823e1eaa1c7cba318350e265d38c1a870b2e7c60d43819752306a1bfcba518350df65d08c1a826704cc60741318262303a1bdc59b18350de63b58c0e86cb047435241a98eca303a0cec76d181d05863b48c0e8097012c60840e1835203846f881251bce37a46f9877b181e374c6eb8dc102c2369c0778da8825f369c3898da881c30d940ce8dd31ba204bc0ce8dd106ca03840b08dc31b56066c19b8157032e06041a681951a7230ec69d412f9b7a3704097816081c3369c0708da886ef08841bac30505c906fe0df8c1086e72b1c381819086e30e441c9810e86df306c5e2887b064d0db65598ceb15710dae25d810e826f04dc6074369822e266c3358642869b0d346a6419d833a376a131c263219d0d9e13190cc86cb06746ee415782ae35e219bc3371b110d8e13a8c6904f101de0ba807704ed0d767c783df1f210d6676088c51d850d5e56582cb156a267c088434f934a2ad2196c85504260454002811286273bf40b38efa83473b3c7608c7f1d85067e7c78a131f2106660f0832d0229060e1a985bf09c905fe17582e082cf0c4c4998c0e82b30bc416d414d848208fc08741498f8e20e20a3c1170c8504ee3df88bf1165046e607817f189e04ea08cc46708c63092060cab719de2aca005c34f06ae051c0a4815f1c3605340cf8199001603040ac81671bf2379c6fd8da7030604646d48de90e3235da08ccd7d1b2a046c6d48da71bd2379c6c28d8702321cec607411b9b46363c6d08db71b92046c6ef4199833236c40d181251b89067e0d18125033e37246f0800b1bf50d5e71c8e42869f395c72341ab9c7239020afc1ab069e06746f0815f033e372a1a7cdf7033a376c6e88dd31bea37a46308de6833b057c6e38dc5030605860a78dac82bf053c0cc8db2829f06741a7835702be05841a6814e86af055c6bd434f866e362a1a6cd490ce6352a003cf09000e3c2a1a3cf49000a3d2a1a2cf57134a3d621a1c343181e407c251901c8687407457b901e86834254184909684c7098c86485b1218d098e1318c1a867b43c409690f2834343e400490fa833f06646db81a1066e05646c94199833e0cf40ab8198867b0cdc6c7433b8f8e247445b43399836093c1018b9e866f361405f8d86866b379c6f4878d0f0e0452028c657180e0142102c7c7123a0812199c09f01290cc60908112865f0d841c8833e865b258c4e7432b918222fc0f04329a0e2147c83940cf819e0452193cc1b173e33c45d3407d88ae01f422e43258eea0452191c54d09721392190c5150a2e044a18cc0e301ca043a18bca67182d0c562d684b70b490c3e1528112861b2a7c55181148613153c60c430782e6088a180c3950a790bf660c853f192214e2134c3f704d10bee56e8ae7184d0bbe25e853885cf1e3c3c88c268407294410142df933a0442166cb3f1672309a165ca4f133a2ad2162c6fd14a22ad2131d0c72192098c5db8c1684d725cc1358b37167a309a01bc037182109ce5768272857f39d474542bd9d820aa476142b98d8a22d2156c7c5055904e609c8c0e856b29bc60b42b196ca0a9a10ec97d16c20872157c6fd14a22aea142cacb05090ab65e281e305572cb46728b3084e724d413942a7983214dc64f853a854314dc60c4129a15a04a4857428795960a1a14fcc7905b50a664cc8aba852f3f8c2358fe4852b41c48398b43168a0452148c13b181d0a3e495892f02fd0a365d18cdf175108ce3e38232817f02fc3698c0e85173ed47e54127a056049c816427fa1ae09fa09acc0f061604d2144c4b70b350a1e37b8999157633d412242858e06) (ReplayFast.packedGroup 6 0x84c08941618ee60c92036c1bf00da07020a2cc0f02c232fc0ce4143828605146124289983616b4144444980be011c13743fd982205dc02081be84af306c5e28256875f305c1fe83ae87ff305c05384f30b7e0ff664a83be87a70f4c26384631f3e3ec47cc83fc86cf0f4c22442ad898e0ffa093c4c7024d07360e6836682bb112c0ae41af889606ba0abc1cd02ae0ab477041b1889606c21f2c44b07c9057e0e6815e81c307340704341839a055c1a041ff839a055c0ff409d82ae073404e450f82ae07341568eda834b07340ab81a4823b07340ab811c835b07340ab81ac824b07340ab8124836b07340ab81b51d6d0f6e00583da86870f4c1a1412987a604a21a6c3d3069906f61e981bc8807118c201440188c610020dbc4c7036d06e6263900b0371143623190428a17118c822435592ce0d5460b43cf860a0f3a284c70914a22aca27ec1bf00620712118cc17022213f44af8316809b30442ac81bf00920134118450191be237408a43bd98220bc40df43bb92f20ef21d9c3bb19c20eca27eca3f1482044220ccc1100920bd420c44f59d820adc76144f3982e029c2df83ae89e3306c43d8bc7070913865e287c7116d137e6f4877b1bcd060660b8fbb052e0602181c30305c1137656387011569134e2a984d1873632841cb44cf85e20b8a262cac315690d761ae8f831eca3db21ecc8b119ae22ba0cac99713360442005c1cd07b2065472d84c9098a002a0cac195001513260fb8e4488c7306481c84bd2075073670581791c19055e0ab86570399112e2258463182d131e8078ad9201913160af80e089871c24365836488d7037c185846a896715942a144ad982200f42a6842f82ee06fa02cc059006e0e8220fc1ef083d099e133842f02250f2e1af8465079503fe07f8b3081a301846078ae88187034406181108957039c55a44a9981e129e384870d0221129603184a3807a0e8224fcacd1575126e65c873089331ddc3bc8c26892f0c2c13644958cae0e8207fc0ff1651124e17882dc89233064247c54d0735123603a811287fb3ebc7e48fdb07f912265e28432890f41ec83e826520ba419215ccec1119e3b0a0e9c1d3086106067e18fd71fd9053e0f0832b057104960a781250301099e60b80a308d2099a0fbce6f03ee39c223dcfe308f63f92242cc110226105c02184308293303c05e8130818f05243e380c6890739bc42a8e7089033a64750447f8b5e169223ec13900fa0772069c0d311710c3676088d31d85036e7f1830d1fc9034e06d80d3076511de0bb84ea877b257c1de4473846a08dc08742ff85fe0b72237c2290456043a236ca0119c6280a235c2f105b9119e73788511ce1118e79283551e4d112e79289671e4d031e063884087fb0ff420983ff200a10040db844a88a722f422944618cda303a219c8bf0865117e607830b0261114e4618c2688a33f6c7f8444f83c204544b88a0688971014822844920aa41a483d4449868606f40958347035609fc0dd444791820452222c9c919c2272a221c66d0439110646086c9116910fe1c18112887b03ec07a88b6887730642a682fc8873306c11685b306f50a861508c18886f15742a142a18ade0a8221ac7c70da22f344574147822210a40a344338f7e22da210c5ad084110c660881c118ca071a217cc1706a211941d5442d8d8a1dcc3b8442b8c92051a214c7ed0fd60442213c11503c225cc50344258d8a230445c8cd11169108e2e785d9070910862e0837c86d712e41b5441b982e106c20b80a304cd0d4e0bb855906a6060c64e84e2883f05cc0e2433f86960cfa20dc1ef03e607b220ccc110ab205dc0df441783de07cc08944158a960bba209cff11fe60a5c7eb8fb91f85102e7b48f7e832f3da47c2415d832e05721ebcec71db50d167638ee0868306d4758433d9d3a3ac219bce9d1d6d06960d28e8a865b392c733409d813a3982189ce4b1cc10ab60ff83451d9107fe0da83411d6506d60da833d1d3d06d60d283371d19069608e83131ced047604e81b51cc502760d681a51c9900ce007800d022e018c0ff8032812b0474071809d046e0252131c851041a0cb204cc099012e0ab210fcbd31691086e5f9896a80ab129402a41d58afa087a0e8c5f30435053e0a783d68303053c6eb818103aa37ba0d6c14f035a07446ec41298252098a1a6c12906990d0e1a1834c881341b48404407a0de41fa202d06d20fd100e823905a8803411c82c43ffa01206e21fecfe11fed0fce7ef8ff687e33f847fa43ef9fbe3fd21f6cfb51f990fae7c58fa087d33e347d043e79f1a3e8a1f2c1631ee9001e773800687c73ba400343e19d7e3b4a1efcebd1da50f7675f8ed487b73a54754400b80163a0a1ecc00b1d010f5e6eb81ac829f0f5c0a78dae87af36ac6e141a1a1ce06820ddd0e5034106ce87390ec8357439487640e181c239aa0cac0e11cd1002e070800b1cd9057e0ca8e4e81c30f5c0d581bb036603840af8e1887af065472a4367832a39420d0d0e9034104ae86c812a84c74314131434da186098a1a3d0bf06cd04a684981288687424409441bda11a06f20dcd01b037106de80c81b6824f405c09383432049049e093903282c73cdc0b141b19e6606c20d7cf2f035d0576795815c800f3be400341a79dee069a0cdcef50335065e7788196868b3abc1a0ce9b067b3a2419bce730627))) (q (q (ReplayFast.packedGroup 6 0x276077809c8a1f03bc30e850e834b03bc30e81a4824b03bc09242bf8c3a0afa0dac61d01de06d21edc61d07b5002e30e800b1d2a3aaa095c623025509fe311827e8c6f16847d746358c3a3a42319c61d1d1d18c62d08fb08c5f25cc2138cb514050e8602b83a08c5b1ef407d8608888f1e343964041917e111a019c041006518ae0b683b08c5305dc2d784e482fb05f41d84627857a3ab22eacecd1d320cf21a2c34503350fee0b785d487530fec51c83a88aeb306c51c85748c4b05dc2ea45639ef2158a311d0d1179e434a310c429124623e2210c5ad1836170c2108cf706fd0ade3998caf0e6d0ace15b82b30225187e11683e08c3b3a141178e8689d313b463484e88c3705440994619806a044a30bc53f20d118564d089a302210f5e1eb815c812b02ec1fc80948a5b2d844b989a3020f19ac50140fd81fa041c296461381de30440ce8569023906b625b85af08ed04be0d680ef9b4e36a409780ef181d17267518eb50b9118462c38f8688ef153423b460f896e0f820d6c1ad024a137c6e9460d983212dc2f6843a856b305c56182b48c1716fc2a681770bba0dac2754609965e339c5984435925610d2303c2eb045a0b6a302cc11007a06fa301c04b00922732300c66b085501c6089835100e110ae380842a870714cc0f68383022517e623480b307990e0e19083828b37066c7658ede87eb0fd408744578b36115a1e5c1870795166e64a845883f30bac0fc444b8bf20e120c0c181024d0f2e0f683cb08ba02cc089436782da13920d3c8511075066e225819a800f112c1ee8ebb000e3b3c1f28ee307d6069c145858707de3e1c0fb8f9d080a3ec42cd836682bb112c0ae45ff8896069a1f1c44b07c517f62258006805700ac0f645fb8b7e05dc2718c9d09c917e666c83808ab71bdc2ad45f7845a0bb428545ab8b5604b22fac92b0f8e1b141ec43fb87f628f460b45f3983212bc2f4c54d0731178e5e287c501fd1786101811f067d177e0f38665084d0a1e574828683fb306c51c81fc88bf303c033845e8bbb05dc175846f013e09c22edcc1b17da29141c245d9982201241de45178dea23fc47c417582ea145c27544819d9e068c1ac84808baf0b7414f84628bab16fc13844bd897a30622e9c6670b3d17467c78a1d1f21172615e8eca8b8f268c33589fc89ef13dc82e45c192561f1c45d4519a0e241cc5a285188b7b001408a45b995c20a622d9c87310ea04422d8cc1b0b220e121c4c5c30b5a0e222d3c7830f120a52225ceed05ee3baa070c44b01c2168c73240e181c239f22d1ce6f1ce231c472d45a19f4e3e941fd8a3d182d1466838851920e5167e37f842a8b3b0d4427142a38b86162c1c4405396c6159459840478e0e1c2c088403f82260a8c052804700a600fc06c44bf829a12fc1d8459b9f8e41ec7ed90691fe206dc29f429f853e0b722ccc2eb08de0b6a2c9c2ed06320b6a2c8c3fb1472305a2c7c0ab0e69163635a87730e69142e16d8c5b05c10f8660d85af07890f761f083dd1d823b0c75c8c7f1d59100e176822d05c9100660d837d19ba0e020b2c16f02c900c627481c5037e00c419041b98372100a0d7c1b90801066e0cd81ae8897038473f44038a16100a0d8c50b20ad058e0d8844b02c63dda2c4c1b11ee5161e0d88f708a7b03bc37c8c0e8a7703bc3898c0e85ef0bdc60844a981de1c4460740e78a76039c16e830b0951129666f853c867f0dc4087836b067d107e20f8c1081bb037425243bb932e0eea269c4d3183114662948518800312e41fa834b00010ece1d98c1683270d540c9432d839a0cb210ac6ad0d9e08522c2cac70dee2ae22c1c37f0b0317c460c457f82ce0c141ec457d97860e022bbcc0f0272316c0994575976a0dfa2b9c42911f115c660d8bb510e607922b6c651139915ae1378177182114362a5839a836f40140db406580ca0e8225fc4bf0982043a156c0e901da043a09bcc0f026e30fc09c41f7855a100208ec11d034a0afc0fb8e5a84eb303c09b8c41052100fe01f804504e9052e7f681278a1a4004093406995860d3a02fc14b0ef6303a029c05300d209d2023c04700be09d22b4cde91bce052c26f8c0e8ac73e3c6498f908ac328f41fb8c168abf145416fc99f05bd0f1660d837b19320f122aecae90cda28020d4cc0f15d206a22adcae9158e2afa0e3cc11038e30f40e24557916a333445943618dfa1aac4348360809f09c402782768aa73ab41ac8eb51d95153e2df80a704f5144e5748c0e840f1c1428941898312331c1034547957a331c559430f804e11ba151c2a3061d15162d985a486c3291c367836483473b440d18ead1d690c561fb85cf06290b661708c5705b10cfe1b083f5067d150607683a0898b28e4262450185720c3408a42119d821404761420f841e084461245198a4e044c5a185188a7f142c82a453d85962ad44cf82588a771c5c38a81108a73305c1a883aa8a6f04c462a8132875b1174644845a8757305c1d58c47075914ce1a881128a5f247c457452d9666333c596452591fe1ae43974003800611d4089451f828604e2102c0bf017a081228cc00302290876570821c8a2b1c0c289cacb156913ce014811a898f2d840c7446382ce22da03ec213005601f40894437833e3e62192cbc50709084e607813f016604da106c545086d076e60d823903b506767378e71041a) (ReplayFast.packedGroup 6 0x306431b8c1b1822001c2a68bed0113306c43d8bc506de0dfc25e85a0800f304460c854d000e3d940bb85d8800f304460c803105e215342568007056a0bf2003cc1118320bc40bb80850a9a071427e84ad20922b0c7fc8ed7210a417431b90b916c63f3c723815f1cb639947bc819f133206ec31a815909261664189808f00f20c8c2ea857904aa09242df857b1d823ee40e88089000d0d1e60882f1095a166215ac36b097212ec115867c80633064608854d006217ec6084031983230443358637183600c4269838d07160a1c0698c0e80633ee460c8565033e4214608866b1dae3de431b90b918363f3c723815f1cb6399475680e100163d940188dbd025e0c4c2ea8ea71d720f7424081b309fe0fac2c3828b1f0e15347fc82871ba60474041864b1eda3e0c824826508560f4a069c2eb08de142a018cc1918221534608866b05e23d947dc8c190aca067c8428ed71ef2328431b90b918363f3c723815f1cb639943048ff90c6a2b0c18985d50376124c31f904904ca16840188167158630642b28c1b16c61f1c28382530a0a12245e280d3017e0d1c1c783d116420ad422c403182ee10ac01884f5000d06a623081a88377037c0dd466b983218dc60d887b194230445f6854d0b42100467b837e89df303c6e982b8879b15340bb85bf09dd068605c83cc825704ac0d04641816604e231bcc11096e15343144635824a374c319cac708150aee42a883a856b266415a82bb022a12d60f084b48c1326941cd415582aa37a2221caf1088516ae1ac83448b3f19ac2cf443987ee10e2296c1e10a5a04522a9cb1d1075144e2c48f86896b199450142f985f216aa227c1e1089e1994236447b998622e215ccead1d32396c7238dbd025e0c4c15c42e79bd20b9c6f342b9823a0cf415c41bb8a7606ea23ac60718b61822205c6f70c810dd605f82528377144c55d419d85d606720d5c7c701fd068e0d581ba833b0ab41ba40079c8e057c0708e991d4a3a8475d81a309fe161c7c3800b07ba0f941f5828b18220f4c0038f8308f611d47b6819d081511162a9864a85730f5c15c84f5096a37a46f3833502a200142224631824a0c4a2eecf870ba33e74300440b8c960afc23c42118cd218dc2e8840b04220f5a1adcf65097d0206040835b08b104661fb811908b911e674c8ea1066e11e225fc1970cd2067a0aece9903fe0f5c313815c896b391c60883d702ba0c341f1c66f1cdd004e00a8011097d0036009800d0bb9059625a822902c9058e1f181628bfb17f40b143e587c60f920d9c5fd07c904ae09581b2835704ac0d543ed8c620fb230ec6311f9118063188fc681c3038431a45ff9dca17fa2eace7b0c65022619480888463336411845d39332081a15dc2bb182d0ad615a8c168b93267c30044e98fda174a215c4e920b907ce4cf842a810717242ea4043808605040f9805b010514be30e907281d71ad4364873501d622d2287c6d10a5d0576287815c8a47148c29081128d1b029406c465f8cbe41c2345cb3b20e51a2648e886511f1066e765834482af055c0cd46878f8a219c45943c58b5a0f12304c2eb045a0b821bcc2bf066d0b366078bcd0f8e24ac36880ff06f21ddc0b087790f7a0b343044685979a1b4449587c707b1070e0e28c39038518de7cd86368d070d64765468183c21572273cde902a2379a15ac963153e0ad21d9c4ed18ca139a019c0ed00650aee35b8aa30765032e01e80ca82ab379c0a9c15302a9074e65f813a81970aec0e940c58196031441d4331a0e241cc14a85290a4e0cc20f8c2d903e203940a64671a0e241cc5a0810b184d04766de8e470ce20afc002811c89332ce424c467f92fe115a33ec31902b110de31b84368cf73e0c3344679981e19de18281f888f3175415e8eca8287050c6074471983612c430f42199fc63f9423884791849048e09182188c3f187c60d44ff9dc617fa274c4f709fe13a233ace790c6519c66de8e4718220afc0778467066905ae237816a8cdf098c73846699f3218da09bcc0f090a077409b43c995860f2231dcfc31fad0f3e06f83ce841f3f8c7f2863b08f211c4107419995a6066232fc47f20e5197615f8ea28cb708841394659857e0cf2327c7bf168a0aaa044d07120e601d45a185270432193c0894085810a02240e246558cc220ea280c445000a1402329ce6f1ce20674327c1210c71071e28582e1038e01e418d45d59d4617521fecc1105d60ff22eacead0aa63ad42ea464da0a23f5c0a5464b9dbe066a323c2bf1d463ad2322cdbd181e374426f834082ab0554612447f8a4e14a4089419983c2066209bc0b3026d07660ec847e8c87077413a40d39182034a29bc537181d050e0a1811a8c832ba455d463f845e21ec17582da8c7b18e441d463b88f6044c23acfe308ea3f9206dce4701dd000e7f18fe508f6000c06d463990a2215408a44459d820acc761416b82d60ec20ccc4450ca206622d0c1770b4118be39a8657037d0e863178114846321cc43a8230806f00dc1d0462382da0ef230ecb3b1682309a2efc7010c921cba1a3c1e10bbd0bfe5178ae115750ba617482fe84ff0d1c13f4613958e28bc37b8ae5157516862e184e4823b187430940ef8c3a03bc08e40078b42188c00343d38b42188c1e9415781de18740ab43ed8b420fb2145c5a105150d06077861d068107fe077861d03fd)) (q (ReplayFast.packedGroup 6 0xf1460d4111855a047c08845a18c4a16fc0bb80a509fa061a287c87b0a1d0e160f183848a1b0b5c2488c108487266412141ef83de10c20d4c04f091905f62868c1882d305a40be4195817e02f460789230e1e06a2088c111032a11e2133cc170b5a099a215c5630cd10d261a4842a88eb0b7c55b41058bda11d206bc8b701ae22ba07bcc1105d606fa067c0f7138a041406744258b8616fc2d78c171472075a150cc1906e20a821d7c10902060eba1d0c4250866053c1d0459f979a25f459542f3829a1692096c2f302590b760b3891d05b9167611f862a888311040f04289983605341444187830e0c822cbc05b0235163e2a683a28b0b28440f3457d821e0dac315432386960c8a291cc0f060a190a1dfc22f077d0e165e1852319b20e122bdc2ed08de0b8a2bcca4515961c042dc4571897a10ea1dfc59707090ece05a868c8643044c19083b281e703cc07c83be8adb306c25b85ed0c3d15ae003839e8ab3169c1e941fb8cda2d840fd452f8a9a061a25acc1102e607bc0e140ef81de3042184c1110cce051a0ffc0e102be391a0dac30916a1055e0ff8156833b08840ce41a5834a06d2047cac3011d02b605684b4885f2fb426240fb885e306207ac0f501f514ae2f48c188027003c00944798fda167a17cc48b05f10a361468c1a81b31fac23c40a38146036223eca5108f90e760b3839c83a3234c0e84249947e092206ec39301b9148e2be8c1a8a0f1ccc17b862e891b13ac24681c4856f1d0415b418382ee15640c1424f849e306a282c54b0731093e127825681b7036c60841d783ae306a278c5bf069610aa1d9c351076511fe23f859d02250f36257811306420d441e6448d89fa1232060cae90181134e1e8836c86e72fb41b944c3934a102a256c3d1156d124e4cc86808903132c26685970cf911f644084c288b725fc4be845a88f7306c4358bc503c911e644281de86ff28e460b835106fd118651c858486e728e41b9445d8a9a0d9a22cc47d181d04fe607813f0c8110be2b785e8885705dc191431f98221534311415b863e287c0ad44179d423aec24040d988d202cc09f80d8882b17b42c141b5825e073473286751d4606d43418156880716dc23b436590de0d92200ca110ad907fe0ff85aa87a714bc83841c3838630421dec4bd096e0e3a1ddc351082d0eae257832108ed0e8e60c84af0ace0e7a04fc09f07450e7605f875b02610e3647f85bf014a0bdc2b54325983621ec192438b886201b430c438198362f0c2ed437f8b2211941d5437d83da0eaa1b7c45d07a227f2028c05118210bd660882f509590d162a68c18857f2f1436288ba82af04bc0e68e650cea0c4c15f84791d3207fc0ab862706890c7e2298a2102b50c7614583ee81f703ec23d843c86372c8482e41fd983621c45f681fc85ff2ed40eb401382d205ec00942fda10a06f2166c0f501f622c2078c11301e20362159c5ed01be0aca15ac68b20e10ace185840284932c3c1dd41d786fe33dc1be41d59d9617fa0e8c8cf0b7a0aca0e3cde91bce05442b4852302a906662c385dc831f306c5f685748033006400b801b090905767ce83ec800f3064003811d03ad04e66de8c0f1ba2191426f83d706b20572091c15d06820d641eb411d98221534042cc1105d60212075c5ed1472306a062c4b70875023e17b82f10d72177a018c8af006222da044c0df0925001e60c8007011217b451c84b70c3d00c606b80308113001c51c8c1a810b05dc0e24083861a01e627a83e280ab30442a681770779001e60880791832001c31b8b63183615345e6805517de14c42d085830702220443f81e305be137202acc110a9a306c02a87c7179a085404189a505be267c24882ef10fe15c425c8b31071e170c0bb84e30a4e095c608854d05d605dc0df84fd134a0bbc10a82df0bc621fc08f8ac30f8e2f345f08be715622ab416682ad068e034c13685d7004612540b3862d01d60acc08a826f018a163a041cc1b042a2b0c3e3818f03c61c0417f407980f2306c31b8c1880f3001c03c8637183101e660c8ac71942092c6088215178e2b1c5f7899905fe14ec380863f0a9a16840f1838e80ab2fb443d8bc709e20dfc25e85a10a9a3062028c2f5085d001e60c80070a5614c431b8c1b182217c45e285a10802160c587824f133e1372003cc190c6e306c60880070a9a2fb40444031966203fc21e8114800f304460c854d1822306431b8b630062001c5638c1b178a1f1c02882eb07fa05dc27e81c5010a06fc1ce86570736105425c80ff0b32034c237853b181e0b842c6892b011e01e431c81c710760c7433081d500a901466088c190c6e001c60d82eb02ee13f40e281bf010608bc31f82e10a160094047807900a1020e6088c190c6e00c40038ed716c60bac0bb81bf038a13f4824908518362f143e3905d1f9e020c64882fd05de12e459880ff071e170c5da84e3168a11fc090804f0892045431c846f0046009416e816704a620ec05f86610272303a041ce4702be396c7328dbd025e0c4c2ea8ead01c23a9c75c848109fe3d942c38ff900160f740b18c1b178a1f1c85c8f79033e266414383eb1f0e374c7ce811d07da020c3258f6d1f060f4c838907306622d140548a110cca21540cc8a03140220ec58a8add15ce24641c78bb10ce10156091811480a30c6c0288055063d04e624e8138800f) (ReplayFast.packedGroup 6 0x23fc43883d2817302e40c543d3923a15121e3c56d18310afe02082be87872b3412141999eca3de40cf819887733db421542f98aa20be21d7cb61031d00fe7e78413007e3f6a1d4cfcf07e60fbc7ed82971f720bca01fc589007e16721cecde90f1a379a093c12720e241cc7f68b450a52000a1aecf790a260d721b7c45b06dd0e060f38a0307a219fa1bbcc11083610c21aec19f0ba104ee17b839d0275065e1eb8196864b2fb41018ab48627399426442f7979a10ca15ec51305790bce7b680588267303c059805f026501662c3805885cb0f442a342df983212dc24742d785ea043a169c06d0b2d0b2e51c8baa858f169c14a878b07a50af62e8835d0b7105d615e859a80e305d403840118022003c15b42c19822153425a425f8b8a16a41e3425984323a6420b40d58e5a03542ab42278a9a13420ecc54d0c51063e5e2825e831b16b4179414787f20fd2084c33d0cb215a41f1410796c2041a081cc110a9a13f2067c15d007e0fb205ac12f1c8d01b672d83da80b317442dc803f8ac63e0a01ecc1105d60b5a00bc0170bda00f460b80eb0be2306c5618469007e1c5438b8256807f2b0c0c8403d802e0b541678111007a069401f809f067d00fe02c80170bda0b1c16a803d181e02f41678111031a017401f818f097605a40f6811f04ea19cc60d85f118221534381816d037e01b460780bd0a4602d4084810306a20ea421040b5981e02f42918351075d01b647f8acb0cae0b2c39786ab05be051a01fc4bb02d216fc01f835108ba304202cc0170bda21ec60d403d84b6005e0888017019e08bc11a8c79046e08e416083711836063c5f68c17067e045c02c81a5124630442a6857107020a9c21d803d0626080a01ec9230e1e2fb4088842309a6076460884a3007a18141e183b900da135c26d845703da02d421f41d986260b4a0d2cc0f00c60632067c0170222033c0d28011056e30420d2c22710e207640c78c17013e0cfa067c017044e04445f68c1105ea033c05d8c0f02ce069418982df0a01076625b85cf03b1005e1138bed002e305c51c8ac70442044423484251822196c14080bb85d60b9200bc2210222027c00b839306d6150a00bc259002e15c460840178562089c05d80170b46089c5f6832484b30444607837705d6304200bca4f14a210a40888221013e16fc3818bed159610b42f08259040618843e18c11023a0bd417b849704e2005c3b98262817715bc153409f81760fe404f45a384720c52282c4af0aca0e1c28245979c8e0cb2113cc1b044e16da263cc0f0282165a07dc4bd01f504be09786750baa168c010437986f2166c26382bd0b79132633a84c90249062e033818a8b7b3ab432c4125824a19d42ea85a30c610f6e1468e650baa391c31841c187b607021cac873072916862d08c108b733e7c300459d9f3e18721f6cf9f07d916267ce861c87cf16241f345878b123e22292c58707cd145e76685fe898f3b3432541ff83fe3a9a005c1ff001503860708ea4870b0384753433781c2002a077c0ef066d0cf6077833c865b03bc751412f825e0cb20e6c12f03990496092832c862721b428b4309870a306a15bc525183102860508312834b1c1c15b4047808e0c220abc1a502ad09de58884c6818b1bdc13b401d818a306200bc01d002d1306260859c8b6f183c60d40ad815202b2225c44b18350efe25e83be88f3266c23c41c187ba07022d2c2f1053d16161e88426838307042fe450190e223fc2a2428d824a073210ccead06b21402107c6d1179a1702105c5c30b5e0a32104c20f0412082c10c457380fe12322b0c0bf0aad07ee3f5892303f508f6175823c898f1f0c26345438876304229cc54d0a850eee608816d06ce0eec0e1446588ca305a279c4b503b911962328538894b304427882f5021d125e48e884086fb305c1fb837c88d323c425243b381be125a152c2a508d20eca18ac5ed062900be01784f28abf15842c88c1a8a2f1fac28b442783c2079c5b08665084d0a6657482988a4b0dac21d41fd8e0614920c7cc1b03fa33dc0c74475845a11d22a9cb190aa5126e24d87348a13068c2f8812a88eb0fdc23a42718a9a05dc13880ab0a0d0c5e18b863680cb0c640878371007a0192274c20304ad0c5e1aa8316885b267c2744277925619b4574842c8383105c27f417185d60b6a067c2eb06ed0326574850880df2b2c162402d982205c40378276803f02a432880cf138a032441d4017802e007c01f4029805200b40e040db81b60cf21f4c3d10a8d0f9e1f383e90ac63e1a2a2cacb0e062fb416582c50ae50c4e57489790c2a27f2010c12f0625006e010801b06fa305a126c24d04a206fa286ce650ce90e5608f8395021e30440bc8322860708e418144b1850e374a108cc1b0b9a12c41344197832e08421ecc92b0da20f62280ceb91d9d12a6273850088573de40cf867a842310ac10844758b9a151221cc439183501ce331858480df01bc03981c487c32b2c2dc4365959611d216bc17709f90a8e5e782a285a72fb415b855e8223044460c84b7097212ec1568c0f18360a1a15bc8ff17da29443558365056e0db2088c50d134a16941038acb182212a42d28243181e0b4c16b83e1182e0f1460c8a4f14a213c408845ab96c60e7a02dcc0f00b6186a1f0c5a50a1a269416b82d3095213141f045a585ae0b4c5f683e0878b)))) (q (q (ReplayFast.packedGroup 6 0xd61438c0f060a08840bf8c10805f0a1c60784af0b7e26640118a3915a602742f8824b0ba60b9460884f105d614bc0bb854d0bf6103c20e85f90c4a0c84164846f005e015c0e48035023502766de8e5b050e303c6e98071039a3a6407080b5082e3b5c27f8f791eca18440e0841b033e057414b8ea1182213c417580d30106142c07683b91eda08bc206824707e2028401f823280e312bc2df8021013a39142b484e70a9a01c2084cdbd02721962058ce991b7a02d47508eb5021202c405b830d0361042674c80b51d423ad472d802107c604240ab41b1866a0f6a0abc1570952066a09cc467067a042405b833480f304e403c83d683133a6472d819b00f2055a095c30d07ad00b617585bf0a9a00b41758177007a013c1e640ef87e606c409540c7818e391c0774129923208ea011cc190ada008c43d8c191b7a073474c80e1016a105c76b84ff0382008c1178c170b7e41247508e5b047a17b409485f11ff226640c48c1102ee0bac0e8804f1c8e040c01083ab0cbe020c82e908503e106f64bc81bc847b305c03b8023045e304417582da837b078c0bacb61031d05267b690491f9e0ea401f82971fae07dc0db814b013d04a660b8c1900ed008e0118c1700ee3062063c175010501de2df8c110a9a05dc27882eb001a00f40df802506d6182c23784e500ee013c299409fa09241441f98487037a09fc0948508804730640118c171822060c608854b0b7e0ff4006836a804730642b68c19182e031c608854d02ee13c411e81d108f20a14143899915961c0c1e88c0f064a027c175811f021e06fc0118305029108f660c8c17182213c4063817108f20a1c4cc8acb0e06303c192811f0339074612d867882e308840b84185818a124a063cc19182e08f46088bed05d605dc2a6870308f216fc27e80c705aa00b4027847f0756266456580990649031e0bb82eb0a9a1c0c27e811d123a2d8413387c7178a138406b80c711ce09dc01884bd0c121512063c7c7123a23e4063818503a20e3413142778cca0aea133c17705d615340df84f1095e16841878490847b30647dd819f1ef23d946de81cd1d3203841b780b5082e0f941f5828b182e3b5c27f8199047a17c4608854d02ee13c41758b610b320b740508fcf052e0e0422882330f8e2f1408e81bf004e0bbc0188b31075e199442a85528467181c2df854d209212bc1328477210a0e7c7fc84f7082502862f884f10b32045c17582dd16c208cc2f884f10b320bac0bb854d0142009c0df423384661f1c3678216847b3eec6de81cd1d32038405a84171dae13fc0cc8c19033e3de47b2836f07ca0fac1458c170b7e41247508e5b210a304412385ed0bce17ac12d8ff9181e374c4cc81891f9e0a5c1c0845103ee06dc133905d0032185c83883290812071c1a1809d0a12020c11e4267839a3a6407080b5082e13fc0cc8451036e41240cf8f791eca0dbc1f283eb05160e040fb8ea11cb612bc132847707be14440e38343013a1424041827f07720f72123c2eb09e22d84303859902e20b7408b82670a9a2f1c13d84af077e09dc123427b8c120622133c27b0a9a42142df9049095e099423b839f09ee099a13dc7c7178a09ec332883b10aa047213dc0d720ba421482482951ff20062133cff90031020e7568eb50b36020c1bc423d84fe0ee421141f19f76305c20d81f080cb019408941f186ba0a2c00c41ef918a118a0e5c46f0a9d0636237827a824b12c4092414d896218c200ccfcf052e006207cc4b1051903ce5da886b178a0b2a065c66504bd01ce13f850880cb0d7c1c1401987de101a009c013096e3062009c0130bda3062009c9990026062c608861f14722b0c0dd815918323044178830305be15341cf800700f607c4065814c80272664009818b182230642f684cb099a08b433e4013802617b460c401380ca004c0728c1707ee304417885ad031a0d2c0794013831601cc03285950b160b6460b83f718220bc400c80f306960c6400984c104ce072c07c843081e7006460b83f703de3042039c439182d01960c5807318220bc403282da80e70acc11e8ae90a7603cc159818b15d201cc60882f106062f3c1be859510d60b640b38411074103ce1be82a101ca305c1fb8c1105e216b4232818d06ee0d2c079437d8872305a0f7c0f303de0df211ec18b047a3042208c5ab0a9a3062150c49f19ea0f0a032cc190bda08fc12082a109960192206c19f0b110ace60c82b3181d101e0fb840682570d0c09543dd9f860f72203c451080d0d9e208840d06cd04a6094840907be099482e4429829606f48288486884706f47e1864d090d0f767eb81bd029641ec82883dc88373de40cf83ea880f10140db83430c2e04ae095907b080d104e0fb81b7080a185c1a1907b0346101e0de827e836306c420343f3836241aa1efc53f080d0f7629f906a87033f6c1f94337866e0f7a005c00b07bd0dbe19b83dc868742e41a1434da1720d3213fd0b904fd0be65f68c1a84bf11b41c0416b875a0dba007c00f02d5089e1fb825e8143089c60c409b81360282096c5e7025908962f282f8813f089404f43f58a0a3062077c32d01dd0af615e835c865b04bc196413b979a04ea1dccf6507710bde5e682f7088107f656381fc858f15643c282c687db10a434443db867a066a1e3ca390ab504b62a485bb091604b20c5c3c71332) (q (ReplayFast.packedGroup 6 0x14ac278810f004e03da018c55509ca13ac03f851d022500be60c8acb133200bc1228287183617bc2d7840b0abe12dc116837a805f00bc2b68c18805f303c001830b182200c41b98a39005e0884114822b183201e42a6826d01da0ab41b58491073e01ec0034031800600fc114822d045e303c1858c11182e00d41a2899900de16fc175817718320c8c23782ad022e018412b811b0406112404c8030805f0bac185802f05c216042e9403f9822305c1a28c1905d6189405585bf02ee013c1398acb181e000c1858035001a266401e8085083e01dc08981f5040202ec1a88703050a17ac2f384e509c612b4283836b011a054c0688134806b16fc17581770b022fb4136850b183203b4191846e806300f420f847e80470af4011402f85d60802016cc0f061603a405c400380063062011cf6d08a23e0c0db86690c76015a001c0230006096a011c0030bda306c01784af0be2008c6078c11133200b460b8a390a2a081c33b802f000612bc4cc85f10bda306c011802d182e28e428a8ed70a8e3ee46e98c0f1ff2179c2f58e991b7a3ab4058803f09de3dbc02c8587039a038405a841706de058c1f3828b18220bac0bb8265209242141fa835b1f862b84041402d9822153403b802c805f000c0178c1b0bda3062017cc19000600bc60b8078805f3064001825b005e008c01a84bb006100d60018023006900e604b80930e020d5a018cc0f060a00040758038805f000c12d8ead210a000c0118dbd039a3a6407080b5082e0dbc6078dd3007e058c0178001093a0ccc02984bd0a6a14c425d836b055a018c2a08045074e3d9429280b11eda161c067803109de3b5c10282cf0261014e0018023006901160b883d4806b304403b854d005900c67b28f6d0b0e3fe42f6835b02923f0c7dd8078805f000c56585f1049500b660882eb02ee16fc2728351091a00bc0528449059209bc02282748007008c60c8003006212bc2b285bf182200b4006853904520dc2018cc19006215b2019c371054d00c601a87c7178a000c2df8c190046304403b800d05d615c431f811d05ba00cc25d8371056200c413b403986660cfa00fc701003d00d60118c190006005c050403388763042001cc19000615b2017cc1102ee06a2012c4b7182207640d6807f0a9a05dc2d7822d05d606a200fc6fd03c5000e60c8023182200d400f8c0f183230442a68177182e008c4958bc50f8e000c51982eb0ae204740df802f0c262b1c37b8025134a00cc21d4035895e10ea017c7c7178a21ec287820b041e0aa432d4003983230442a6817705d6000c2d781ad096e0764116804f0ae5000e7e78fb91b7a073474c80e1016a105c0118c19182e30442a68571003e04740bb82eb037e303c37b800314722f1443d8bed00d20c9c25b839a80073b5c27f81c11d42137c6e88e5b1c8e008406383e705160094756802f006a3dbc02c83810b0e2b1c3e38bc51256421421d8033070e0d6c7fc8002806730442a68177037e195c2c682b1072e03fc5988033000e18e4018811509b220ec11782cd0e7e09c2012c2eb02ee088414f817f004a0a0413c8039056d00ce42a8654803f3064608854d182e008c00f84af00660bac259850b07260e442374033947212bc2a68bed0e0601a4259401f9822008c30687c7178a304401180111832153460b843b0ae20bac08484b9055a18fc16e832717da2b1c0f28be101a62eb41c98033065e0ac4029800701fe00c421e835509aa007c08581b5168e087c5aa4109802210ec25c819c81df0884182817e81d70ab40d2402f9b7a00ba02bc3f1029607dc02b40db8b7e0d4a062c4fb0a0613aa058ce991ba630447568e5b1b7a391c01080c5181e02d47508eb5033602c4186839d0311000e82e8fcf2092000a011c0231836036c2f68c1881b7008c60d822d0b6e3062058ce991c8e304472d8dbd0042042405a8ea11d6a066c27a80b0818b391c084403f9d3236f405a8ea11d6a0734070841703aa145c09c80da805f303c6e884df01b5008e0118373005d000e01f8fc31fae000a01ac12b006900be0178c1881073f3c01f83811fae06dc0fb8345038a08240a58057a0a203ba001c1f7036e185c2048413068641c483981a30a522d1413f8003085100be0118a39158e055c01785f10bda064437e870100ad00be608854d02ae2d840118a39005e19b431989a505de24ac0628bc50f8e04740d5863c805f3fe460882eb02ae2d8482e80231b7a073474c80e1016a3b5c0e0841709fe106c0178fb905163de47508e5b181e374c082850b04421f1c8428e4705720084041851306ba03ac2bc815c81d73dbc7c184371f8603aa0b8c97f02e9057610a821682af008c5638a3902ae1bdc57489991575055e01180790046304460781770a9a0bac257850b09220e7c11081bf000e009c03d80d282730e742544127836e41241f8814b035e027a075d0491f9e00fc1c08fd7036e07dc2098127013d02763de81a6805f00bc60c4057837a093a017c02f0046027460780570143304403b8170813b008c03c802f04420c140bf8c10805f008c03c802f0f8e2f145b08c1100ee13c417581770a9a18fc2cc811d05ba06fc13b802705de00c203cc24915a617c42f680eb03221bf4380824e80af17c45748460805f00bc2df8353182100d672d8078805f008c51c802f006a17c42e981d11821) (ReplayFast.packedGroup 6 0x305c14b8fcf1f76067c7bc8ed71eca0d646de81cd1d5a0cdc0d983eb05160fbc0fb8c1b050e374c60780191c8e04bc1c2825909fe066403881b7013e06041dc8445065a37a46f3856909ce09543c38519075641742094011982200641168011000600641178c1b178a02aa008c0111831007e05f857e80230044116801880230044110801880233044001801f005a303c00c822f18360d8401a8581002210ec25c82ad00a615c423d8bc7011a2b2c24e822b056e00cc1b88063092a2d8c09d818f03562a0c08a82530aae0a3c4468897088d007e60b80ad0046007c6084023893a0004565801918f208d411b8473055a0dc402f8066803f305c000801908de3f3c60b82971f763d947568dbd039a000c1ac8337005615bc05a838504b20f9460d803917da3b5c27f852505160fbc05680010b020044156801f0ae2006411781e917ce2f8472d8c910172374c842905d20923fe401b8e47004201dc2228f6d05e601c4011841303020ad419884bf05ce120c0914039805615bc05c8dd3210a007c82e80031ff2006401c857105aa031c7234039805615bc05c8dd3210a007c82e8c1b178a000c7fc844b1c8e293c52880c70e0601a2015c019045600ac2c08011006500ae60b8001003200ac1c9846e805702e46e99085003e4174001854d015a127460b80011ff20064153839905aa12f405d8e47018d007e60d854d015a12745658c1700321594257852f060210ec2f9858105920b441c982c5017200ac001849d1596306c00c822f023e01ac00f82230c921c0401c84f9093616441e58151007500ae015833e8077017408d402b807600ac050405f8dee017a038cfcf052e1142033c1a5067d017e00c8c79034a000c05e8063027a12543bd849a80b7060401140198032020c60d800311fe21c41e98998803300640014053895e10ea01acc1b148a013a00ccc110106006401a8c1b06c22914027858105d6142a027cc1b00720c2201ac0830032306c60786f7148a0f82016cc1b10d610d200ccc11006a160400c802d01de303a01acc11003200b4607830513322b2c0418c1b068a306401a804f156a014c07480ed06d605dc17584f10b7e0ab4272811f06a2080c324849b091a017c1524053981e0c140fc404f803200b460783050a7a07e201acacb1836305c35c8a39176a174c0eb82e3011e08c2016c083050e306a011c1b70372027a00cc0191821007e2748c1a8033020c0588c0f00321604175850a8033020c0168c190162412460d8bc51dae3d947568dbd039a0d6419b81b3033e3de41f5899910d62b2c2ba8c171f760a2c8428019010600b48428ed71eca3ab46de81cd06b20cdc0d9819f1ef20fac60d8bc510d615d47dd828b182e0a5c60c80b11ba6303c8248fcf04ca3fe40118999183601bc2578265210a067c7bc854d10d63b5c1d185e70bd600bc590801f03c619240838369065620a427040239cb602d41c2821909fe01c40114019a0ba3fe403780311622007c0f183650c922b9c24d8e47025e0e1410c84ff0332006404982c7121a014a018cff920ba421476b8f651d5a36f40e68359066e06cc0cf8f7907d6306c5e2886b0aea3eec1458c17052e374c8248b610f8e3f3c15581ab1c8e04bc1c2821909fe06642288019024e41c47eb8b451f860cd405283b8805f3fe47b28ead1b7a07341ac833703660fac60d8bc510d615d47dd828b182e0a5c6e98c0f20923f3c1c48e47025e0e1410c84ff004611141968031012200ba016c0830172303c016858105d6142a016c083183202e46e98c1b10d62f140559085005a020c60c80b9181e127460d886b178a02ac60b854d095e1594180806f016e2c4400f83570b2217e401a402da0ba3fe40678c0f093a020c60d886b178a02ac60b80010a9a2b2c016805b0ae203ec00f839306e20d3c2be85e102da073c02782c30389016e6078067061615bc016849d0106306c4358bc50156305c000854d1596112c1c480bb060214ac1c983710afa178422e817b0c921c041aa83510936273409980fd019a044c020856100b5033e72380c7a092305c14b8fcf1f763b5c7b28ead1b7a07341ac8337036602d41c2821909fe149414583ef03ee396c0108077088a3db41798451003206dc8389073013e2d0c5a285270302194c19a8341032d013e027845f03e602fc41982528177306c5e2844b149e11ec607886b09760dac1568117009e117c19c80bf03be224c34340b998360a1a038c44500e201da05bcc17093a306c43585b10a9a12bc2fc80348163306c14340ad9836303c14340ab983628e45da838f0b0615c2052c32d088902861fc81a080b302dc4358058813304146074097808a0aaa041c0030106266404b88ff10e20f4a04bcc1101060a1c60781051831024e5b09073052a2c54056408d8d9223042ab408590d62f140e98488810715b460c407f803e03ca03bcdbd016a0b4c32e8de91bce15a43c383e280d323fc1f640598f8e24ac15f40578eba0972029c6b311820352027c82906ea117a018cdd3181e0cb42b484e702aa05dc018404582c22cfc24c8160807f05bc11483b0805f071c2018154800700bc001803f08e2096c60c403f850e000a01ac5bf007a061a001c0350006306201ac56d1831000e01a8079000600bc2c78c10806b30646078c1706663044001802f0ace12bc0b281770a9a))) (q (q (ReplayFast.packedGroup 6 0x5449587c7183226645b08ae90cda053c504883b12e618e408e401d804e2f143e3886b1832304417885ed0072037c16e848909c2094c06b88c5017e028c01f8703005230642f6801c805300dc4cc842f084e0f44014403f983217b417880df09020224174850b062216544358c190bda0bc416e8253017e1f1c5e280d709c2122411283f70c1a26642a68037084e0e7c5b0832b07a2097c08c8673010e0c1c22c4039983217b40138c11181e007401b402987ee0bc42a685ad096e1194246817303ba044c0148576804f15b460c40138d0a303c06f87c7183612dc09683c5042209a41fb8027045e090411f85cb009a00e41b8820d0089001660c8581000a004c608803f17da15b201fcac30b4a266407180e503760dac51c855f03b500ee11082ed002e000416c8593097600fa002c005183100e60008288800b17c40098c110ada33d45f08be700220bc45618bb5007226640dd82dd16c221ac2a68bc50f8e00dc24484e104a60ef406b81e1084e230c05f839f000e0f4401d8355139e180c0868431107609dc3398041027e15dc002838a8073183401c843a8047396c036850d0046374a009cc19182e004c0278bed0b46306a027c01300a6305c0098057009e00b202bc5a31835014e1e78c0e805b00443368b61125600b404e811c809f004c60b804f0be2004c5f68c1700a612ec11a82d905da00fa029cc1700020c64176829e809f168c60d403f807e05bc13e854e8027004c2b6404d96c21f1c5e78999043a2b8422a844d011a110c2cf844f0ce614dc0b380f4808b2f3c22a844d07b2303c031851e802717c45f68be117ce004c5c98b89008a305c4cc886b006e1f1c5b08c0f01be013460b84b708e901360d58c1105e202240ac85d70afe16540ad8041017e032a022c0130c1a3042009cbed0be201145f685f10026303c06f8c170002304406e8598808b305c01b8c0f01be0ccc608815909e208a416b401390d600ac608843b113600e2004cc1903ee0022008c2ed0026306c4358011182e2ed40c58a3915862f1423d8583161e2c441d980e7181e0a62021c0df0a7603046074039897a11ea010cfcf18320c741798020806b28e41e4402d802a2d84249402b92561382008c0130022306c1438c0e8037306c51c82fe8033306419890490011004660c80130316304423585f10022306c5228ae11332151a008c18b079e004c8248ead1c8e057c1ac8337006a0a5c7e7818b1ff200447dd8c1b1dae2664092838504b213fc00c831d03ee006c52880370072078c01581b700e210640cc402b806a2664009904916c2037c1858c1900560484109809307a2002418d85c6805700d44cc8c1900260b048248c1101be0c2c016800920ba00ac5908a13020d00e60098c1b006a00dc4cc801b183230442a682c100a62f140c5846b0be2037c178886b061611ec0f4838917660dfc24284f3026e0484059829107a2109c33984890252079a01bcbc516c202142fa84928037306460880130a9a0b041788c1b178a062c23585e70bd617c406f886b0616133c00883bf0842006c2a383e900ae084a00dc48507760d4400d84ed028e148428d811700c200bc0a1403581be0c2c60c8c1101ba062c000857a8067306c5228361009d00be2f88c1b178a21ac12b841508fa1b2c44b85c0805b004c60d865f0a320054263402b80860192008c013183628e45da8c19002217c443581d68023037c185818b04d9002630b83df0059000e00180111832152c60883fd001200ac199836b030500ae6088009006e0044607866d0dee2ba40a2818301b612f402c402183ee00aa004c003182e00dc60d8ac7147200242c080208013305c0048c0f002230642a58c1107fa0bac0bb81bf0cae07f428580d304aa0d22004c003182e2d8401b8c1b0d722ed45638a3900721bdc004810117c2004460c854b18220bac0bb811d009a141c44e888f0ee605840228639006500ae2028071005606dc01a8508805b00b4017807280b3306c02987c716c22f1423d8bb30ef21ddc135809680a724b40f5403b95ba21ac17d845312321382004cbbf001100d601a827e8073306c5da8a39078e075c4d189a10b6500de60c85ed183212dc01b8c170022060c6084037845a2b1c6088c19096e00442db817d147230642618373013100d630b802c806300c40ff40338f7a0e9200ac0a900b1003e00a800e806301b41468312805f41ec1a6402da0f60bf2015d0850685009e1138c1a8033058c20d40118006062c00c822d0021008e2338184804301fc0c840119836008c2c080111596092a008cc1b0046004403c8c188023306400c82211822000c0118c1b0b0200448428c17052e3f3c7dd819f1ef23b5c7b283591b7a0734756833703660fac14583ef13322b2c162825b1ba63fe40138b0f03c617240158e47105204bc72d838504b2008427f80770332111422883b900b500ae3e38bc5133221ac565843304a6035c29683b5015e100436b821b0325009e00180230b020044842825b0bd6179c76b819f1ef200c42578265005d008e60880231832153400c800304a2095460d8bc518322ed41178a3908f60ef412682ef09ca009c03d846e8047306c0088003003208bc56589990046092c570897d0af22f9c5f082af03c607a4130823b0442246417b40238032088460c8c11000600448428ff92092) (ReplayFast.packedGroup 5 0x1600280018002000a00bc06f183500561248c1a80270a1c60d40119472306a007cc1900060004012400d85da0a7a005c0a70002304417584f10b7e001400682d68013160425c8490800f266451c8ac30375001611483fa800330640008c1100920152000c0070012000460b8a39158600143818190801315b460c4007983215b40038001182e00144cc8035079e303a003c001182e001c0028c1b10d6006a003cc19182215b40028001182e03cc5878b11178a1f1c43584b714722ed42f68ac305e226642a684c509560e7c2eb8007062e0cac1aa80c313990006005800100120014522870306da2b82005c001000a00cc60c800b04720c52005c0010d0a303c2f685f68013306c00485a3183100260008c19183617b40094001800a00440048095000204440058c1910e204b400b899916c206540078c0f060a304417883450032047c58887c301b21fac0bc81030c0a070c1b58395028e088c2da82a3011601d40f6807d02d6128400a4019800230441a2870300321fb41b4804b00a1006600280090002002c4cc82030a2900563398142801f2d844cc870f0cda07ec12180c90aba026c4dd80468017306c2d18c188003002400083cf181d00060058c1b000200b460c40019832002404a8001023e1292000c00f000a002c60d8019001630640048c1105e202540008c1b0b22080c08b833f06d611cc2be816d02d2040c0f6801480332f14225400f9832003c60882f1001202540008117067e05b408184bd08e605a40f6854d04460c7c315800b18362c3c2538005002a157c1b384d3053a0a4c14d8283099e0204078401580120a7414d83ac801f002c60d820300163064004802f0075002e00485a318310026013886b183230441788005178a002419d88c5084a13c4053817705ea0632004c01501be304460c801d0a9a009c435800500363eec8248bc50022396c1ac8ead00160a5c7e78f651ff23b5c0d980091dae005406f802710d62f143e38c191822000406e800f004e21ac60882f1005623140bb81ca801f003c06b81670af5003e013886b00221f1c5e2801501be12740148297000a007400d8fbb1eca396c1ac8ead001606cc6e9803100da096427f8525182230648248ff907c614640078ead0c8e0534723400f8b36008482e85650be612bc1e083b70a5e01940a0801e80133de401b819f133203e45b083eb1ba6008c18e803104b207dc27f819900e206dc199800902ee13c4002886b084a153425780c5001e0b5a004d05d001200e40548019007900e63e3907104ca1464049864f0b0a00a200fc577003e046a014c0a303de084a00ac02710d62f140088c0f010a)) (q (ReplayFast.packedGroup 3 0x32000c0030012000411082ed014e189460840058012000c00a83cf181e001460b89990031001600180090002029c11082ed06c60a040048003002a0bb40538005133208841e782e3181e14ec18c834b0786010c1ff40098012303c00940099832000c06f801b0016000c2c0801518220d1c2a6800909720072005c9990016006c26e80170016003c010400b8022305c0058c18802b1c0c00f801500222b0c0c84015982e002c60c400f801e0052003c00f000e306a00cc00f0031005e00780168043003c1274013801e004a008c00f0021007e00782f8803b01ec2b5401b982e002c60c4019806a306a005c00b0005) (ReplayFast.packedGroup 0 0xc0048015000a16040008c17000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900800a000008090002000000000000020048000000820040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900800a000008090002000000000000020048000000820040000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900800a000008090002000000000000020048000000820040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 53, 59, 87, 90, 101, 157, 172, 175, 183, 205, 207, 219, 228, 231, 234] 0x4900800a000008090002000000000000020048000000820040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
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
