import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe214426811) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0xb215c29847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x85)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1a61cc2b853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc5582b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4d897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615429843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021f43d85d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b21642b855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2c45688d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xae15429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239454869)) (.fork (leaf 0x10117b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x19226444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5602c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15429845) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11a804)) (leaf 0x15e29c4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb615c29813) (leaf 0x122814))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee15c23817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619c31843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d88f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18622c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c7)) (.fork (leaf 0xc217c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644b889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642b849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224446889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1181d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2e45a835)) (.fork (leaf 0xae15429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xe21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f821) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61742d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16625c49883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe616c29813) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f879) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0x10613f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc59837)) (.fork (leaf 0xb615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62ac51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbfd782ee)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61dc3a873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2c45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1bc33847) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc758723e)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d44a835)) (.fork (leaf 0xe616c2a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c416811) (leaf 0x10e1e9)) (.fork (leaf 0x104a07) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x103145) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbdd742e6)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa1d42a853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642b855) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0x1021c436831) (leaf 0x13583a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1a433863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe615c29843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10d1f7)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb0d5a2b2)) (leaf 0x1de2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2344580d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238460881)) (.fork (leaf 0x1b22644a889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2b44682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2d459835)) (.fork (leaf 0xb615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c234448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043f87d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10113f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb255d2b8)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10e18d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1c61cc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe615429813) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa25449815) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc7b8df)) (.fork (leaf 0x117197) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10f1bd)) (.fork (leaf 0xc21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f4588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d452835)) (.fork (leaf 0xb615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x102a03) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1101a1) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xbe15c29817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x102145) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x5b036)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429845) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105139) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4561234)) (leaf 0x1de2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3746684d)) (.fork (leaf 0x101163) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1a616c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f89b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c470881)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45282d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2d452895)) (.fork (leaf 0xe615c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239464869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x10e1d1)) (.fork (leaf 0xe21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16626c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2c857) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x15226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f861) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10813f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb355f2bc)) (leaf 0x1de2bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c437851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xe616c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x104169) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0x1b616c2981b) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xc217c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21842c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1141d9)) (.fork (leaf 0xee1d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622b44682d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea2f45a835)) (.fork (leaf 0xb615429813) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1131e9)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf617c2d81b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10c145) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11d80a)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa15429815) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xb215c2a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3344684d)) (.fork (leaf 0xde1a433827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xe615c29813) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2644b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb155b2b4)) (leaf 0x1622bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe619c31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d454839)) (.fork (leaf 0xbe1642b853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21e42c857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb64566433d8b4a2b4a19dc38306fa077219cc16b09ed0cde56987eb066b2a0c5374331959a0b9411482d4865f086c16c432d85b22cbc169432b88de11ac0f1432990da21bc56f432789ae0c962e685a0864325741904323934e268456f432192c2079218ac11f0242078a180c5cf0b410bfe2d082f9883e10740ee42f785022c6c13e41c59276071449f42f5881e102c0ee42f1958e12bc04180f285db173456842eb882610440ee42539212094a174c3e507d6078a171cf7d1f19086610c8dbc85bf08646dd42c7843236e2162c2191b6d0b0610c8db48407080c66742bb8406333215bc20319950ace1018cc88563080c663420984123302155c209197d0aa61048cbc854f082465d42a1841232e2106c20d19450a761068ca0852f083464f4295841a3272149c20d19350a4611b8c42851f08dc6204273846e30fa138c237187909be1078c20842b0854608426d842a303a10bc217180508ee10b8c0084172fcc11d820b17c909ae11d8be084cf2b043304259957e0d2212bc8af159d09564ca8b8d1331094e4da899284a31eec5b087b8849b1b3442e424988320772123c54d048b0d8c1eb4243800e21b441e889884831bfc3808ade843336c40008db28427020c03d421193b2276c0f0420d992e07bc64c4209996a32dc0b6c16d15a1081e6688cd3040b1d2c5644203998607e466240ff81fe31b2005c00b18fa31b4102800b045608dc63e82031866310c62a800b18fe31746334205988e2c3c624420398da30a45818c2a801709041038237188a08ac61b8219184e085460b8213040a082410682110406002c7c58f89174d002e0058bb48407080c5e1421184222f32106c20d17b508261048bea840b08145fd421384263022103c2370456083c10a821718b2316c6248c43186630d46158c231822300c121820b040e2f8c5f28bdf17a606245e8424397e61b7c5f7424198ba31aa11dc23b179e079c5e8423b840e2f4a11bcc3903ee30ea115c20f04323092107c22b046e083c105820717ea2fdc5f78be317ca2f7c5e9818717a108de10b8c048457085460942198432085c1098c068433085460a421797fa000c5ff4215981607a46064213840a083c5fc4205841208145f44209841a08245ec420d842208345e542118422084c7c48f871749084e0058bb28423080c5e0420f840a082c5f34205841208145eb4209841a08245e4420d841a083c7c38f851745083e0058bb0841b080c5df420b840a081c5ea4205841208145e342098412082c7c28f831741082e0058bae8413080c5de4207840a2f1410382091f023dfc5ce420980162eaa103c2031771081610282071f063e045cf420780162eb2102cbbb04072b0c5db400b957e2ea2004c00916b6002a100c00916b2002a0ffc00916ae002a0fec00916aa002a0fdc009169a002a003c0091666002a002c00515de001a0fcc00515da001a0fbc00515d6001a001c00515d2001a000c00115ce000a0f7c00115ca000a0f4c00115c6000a0f3c00115c2000a0f2cac515822b6a0f1cac3157e2b620f0cac1158a2b5a0eecabf15862b520edc00b157a00220ecc00b157600220ebc00b157200220eac00b156e00220e9cab300150746558800a839f2a8400541cd953e002a0e5ca5b001507264618006838f230400341c5917e001a0e1c8bd000d070645d8006837f224c00541bd8e7e001a0ddc73b000d06e639b8006836f1c5c00141b58e22000a0d9c70f000506c635f8006835f1af400341ad8d76001a0d5c6b9000d067635b800683331ad400341978d12000a0cac6830005064e33e8006832319ec003418f8cf2001a0c6c675000d062e33980068313193400141878c96000a0c2c0070c9200120c1c0070c8e00120c0c0070c8a00120bfc0070c8600120bec0070c8200120bdc0030c7e00020bcc0030c7a00020bbc0030c7600020bac0030c7200020b9c0030c6e00020b8c0030c6a00020b7c0090c66002a0b2c0090c62002a0adc0090c5a002a0acc0090c52002a0abc0090c4e002a0aac0090c4a002a0a8c0090c46002a0a6c61f0011052e30c80088293185c00441478c2600220a2c60f0011050e2f2800882831784004413f8bbe002209ec56f001104ae2b5800882271594004410d89a20022083c3790009040e1bb800482030dd400240ef86e60012071c371000903861b7800481bf0db400240d786d6001205ec367000902ee19e800081730cec00040b78672000205ac32f001102ce196800881630cac00440af83020012056c17f000902ae0bd8004815305e400240a782ea0012052c1730009026e0b8800480f305bc00240778296000203ac149000101ce0a3800080e30514000406d82860002035c0bd000901a605d800480cf02e40024065816e0012031c0b500090186059800480bf02c4002405d815e001202dc0ad00090166055800480ab01e4000404f80ee0002022c0730001010e0358004807f019c002403d80ca001201cc063000900ce02f800480630174002402f80620002016c02f000100ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x95c250893c8a032b4452b83630a010f4e0f783d28c2b07a404f807a891f07a424741fb83f6259c4e5414f83de066c0b3814e8013002455a432f959a0b941974327864e2b4a2f7c4611676118a2d4c05b00d2117a253c99516d6267216acacd05a22c8416a4201894e080429c85ef0c29169656985a9169616922d5cad30b562cbc2d2466190aa2b3205fc1f7017d19762d48ad28b43168456944f789ee2b4232cc78d1591195600088a08ca727cc567465184021852327c0f7158d193642b8acc8c97214c566433f80020cfa324c1fb1395191e0f7814e89ab07ec26a464583d201ea078c0f1158d03ee07d8ac681e703cc56340f581ea2b1a07cc0f9158d190e0f3803486f700141bd44f989f22b42320c50115a113fe27f8ad089fb13f4568406f800601ba199c1ef0e31001e00383328c7f27dc567463d8f122b2231dc78b159118e63c28ac88c6f27e4567463584022aba319ca7315a518c60048ab48c5f29b4569462d90b22b32315c9ef159d18a653a8ad28c4f29c4569462594de2b4a2d1c5a315a5188e16a8acc85af0b5c566432d865a2b32310c1e90d15187e42a8acc8c3b214456645f38012188214bc5050a162b7210bcac90e92290c3c440c9852e03246458c8d1906320462e8ac7024e31b46388c61042e09ce62386d1189103261398c6d0be62b1c62e8c61042e311c0648c488c37086c18782da8c332b344298b7910ad185e1c8839703b9184e56885d515a205ac137461193262e244cc460f9a0a1f14683436786ce2b3a306c96712de2b7a2b6c56d17e109ce1398c748ac315847a845f78ac23d3a2f9c27318ed154e2a98c1c8a83150461645f19e563cb42ad8ad08bd7155c2a48adc8bcf388c1f68e248bcb355c4198d588bc739c44b18e728bc30ed407083b68bbf220433487ba8bbb365c1898d948bb735946b38d571ab2352c5988d428bb325a456f45c9910221422e2c6cd10a115462a88ad08b870d8c28045bb82d613fa2dcc3bd15e20ee22d3c5d5013209da2ceca3f0a61162e1bf84c109b9161e1918998864b0c9456945858d2e15e656380fb15e203da2bbc28504fd15ce3a7875703c115c655486628627221456683128adf1ab437543b187622b4a27dc20f04bd0fe6337867107b90d0e3b3876903c10a3e27d8ad084df1564269423783ce1952115c7630eb60782107c3431591083648a891103c1082651e89d309e9080e71183f91c4903fe4cb8b911325002e2b785710406082410a8cb3041a0a3c137800b041e08ac11b8c93190232546238c5d01fe311c6408c1901ca2b1a07fcc21186a03fc6248c830dae30aa07fcc431862310462b8c6701fe31e2137c26f18a23174632428f98ba0a3c6338c7b001632522b8c20719b915be6778cde853b081c66d4215853a15bc1398c7b042a0a3c634456f992209cc63a8c6d191e320c5898c8084e7085462e8c64842f082c6264215841609bc629420b84e615bc2b88215042e15b410545718aa6307a2b7c541185d15b65f7867117d915ae6d180071b4915a66ef80051bc1159e6f688df1bdd159675584c71d59158e5648acf1e42292c7914561959e3d342648f4a8abb3db41008f6e85233dd40048f76851f09bc62b82910a8208ac619426f851e15742a9826e8abb1504618455398322b1c0478c1a8a97374c56883651ba115161448261010e2b1a2a1c34f03c223444c945419852028c615453d86ba0e4419f453b9156250a298ca2f171e28a2295ca3f145914a678085091e05149e56789f5170e27da0d5c1ab03621bb20dcc7b103721ed2292c5d5089e147622485178132078a227c163089d145673889711ce5092620a824889eb28a45bd8a3089e7132456744f18b4e2b4a277c6cd09db220437544dd85d2078c025834c85db05b41768ad109a70d8c27b44d1939e27440f044cf8f0e2b22266c4c5099701441eb44c9950216e456944ad90d62b22250ca7d159d126e29b853915b9126656e830b050a09f224bc5bb0516098224ac16904ed123e10f807a843b0a1c10e815304c9122606580cf03b9121e27384e503b9121626383e088ff22b44d2891308f329f449d4471927e2e1c4a0419d8dde0674375446d85d20eda235c9f1159d113e143827e889309dc13e80a508770a240f1443790d62b1c257808d01e510c64b6897303c910ae17483de84bf097c57c8262885326c44dd8ade884f0d6c23d845c869f249c1a74425918e0782211c925118e26521fec54d07f910863dc8b5f0f6d1036566887f0fe6215a200cd0b1a410ffe6ab828d1ab10ff61b183e285a30b4456643d58e9a0f4e390871883fb3cd40fe8f3687a32cb416843cf83560da21b9cacd061a0dca1e6ce7108e239ca1e5c4070b490f2620385a6878f391c72c43c59d7207ec75d43bf9eae0efa1e1c4d70b410f065a385a8870b0e147b043bf870a3d7a1d8c5ab165616821d7c6f116be1bca1d4c753145d0e962a683dc874716dc1cdc2210b4d0e3e3df87b887171efc3e18ade870b3d6c0ff8f5c86f31ff43fd81e086ef1fe43fb81e086eb1d4c5174373959a08d416743718e9228ca1b7c7b116e61eca1b6cac90f0a2dcc3c1436b951a2a4c56f4369839207921b3c8ad14fa27c21a9cacd0ea62162169c2d315990b3e1678acc86a3220442a434f924a07821a6c3df16720f6a1a4c7f315a50d0e3958ace85b3)) (q (ReplayFast.packedGroup 6 0x250c0d7893a8f970d8427b4231846208cc0ee4225844a089c0ee47c9812a02fa3e3c2ef05c22b720d5c1ab127d1ede6418c810f6704c409b81e28f570ccc0f0471b83c21c6c19947a99cd239fa03ec07d0c891e7e6df82571b811e760d082ce831f18e40c7863a8f3715cc514479596da133a18bc31715b91e4e3a1874703c11e4669a8d4a8f1f2704356866f0dd51e3623581bb0c6d1e2e37a8b650ddd1e2635486208f0f2b34170830506591e1656682e10606188a3c1c75508b51e062d085ce81a3033406881dc8eff09ec58c827c8efb033406887128ef707843ab82368ef3172c2eb862e8eef218c3a2885c8eeb073456f4771834e06a4124476b95a6173c1d84769827604e456e476795a6173c1d1464d8c3a2dd432641b1836211c23b0c28702be1c923abc75d0eb207823aac0a301421baa3a8ca510f861ed23a7c30d05b5196e32d82368e9b277456984e389c62b423a5c31301461baa3a0c27b084e0a1c0f1473f939a0ec42e58ad088331064066848e8e7b1d7c52a8a268e770a2404c827a8e731a4454586988e6f1d341e94699915a1a620e3c63f038e11aa39ac8630ea62172397c2e501a6086c16d472b8d3a19ea392c27f160a0a02264c5b709921892386c753147e28ca1c4c38901a21c3238ec309063a2b7238cc0a30d52117a38bc345067d1c561b0833e80e301cc03885a087470e8c569471389c2137c0ee471190f22184126448f813e020424744c989922b3a2cec7530b391c3e5698a7d139a1892386c03b034a190a385c6c50c411aae4ea89d703c11a6e46e89928d33269449d4697959a1d14431862c8d2b2b442ea816909ed1a4e044864e8d1b3b6c77b468b9db63bc2163cecd1d420b1a344ce771d1509c61388e668d0f393473346859c9a3982341ce291c7d1a066ff8e128ad737fc70c45678ad6159a33fcd5d1ae5182e6ae8d7885430a846a345dd9a62351a2b4cd311a9915966728cfc8107020c67b456399ca33da2a5c54b1e0a1aac777454b8a961aac779454b8ac6152c34d8ece8ac7159476e454b8a960b1c34c8ea28a970b0434b8e8c85830aa434a8e78855309c43498e6284e309c43468e4e84e309c43458e4084e309c42ee8e2a84e309c42b48e1484e3152c13882a90582371a2a5c54b1c0109c62b082710d12362a2b0c4990d0e35d224cc2eb0d0a357a175c2a10d063522150c2a10d0234ca150c2a10cfe348a158cb2b0b6a16c424c42a184260ac4686421381060a8467c420783d2004c175821281070a4c1038ce6806b003c00681e700a20cec01a407b83d2032c041823300f50f560f789d70ff60f522aecaa914190d2e554890684d7182c1a5420b841631c4135856319110a4e10582930aba31ca0fec1fd0ac11ace35985608d6f07f435b47098d661ada380cefd1e211bfe77f8f0e8def3bf478746e99daa3ba2373ced51dcd1b9674b85408dc739b474246e19cde3a0a36fce6d1d051b767238e5a8daf387c71a46c39c4238d2360ce211c6d1afe1628e0a843335fc10c46bd9b02086235dcd551ad10aee6a98d68855735546b5429d9a5234f2005c00b1a31082e14e820b189d0a766258c6285233d94148426d9eca3da2064c0c91a01002e064800b1a0508561368ce881931aec14e82bb0556032410a8cb08d7709b467646b984da33aa148cf6705210e167ac83848ac33d242b046b79e8e15822fbcf450bed1ad67a185f683fb3c7c0fe46b39e3a07f22b6cf1b0ad91ac678c856c8aa73c5c2a946af9e2a154a355ced90acb1a6c76545419d52150216fcea705bd0f1675283c50aca3aca1e2c3c51d811a6e34c869b1d3e1594757469b878a3af234cce890d2f39d434ace5f0d27392c346ce3d0d17389c2eece110ad3152c6fe42c59b9e0b1215bcdcd056d0ace6e482b28acf3714154454b8582159c2b48dc30a9637522b4c5691bc5159e2b38df08433364c10c42a79b220a9a14acd8d052915ae6c4827085831a24160856b1b0e17746cc456b8ad6369a344cd710d0f356c342cd450d0734bc340cd1f0cff3424158ccf50543081c6714293990e09aa103c563040e0ac41508ca9190a0a4a103c20719a9158e637855d9896317a11dcbdf04750b8e5ee823a85230b8c148855d1ee50a461488f7a85c70b8c2b1855d1ee1158e1488f7883fb07f479985631e5107f60fe8f3c8adb15b479885631e4d15b60fe8f3a8aa7154c79785631e49154e0fe8f388a8315042b28eb68a830f1476242df85be159475a42df878a3b0a163c2c70aca3ac2163c3c51d7d0b1616282c70a963772163c5691bd50b162b38df8856f0adc162854b1bb50b162b48de8856f159c6fb42b385660adc2a58dd8856f15a46f342b38ace37d2154c2a90566152c6eb42b38ad23792154c5671be5086610c82a90bba3682154c56b1b5d0a9e16f82a70bba367a153c56b1b590a5616382950bba367214ac56b1b5509c616282710bba366a138c56b1b5109b613682b7019232b4154426d840e3362135c26b05660a9c14a8caa84d7081c66b423b84e215042a9826d047609ac2b6467d808e2b1a2ecce9d13523a6a17fcad30b960bfa28ace711ce614542ec467b83d21a3c345467983d21a4c345467783d2020403d4675959a22042e2467395a2172c2e1466b8ab628ba29ec0010a79199e2e28acc8cc70364118830f0c0a069c16d44a1868a) (q (ReplayFast.packedGroup 6 0x278e544863493c30b9413049d981f22c24078496f92de2b3a260c4c1093d1b9606d86448b2b134427a457d8dca1b9a1a8cacd10fa23743af89d8855b2b241a885950afa0ab403082e5158d0ab64f083510b2a15f41568ac7010e098414449e186a227741728ac680b3016402e826093bb2b1c043857893a739ec2a2c89f1d1e0f12256cacd0042006430f864b06262e04224809486a316542be89d3159a1514256835093b3271c30e49d38ea62b324e5c9ff1e05114e2298e5c80cb0194035826080c3018403382609393008400c830f089106b63e081ac938f1fc43f781e0926f24d449b846a837b06f40f247c98042007c00c843b0f91258e0518962938b008400f87b7158d270646a89bd132526ee543863493632b34256861f1702192a4d7c4d1115219524c3ce2316863892344c689058d25ee2268e5c92f32b343a2887d0c591096466842492ef2b4c2d18b490cb925d64de86ea92e308ac513496f8e5228fc23549698202078a4b3c25d00c6098a4b2cd4b1ac1049e5638c5d024d002644680088f930c543e4443b850e10ea25cc8410971258e05f828889ff16dc2d640df89ee037c27f495f959e1c9c23549558f7a1cc43dc492195a6173411085a4923b247449081e0882310441a2837d01250e360d4800d071a00ec4aa41238246049414b831490770e041234423934a244c41d842303c10b3e16b8b09059d255e1ee8b3707b520e648988388e2b136438a495583ba122432149538a1e2b724a5c5d50929251e17e82e5128b0d4456648e591ca264a4a0c3b9166a0eda49cc03f008603c2496c0c101860772495c4ab15b924a644e8ee288ff023423f44b98a6e126c45784ab09721352491c1690fad24662888ad092171b5436981e0920f083c315490388c22cdc22f48f991f22b3a047c08f158d23ee40c800303c509564cc8255090923e63298b6f0c6d23be001847b03c523b617483e091d70ba4242446d870211b20b3c16709ed23a6020866482bb2b440ae864711cf02ac14748e591ae150a471c27f15fe09ea46cc9930d36236230ccacd0fce218c30c48e191ba236646d837891a70bf412e48c780820eda461c31310fa230a435c86b01e2010456348c58082078a34bc6971599230e05082769183048c003469790fa1a5a3c4c6c70f1122fe079806101e922f65698235060122ee20180d30976202a45cc4c50142116a379c6ef16c61bca45bc25d0152098245ac347077922ce0b6828e916319bc37748af8246049456e415382a605743234361880a0d8438b48a7820e078a3bbc8810eed0a4e46a88a4824f082c149812718d922964de86cd1325228e4d484c7090626721a8c6cd06a122860fc81e48d6717c435946e58bb21b92163c82d0bb20b1a357c5f10d5d0f162ec83c48d730b8c35c45678f3e159a159c79f05650ade3cf82b68d7f1e7c35f421585c60852064c2e301910a86171823b05410bae171823b05d50aa611d879f05c60aa2041c23b05c6020a2b0c2e30476158224cc23b05c612646b9421385c608ec109429385c608ec149420b85c608ec105429d80160a72138c2e30f3e08ec13847098be21c220fec5f103f91ade2f886b68adb17c42b646b18be21ac2374c82d0dd11b9e41686e685bf176416f45418bb23a642a0489f905a3b4244ec82d1da5226e0b4864691332b34187832e833f0d8422d419b8336067c0ee45c98b922b3244bcac7095200f244ac16b04fd224e0d381a903b922461ff8d64911f28d451d8ade9117131c4dc888586c6116a441c84109aa2b7243cc8810ebe21721b2c36515a11966564865916de133a43acac7095221ce01d80f290e30c4c43e822105ed0a966ab82a51ab121b656380d305ca15e2433c3eb00820eea432c66b15a1217e56682e505a90e6e56985cf0735216e107872904c92146097812d0935103656687f3159a103443f8b7510a1216644087ba90af1aac41781e090ab2b340d0830d05ad214e78088191e05213e566830f018a188a425c23b05c6084c307840090830f9c1f48adc907f0ba41ac83e0907b0234047893a9077233441cc9a51329199656380f515f203e232bc6650cae08da41bc0870512099241ac30d05b120ae1c286b5077e20aa419c51315a120c626389bd07ad20be5678a7d105322a4235400b85c6337c414800a905b3b1c3a68ec885c732941078ca6847708ec33e82e290573dac1484829842a0322413c6c70d4e1882412c05b00b2193a411c54d0a69196e365866d0cb520863078ce0903f2b441b1881d8a9a13da01bc049006e190a137c26f15a120665048a0703c9205e0d081a3145112964d484a5094d204e36386a70de920460f0822b1019203e26389b908c92036365866d046d049e64181271901202e252849e81ab0354069899490131b1c36581e0900f273453b41898312061c375471b8de2062c37546fb8a9e14d237cc1e104561cb438d409386be0cfa03ec09300f906ae37d86f915bd06660cc81aa900b1ef439887ba87e70fcc0f1479d959a0c343ce41ad8f7a07920ccc1ad03321bb2105cc5d0415200e02380f2900338b43ffce031c2d1fd67808a091e0500f6327803d01e51f6673884811ce51c6e108871a8faf2b441478b3909fd1f5676f8ef48f2b1e5431e47d39a5a34d23e8c3630b961192218ce71086239ca3e7c13303c51f365218a28835f) (ReplayFast.packedGroup 6 0x216c3a98a3f0f0222040a082af057a0b0c06580cf01ca039c0748ac90f0222045678a3f0ea61d3438984f514222b4c46f88cb11b61e241bc826513c201cc27984890c4a02e41a783bb10ce1d0c5a54141888609944f089390282273456985a105fe16d4220815300da13dc14781070f9e17aa5a5c1010a492d1e26185f2927319ac51488df11960d8c5a2444388861cd23c0cac9159e28fc36782af059a0af416180e50baa216c03480e901ce2cec2a6893911be288c46583630f022d1249cc6cf15921d4c2a68b3b159e28fc15782cd057a0b0c06780e50baa216c03480e9168e131c4de83630f0209944f084f312720d8c4e682ff00da207249cca330c7e140456c893916852d1e36780d301fd2d1613289e109e611ac31f82570776219c1748ad900f2140a5a1c03307b11e063bb84438fb61e0422182f6967f05ac3924b3b89b6136424448cd915a233259ac7690de9261e4c38e0e96672b447a985d71ea9176e6a885da966305b42eb87d6965f346c1118d1c9123350c6a78890832f065c0ca893c91af24a477c467d91a2235c0f043b58cfa0ed2596c67f0acd01ee04f840900f5151e1c0884115ba151c1f04b2990820f82593c04912ad2c162318b0508c92c96195840708792c866418c810e0e1c1456f428188760a0258fc273024d0f262e783c8919f0f1470d48c99192233c0f04b1d8b9e101c2db833d16a60e8a58bc1dd162b027c22d4b13959e28f431b4b118fc61f940f0429b85d20a6c42048cd934a250a32dc8cd0cb52c3e1ab84c307c12c3645787690ddd1d3e0d0874e9617023c046893c96132b44389836302cd053e389814e92db083c23548a188f625b44504b0786c6175445c4b0381422bea580c2951ac235da57fc59f0b2e0b4257ec40503b92bee22d8b4508b92bd657a862e95f32b1c33280fb135220f214ac89d0529159e44e8566854f227415346bd913a1af210cc89d04312bd65bf862895e7175c2e5862895df13cc31448a19142078a576c75f11021ed2575ca55045628ca574cad106c619cc05384f68f372b3411482e50f352b6e12b863709e62b6a573cacd0c021e724b8ca5512e12b96263880f00be25a2027c045009e09da571c04500aa116a02fc46500be116a319c5cb0bae18ca19acad312260cd24f3c9d113cd08be117841f013a19da570c5e31cb91f4e6b285db0bca1f4a56dc2290b592b6648c883303c52b5e4d484a9122626523cecacd10aa2c243ce4ad58cde22040dc48fb906623ea4cdc18f037a18ea3c7c8870f1d24c62da8650925f24c4497846a8d2f1f6c34b43f39372266a101ce231c4a080c1f945518f761ee4338855107ad266e40481e1119a266a565c86110d22b7a562c7e70eed23ee48c88fa80c301844ee4ac3861e09f4052827695832b4440e854d157f029c3204abd8d521baa3e4c0870f91207640e8ad08e8705cc0bb87430e421ccc3d549c9812a272255dc28b050a2b72473cad102c6239a557c8dd155d2ae6143816311c521962a68864956f0f8457a83dc946f28dc5278a328fd71fac3f681e0956b156402b83d695672b1c1728ab1958e047c4ee492b896224aa41cc8cb10710ce619c8ad0955f1b2c5104aad941a146451743398ab20ce2555cacf155328fc5644aa795a62734271489d9b0a0bf46c140c9913a03245528cfa819303246894aa59a0a341c5938cf2954738ec48b8e388f571aac3d54aa18326079254fc6fd0e060792548cb2904b5132626489cd159d2a26356871a9503237c4c9435586aa0cfa19ccad10b9a0ce2539c6c50d920782538c9cd06f229da537c013001e2b4438985cd02d20a3a536c06100ca016405f4a3194622ddc51343d19cd23be473f89db12510b4e56683d105a524fe4d4893e94cb08ac3d8474f84361d3a52dc54514b339ec73e85e31cba1a1252bca5506e1292e56682e509120b42524cac90f7a1c9c31d4a3b811a097251ccacd05ca034c168426384c62bf41324a2d89e618da271c91309c5288648f89b91325287646d88dd06ed1e6e56682d1161a0b5a271ca7d106909be56885cb09c609ba35dca3f0f350aae35d82ab1aae35646a78d431661285e30084870b4128564d28913133d284646e8a28941f08d4427477583a61dd241acad30c4a2e0c3144783959a068441a46e98d9e192a373c5cf0f0515062a086e8856715043734295852a0aca44ec0c91a291ba644e86e885bf227477242c585be39dc74842b7856e1e7c1628e0c913f0adc70443c5856e381a16fc3c5113d037674a82de81b7036c06e4a0d8ab62b4217ec2fd158d27c626889f093df00544f749af82f226ba42bc857159d27de30282e501a606843a7473f8e9a1cfa3c4c7e70ea6218c126474792121a443c440f9935203e2004ca530011196e3a3865a8fd32b441b1855b09ed1e063f38ad30fd21e022ddcad10b9a16ea103c00d040d0e461c889f68823137c20849539e023c0c2948952859f0b3c566464d8c9a2b3212cc25704b1159635c85648d271a4c5634a0991ba236c0f04a03959e29f40e34a0189b2136c0ee49fd8fce18924fdca7d15a527e626b8ad093ef136404949db9d260b7a19bcad313b60cda4fac66f0f6127ce029864293e3078411587330fba279a07ccac7007603e24f7c713012527b64e68a7d0c51037606e81dc93d7034c07e49e78e460cca4f2c30f05ed)))) (q (q (ReplayFast.packedGroup 6 0x32c067807302a6018c074891311b623741bc89cd14fa175409e88df06c6122417c836113de095c1a0813b08d618dc0e481bb069e0d8c5648ac115d21d4c335434f95921c84504872b03ca000c0f18525090221fc353880f0e350a3e191825484971b3c16482af059a0af416180d3018a032c0678073159e054c03180e91226236c46e8379139a29f42ea813d11be083c125820f03de2824395828f00da1f5c40c88fb0cd20e9a147c527147e2b22125c48905f227bc12b846b155504ee12b84a11286023c4d480f081d3237c1b18ad305fe25dc2e581ef09e6168446a88dd11b6282448b81690c8e03a4125836309ee19c41b1855b0ab222043af8669027607dc2d3828f0f7222cc398881903ca22ac5648a3f120d04ee3af8881041e245c1b1834f122e0d8c17483df098e112c4cc894b1352271c353872b0cf203c4020813b15910d3e17487b907be131c22589991296271c459872b104e2064499834e849713dc2ad855911021d7c57681b90f62092c22188ab0882281c4594443938e204c3958aa08497092c3924441841e0d3a1d3c36309ee169c564875310fe156c2ac828f0f690d3e3298b99120d0a3e0fb8ac9147e06b44558907140e1f5a09dc1e3000a06b2031c15306c601cc06980cf01960b0c15e82cd055e0b24367828f0a9a018c147854d02a60d8c06986cf0baa0d3c1c0808701fe26f42428ac105d1018e56982ff12ee04ec2e585a101fe245c2638995070220ec4d488230882121433885390a6e0f9c1d383e5159203c43a988810b1a2d1c3f4850102ba2c240b6813f03c6154456e80630885163640f8b0901c9110e3e28006869f0d3c3678ad68883131c2428039048d0d3e147854d02a60d8c03980d3059a0abc16486cf0702208c07f89bd01e20e9c242403180620f8a147cacf0586033c166815305920a3c17f89cd15920cfe51f875314510a3e44d828f0ea62b22147c06d051e28a451f8ac8851f0d8c4e68b9915a6172c27b855b0ebe28aa0a9cacf019e032c3a687131676054c06780cb0e262b4c567828f124e1ff4387428f8002033c065871315a62cec3a68acf051e23741bc813c851f1aec5644153891207bc0a98ad314fa0a3c49389250d762b22147c625109a28a4555415395a6237446d834f06f21c3a0a1cad909f104f656989130e1d04ee56985cb0b42245c4e041398cde29543da410d8c160a52072c16d0f6102d65558a2880ef2b4c53f89fc80e701cc06280d3019e032c16182bd059a0b2436780770272032c0678077122603940f78acf139a02d44898a7d139a2bcc3af8713021902d638787fd141202d427a413995a6172c38985a10cba0bfc56787130272245c4e083630b961d7c440813b1732057434a855b1456237c1b180a300b6112c09e82e90aae15241ef85b50b6219c459a413b8b961d7c0864139922e0d8c0f785cb1102252c0a3814303de220407f8a8114121a9c37586f1027204ec0a985b50b620ba42f583f88287016c0988143028f131c4dc845c828703fc37886a7141104360b487e9155228ba074c0230036054c2928713154d03960698acf00ee1b3c03980cf01960b342448ac90002244c19d8a7d139a2bcc1b1875f147e19ac5088a2f06f2293c52987110e1e1c4c17c8673067e203c0728ada81cf078c1748341077503965028586816b28fc56440a9947e28ba03bc6cf05920abc16682bd0586034c06780e501ce03a459d854d00ee02d42ea8b4706c622041c08535159e14fc29c8ac901522734562844f02860a2c13e885b1072016c5a240a986c60bfc45e894b02d2226c09e80a90e4902d603b854d1676220406782c3057a0b3416486cf028e01dc1b1854d1676031444086cf0fe602d4051805b07022b3c489810d0e1e2ba417483f9090a1baa0a3cad305fe25dc2e583810a6a2d1c0a3836302a616c40a1c53710a20ba41f083f9090a130c586413d80b6112c476410d8bae172c53e8626816b1fcc1b1854d1676031403980d3059a0b2436780b5098e26e42f7845d122e16342eb87790c4e2e6c56740b581fe1fcc1b1888111be14d451188dd11b62b3c5648743069e28243bc86a709de1bc433883f9026204e409d883b05d2130c320850d093501de06986cf11aa26f407f407380e6175456480e901ce1d4c05a874d16762b3c51f859d0cd628a446f88cb06c601dc03480af0fb60504147407789f201dc0528489028202e41dd40b5959e1b3c16482cd0586034c06785d508862b242a68441027a28fc05a829311aa24944938aea816b110c2a680730baa0d8c05a8141014a02bc28140b58592110c166854d070214d41b18073016a050c08683e10986126a3edc1070f1302bc0f1478190fe1f6c39a44418b420bfc21f89170882054c4e0814107020f82221c13d15921d4c03980b50286175416182bd059a2b3c51f859d0cd628a446f8363088604f45648753159e28fc51488db11be2844335859d0baa0de4489836300d21c3c57486410282041c1ee803303c5110e56985a10cba10fc2da85f316510a3e01983dc827b01cc05a81430baa034c06782c3057a0b341648acf139a04f42d08917052504f61b18069021a273456985a10cba0bfc2da843f02a617ac33985f3020e2b740f1813d16850506034804312d101ce2ea8ac900d2043407480e701ca033c16182bd059a0abc16486cf159e) (q (ReplayFast.packedGroup 6 0x218c3258b690c591ba616686e8854f35841534adb8b622b6a5b0c3c516c126de58f89b680cb01940f14b099c6208b254ccb2d0bca2c224dbc56513cd222658a89e08c6326dc54c88890c6125d633789749097380c425426d84da0a425bbc8cb14552d163668b4496eb1b44062878e96e71f643444b718d4e1baa5b7c66f03392db606384c09677220459d4b6b913e386a160c48705812d6e2da8b5a96cf13cc53e89769273173c49c40738b9601cc17f418b831607925b2cc83153e3202594c18b1651168e5a885a296c7082c2b14b619c362d7e718828e905720ac7284b5d8b6e02341304b5b8b6222ba5accc830ed23202323c5bf0c8d15de181857696af3b5c3454a5b8d0e296a551cd2d1a6a15a45514b1d9cd639fa584cd2d05d62cb41ff429b93721b344cc429985360a644204095804202542244ae59e0223ec78147f7952e201a178c41105e207723a1c6690f6908f6009800f1611053e11e8013029d1af60bd87f70e850e36008800f07190ade35e82b68433086415b46bf8d7a1afa1d3c2190d7d09b6161826c845b08b41d34ac5845a395a147c22d1ca90326064828e854f35f4153424b9a22092a556c5d715a112e629c84b88aa309442a84a1793722b92507ca1715a5204650488108df31fac37c40f785fa03da2e2c5c515990f2e1e58ad28cf319e4566472b8e562b224fbcb1d15a527be3668ac4935f283c566435191b60d423efc175135d1f6e00889ee89c7138c56944e9843627da24cc74d09d108be48a87de81871f7424c4035818600d2060c0c1045d1a5e5558aac8acf1a5c566406b80d61f6a150c2a10acd2d562a286871cf52c4e6418c8116261eda1a7c34f0acd022e04580be84ff09dc02e827e969f35840864b4d8a4e083c12e4b4b959e28f4456846a968b26e4341467f859215a2150c2a107fe19fa5a1c9a511962672239c47309a92cee33687b0966b26e4404899896670ba41dd4ac38d520eba157ce2f055d1b7630186dc91371b4c504482b9c062b0a2adc75f0ab508c60ee823111351286250882a8e970d8c3a54b2f82c6078a594c6690de92c5e035845c9187320c64088c30f6d0276262809c962b237446d89f095d72bac2b34b13800a2a7a579c8d513c1171643f85c485bf0b7c77c46dd89760dfc36e4aeb90ba19fa1e4c23507910efe6fd8e0f0bce0efa56dc5c106792b0e70b88ee95530c1c11282da95470ffc6b04aa18b3215fc12e4a81934a232c4ca419395a6172c0c94309861215da532cd7b054d21367808ad91e051206240884c93fb236c4fe413b957204ea4fec99106a1067e2e581dd05f2067a4f3cd0f049527865158b99144d08ae268822b145d09261248b16916b0f9445a49798e762b624b9c33b120d25a62d885ac92970b1c4e9409d883e02721e5c5b7079524e620f8b149263026414147df8d221f7a483c2f913de0772477ce2d055d23b65698a830fda1892461c1f9153d1a7e34f867a824f0854064828f1a76176c69b8127117b158c16440078612001a453c05d00d6240a450c9a5094d1f7e3ef882691332b34062889886f70f941bd409d813a116a44ec2c91a6d217616485dc8d5f39c473987d9109917de35782bd8bee0af2428ce051c2d21364b988a081cb039413d484b9c2e3994416ce2d10570abc7284517915a2c4a230c46508c20d5c28b480f94fa29da14acd77052920061648d371a951f3e232805f114d1e7e0508ac28ef32b4c3f583348e97017c174436186c2159a13cc0a115760c2c13c47319e02054c781472b8f7a1c9c31e4725939a1c32388c12d0f9d0b0616081dc806b00ec01a46dd882e12a4069849e8d6b0bec25889308c370314172861a8d072694465899e8cf322042e48b7d0c3d194e56788ad147a2a2c23546478b6219721dfc681077d182e06986d1138117c64658a328bdf2b343f9897885532b343a987e70c9508ee11d82a91cba178c34445d98ec214722d3c09503c511d60b6836e8253025c0948475017d163639983328ac30c4c13f4301882e0c0216bc30505ba0b5a2adc87d10b9154e56687530c95152e0f78a088943383c6fd85e7100112663ad873313cd06560ca81e088f70c0c16d41bb8ada06ea221cacd04362152220c7d903c60b8e738847b1ce50b1e7388e730fb223bc2184193882e0ec20c5c18b03261ed2160c2f90a7909ce35a82bc824f09cc093423b954609cc597889d058e1e7c11d82e305823a2a200cb2f04e6212a1e3caa3165e09cc44e85f105c620b42ec879f0476152c2a943bf95461a0a1d3caa30db90e1655183c6854309cc59782a085d709cc59782ea85532a8c5978273113a0aa2041c27301050d861398b2f0ac10d3e1398b2f0931084e1398212841709cc10542c9965e100214ecb2f0539002e597800b1a5234fa138caa3165e09cc44e827085872ccc1c242bd96660efa157caa31c850a3e5978d2684972cbc692422d954639120e4c66d14c906ee59986b71055054e56c81f7103104ee0b18287089e1d2c13d40e982d2230a039cad3076208b417c40638d9e0b2415782cd057a0b0c06980c50196033c0398acf02a6018c07488db11ba0de44e688df06c629f4489813d14ee092c555889b09120be409d89ef07420eb412b8ac9104618dc3a98711075219ac0e681d103960a3a09dc2c9055e2b3c55586cf059a0af416180d3018a) (ReplayFast.packedGroup 6 0x8400c821b0a492e5e58f8618970b086c1728836880310045644a9b958e24b4558418382fa060c190890d127906160c2818316c90ed61c083b4920b032410a8cde87db0fb448245d795a2175c54d4267958e011c1334aa987022e1216ec2dd155103460688ac693e700444f9407380e62b4a3fbc91f0fed248e4918ace8c5b18b45664adb87022efa18bc317159929d65cb8ad2949b2b6c569464797462b4a2d0c64715a50f0656983c10b41249e53a8ad2811302245ea423f883e08fc065807c8847249c211453d883a14f231aca4d0c69053e007814e97172e2c564452b8e9214aa5d7c04701e52d164e6875680730f8401c83d685cf273403b420185ce080223cc257068a11e252cc5cd15a1037652c80dc950f1d2c1b183e0950b2a145438ade95ef16d438e46c9941a28ba0dbc2e9036d0c261848ad2836f0f7c57b83e0832b06dc0ca41bb9e0e3cfc0dd466d95a2190458d84fc89db19b436484ec957f24245a24aa18d9a297e4de80fe90eb28fc56440d181a221d40ee4a3b939a0cfa4afca7d1795248e3948a7f0c7d091e25d8246917b257c1b486368f9b1d4c3e647f9802e004417c85cf08b51d5e51e84f48c3333cc5648cdf0c1e22f22f4cabf09ed16663a98ac88aff0b942db82291475135611485b7116d11de56885cd12450fce0ba817102e60fca211c7f9104d02f65648601159a17fc36687570e8a19d43fe87fb09aa18045648acd16a627bc563857f0b12166405e828704be02ac03c87d6817b11dc2ff89a90c022b2456686cd16a61d1433a87fb0ffa108c1c086190b12147c05e854d15a102f617481e3077a03bc05e864089ab28244ca44778bfe26a43008ac9159a1b343a289ef0cea1fec3fe842314d2297c56389470eae0e0430c857f0b3217a42fa801b003a0fac433804104ae11b429f853708d6083c27d8aa115762ebc5858477096a135230ccac90c022b3436686190042007c00c8ac90c022b342bf85990e8a251456382fd14d92f865f0801f14d92f962a6835f07ad2f8e568836315812f8621d81e304be01e4471435586820d525efcac70082048407a48a59cfa151233ec67d114929ae55c84dc8eaf1804492892714d61d5a5eecab917b7078c1748359156d0fbe1f78aba863705ac18d82828eaf2b343ab8674948b029c3e742c9948a0b225ecc34716492e065c08ad292f3244c4bc8ad297af2cf41ec46f38ed222bc3794b8995a6172c38985aa96f72b3c46e8a0909a22e2229ec4e50a7928c63a68a3116f62f2456749f3833627ca3e9cd35112235443e940a9840a02a25eac46f012e047c05f4bd38ce219bc1234bd189762f3e1b1805e8a2f145c5674bcd89b613640684bcb95a6244c3124bc9947e28a25e0c0a3014213ba5a0cc5d05410d3e6a1834e8e730f645a083de8c8b245439c4085810a1912551c60f159126ee566822710bd213e56682e50436213a164c9a71375043658f86b919f6279c2b182c9154634b417583ff0219162e00c801b003a162a5d8c2230452193230dc8930c35232646487df03c12d5e2b68b571e112e3e32f865885170e041454b818b9a0cf2355cad314fa1aaa07dc08101f52d1e3b08bbd17011aae355862492f3245c4898b96884b269421284a68f030efc34246119762078a271c3590a050e263668780863b014c0ee42018b7a0802184c3790c490a2e5e08acf158e184c3a6838909c62b4c53e89130c4a18a455687fd0d9a1fec30884230aaa2df4111874d159e2f045698a7d168e2b444bc816b09b6136447c873b061222a41bc81e703ba027c3bf827705160a1c21d831d05d22ef45c785b88713184c5638ad109b613641c44bc7904a2774034845c978b027c4b24bbd87ca2ef25e1c3850dbd2f0630984d715a12efe29b83e90b711ad62f486b485330f941f58298862f21fc18b43f588760fd455d42a392120a8a31ac8690c690c5e3f8864c860b2584238429f860a0c5a14cc29f05312ef61ab83e097772c7c5c548d385fa234a382cc830e0a32025dcc7c10c792ede454896e976b0d640f14b859082126c1de4b4787022d1a1b3ca470e520d9a5a3c555170a184c3a68bb5168e2b4c48986cd04ae2b3c53e88f90c4a18a411187fb0ffa2ab43088b7d12f32b441b1816b12f213e25a3cac70c2602e456884db0711174e2e98b46976b184c3a68b8509c62b3a536c43b14da078a5d9c43b04bd2ec604380be871310641c481dc975f10ec09a8aba975303bc5d443db809a0f6a4d6cacf147e27342354635935a18d25d6c12f026a078a5d5c50f0a122b72548c6cd13722a425d4c0bd09f12a462128a1491a72a444694a7b8876216a31aca7b0c6927b64f68ad28c2326f433e80fe84a719f412942a393721b34308429f85460a7c0f14ba5934a2e925d3c4870a692e96465899c9747135c3234ae995a2172c5744125824a13524e5c9cb1e012e86504899e81c302f407083dc94db021c53646578cae07825cfcad10b96207a228c451089a0f5a5cec67112ad2e5e11085cf0679171e2e38b46972719c402b86ea971f12d424d4b8d85fa03ca4b2c5cd02d609da44ac5cd11290a5669a896505291ad629c86b49717159430789e697131c842354b8790fe15ba5c2c61309ae2b4211ecad10b9608f25c0cb7d0a392dfe4d9858696fb01345bcc3eb12ad0e26029838896d312ec24f462d8fce))) (q (ReplayFast.packedGroup 6 0x352c153420b8416279c1258aa516c527ce2f98cfb049630b46708b62936f2b2466f860f136d24ee45d889d0c1e33822c6c29d0b1911e62b4895f0556224451940b78022095c23c80b7127613cc5c4428f9c660a3a44fce33158908b6719822c8d83227c36049e5913e38721e2c3c50d8127661e28e1c920b241469c4969920a34ea005c905001503260648d3892bf032469d45698192002a200c4010ad1177620085dc9177100469b4565963e159235ccb1f0d71082e1058564885f10b421742118fd608423b8c66b186d055e302877116d103661bf80d882a305440ab434f869e2b32269c4d315a11d661c988ba8e1702844f243a994162b32180c30115a509e64af8ad282df12a46074165939a0ea20adc38313e505660b2816f02b6056413c42e785ce2b4a12fc25f159918b64ec8ac68c332bd456945c18ce20c4c08c86ee86f70d5c1bd42198d4e1fc4385418b833a062a06ac37f048901de03b8acd15921d143164077871237ec4658a4300ee31b41058913134a0354564875913de08622c6c2ab12d108666b786b90192337c5c5858d043229942e08619061a06841974a43939a2b3a03bc077139a2b3a03bc077109e27bc5644077871237ec5648759159e244c3008b2300ee2262519ca65043125a661582188eb31d2452188cb14511c5e3af8af28e0f350c1ff82ba8be7082c35c4089851202222e0cd3b1a6e176a1d3cd4307fe30821c4ccdf042a03242e08cdf042a032400585f3074e0e2456445f39a5a34e415586bf0fa62c7c5c545c19a8617041ff86bf1aca353c69d8b1f17150e9e66f8215019235bc1d3858d163e2e2a2e0cd4300160ffc15d458d801634ec1554405880a1c5a108c2110b19103e5048a32869f1d642e442eb8b8225a2119c2eb04650aa664187071901097e43182a884672a641a740af815e097a048ca7d159d01fe03f8091081e08cc37245d18ba217ca38fca230bd518e6023863889a7172c269468187fe2cb2260c4c1158d022e144846f011516360f0871f0b190cf619e80bd09ae16b230dc6010c350abe47782af130e1a0261cc08d116d0ce6568835f067130de2988a2911be091240ac2230626205428e456f937215ba5cfcacd138e1712439cac7011a12bc172887289ff135c30084fe947305b44fcc9f9173d13fe11484fe9417181451c490195a2280440f4497811a125a45dc60511751b3e506867112020912127c6cf182218720bfc09f049e0a0a0bec18102fa05fc0e681cb11f6282a27fc40709fd30d626b8a289867383c2f386d6892b173424a411d8242012c08e43f187e20fba122c4bb048930c6112867688f311e45674c2f8ffa1c2a406c76311ba2032614cc2915992f6600e8bd8985b33cc3078bea98571f4c5324b4789762d1a19ec4f116a60cf25cbcb970bb900be1c08b7c802f005c0088ad309be0bfa013c02f004d148646f8aab0a4213d23fcc03903c51b0e3e786408d831b0436189871c350d7626280a106ba1fe22b1cb1f0ac5025e08f8097023930a63af867497d733ec4f34b7194e62dc40f043018bfe0c021c7c87b071d2bbe046826116ba2bba4a1c94313522faa613c26f1451309648b8417094d0dee011801d06f503963bf80e488ff023c23f4c2386060c4456e423d95a2156411e4a2b94aa2354515418982ea221c40889b903112bce52a8af29843353c6b24c1f80721f3a2d5cad30b96101c2d54c1d89a22f2260dc87b111a2b7a05dc3630b962b8c05d475791961d5a60ccad1158e2b3406780cb15a616dc5698407171115be443856e8177138438980bb004f009c1eb4c1787be0f645068c08982b29544fa4469896a11a45824c1389762ef21b0cd2d07fe0d82608cad100c62b1a463c8c70875303e4d4891313310dd651f8374875328fc1d4437b86560d1c1bd4517959e29f428b4c0d89862b722f8ca3d0be1302e0fb819d05d22e72604c8df0702278227fc5cb09fd0f0e1e18ad28e2f0d7438b4c07980e2b4239cc6710e71301e0318ac6980b28244c94b4d95a617341e0455b938e156a217c42f1699146e26388d8816b1d3428d80b487b70ba42ac83db107d300e174835907b9300650683e097ff293c51a8a2e97fb383c10186d68e7b235439e4b95932e2e544ca41b786fe06da05dc0bb005e07725fdc7e514112b5646a8aa0915f237411b41238246141c28688ae83172b540c54bf9814602844bac8810d9a25d23e5c7cb15a11e4e1b184f88b1b1e4c2c64bf7959a1d7c33a40c7818e1b3c4c9496b835e250c4b581e497eb2b442a684d70ce52fce010802307020ba41ac854d156d0f0e2e583c281b30bd425180d893e7033c01d89f28ef327045408e0f1bf6233a328c6ad137221fc36686f08b8f17e42e345eb91b623743bc415782b2055c2f585c685df0bbc328470d89a21c323cacac90e9206b43ca4b4392122d0a5f8c6bd03c12fbe04684d48f8b1f141284ab5898a0d8c55a4bed959e1ca451f81c697d724f404780f297d32b1c172864e917b028c356827a907f20fc0f14373959a066c1b94183959e023c0468a7d1616060c45e4be780b61dfa260c0c70cc9036606c84c09017100c40541898d5a0622045c09901152f56566884f16462262486ca97101d168e56985a309e1203e48689cd101d09262ea824897972b4c26b85ff03252efe56883630d29091e1c982469747) (q (ReplayFast.packedGroup 6 0x2123eeca55139a235435dca3f06e119fe068867f10421002335ca3f0e9228ba312ceed0e01185635c8c3e8bfb25a444841bb9e163b7c77a86b7037517464528edf1dea3c34161826d04e615b4783868b16e62132038c6130e9a01c42f58335159a2b3c0388ad31592244c1868a7f0c261d343128a3f0e5220a440b874d04461fb4167852d0d7512fe25f85fd0ba114c64e68bc880132a4c004437384e609b2038c07115910cce11e82fe82ff26e45444071847a01c44a88ad1066a2b3418686130672164c244837302d6172c20f817f0c2909be33289dd118901c64a88ad1066a2b34186816b047a0ce41378acf02b6308417c8bc5045e254456885cb066a2b343948a8b147e01c430083631052149c4b785730d76234412b85310cd6237c0f787dd16fa0ccc3ed816d13ae3082038c335159a005c038848910bd275e4eb84fc8b6717b42d984f093af08fc56c497f94ce275c4ea88091325254619a82291599090612081e48d633c4c3584657941215cc32b469b8d961a6a414cacf139e20a2494ced70fa9249e426813512a524963a68c3a8caf202432b486f934e21bc4f1478995a205ac2e685bb01be1e22468ca090d751f863a48af2858b1a141624751849609b2384c04107d60eca37fce650bce20b2371c20b19bd19e676f8678858b39ec162468b8d163c2235bc9290dfd19e64948efa8c4339ac74045699cd21b8a15dce691d010a7614e82ba855715a41554545853a0aaa1e3cf3f0e110b0e79f86b684e73cfc13942bd9e821c22148cf410d6d092e7a0827283fb023c310400b878e241410a8cfb0ac6092c69a85db14ca233c5af8e691cfe276c4948ef91a962c047018e1711de39447328e7b0a8a3b7c77a8f0d0ada0af400582ab0d7e0f141c286df0afa1c040fe829105863daa1adc35b15a102de00a80b682872ab40a1407180e22b4a2b3c8d1159d0fc64de875087df1f842b3418987e20fba0aac17102e606220a8c15502a110de33c8acc880b10dc569421f963e2b42042c21f0109100645d840086fb0df4202415b801a056a45dc565117501f603e81dc91eb0e14370433995a2137c19c45df9196177a468c8ab140e18aa44fc6cd10fe19323f3c9b915791f8e56887130672077219acad10fc6184c26b8ad30fce1d3419a47a392a604b4572470780161c1a361c9cb188209043d1435b83c60d6c36144b79bf61ffa092c4b7024921a67808f030fea144c58947e39592184c366877714621f8c5fd46798ebe19e2422c4c7097603fa421c91906f511be04c846f120520f646f89568e1f105c20d870e907721fc5b848318ab20352146cd59051a355a3fbc0230042080a3d7c0190036080a3d1cf011e06272c4298a0503551d462638bd710611d06098865087831e8c3d78a2e829f1d344e683c080e301c40a7467f8cfe0342157c2af1ca1062e6a1818a85b70c3460382da8bcb1d042f282a68e832274519465591de227a2efca3d09a228a22b3ca7f0fed150e5b581c0851f380c147418b913a062a28dc89d0cfd130669a8a0a851f279414744bd8bce2d8221bc22113ed10a66b78c111ad9109e56885cb0e26190204ac01901290c56506854d09810a564898a7684a31f042ef42479a860ffc57541c18bce2d7a0d2c3ff052900b6307889d0c1e35b401685671a86062e6a580d187fe2c02016cd2d17250046102801103522512012cac9148e29240d68b8f03c900460d48acd159206940168029004a004400781e7001a081447a8acf15a60de4492843705fa275453e88a9124e250c4a88ad306f224944ea843714fa249c17e88a912861fcc4228843044621842148a7d124a22a457c89d5158e12a406888bf107a260c32a81c1048e25fc0e78aad158e2fe456883150f862944128818b02da048425e8740862b0c8c0e8818b097a109c18a4247848e2b42214cad306f224944ea843714fa249c17e88a91286073c42288430ff61ff443088690a3623442a186550ea210a228dcad10a3620ea47ac1a9040a19d23a8c8f50ea127662f18e5d1cc919e656686cd0cf109f6189887d04f9218e010801f00320bf44318a6d158d16fe0338be687eb15341fa448d91be131c246899289831d7c51344639c06276202bc67100ad117622e8b4908c50c565638ab9062a13022b5ce050ad513f656884f916a213f2204c40915f90cf62df85b1067922c64dc86cd10fe2a222d3c21f0c290b6656682d91646188a140c5a70501062e337818b116131067808a051e052f3e2e58bce987f15946168ce096070d8c2ea84c5160530f63078b6310b927ce67989f2851f2d7c14789871c2d30ee5e48ace986f0cec3898bbe98571b345104c2182b60772552c8ef169e1ffa042c09f0812021201fc2fd10c60b42018c03f0061267626384bb1339279e2968a4a87cf0f9c25a83e08dfb244c48b83c281f72b1c17280fa8acb15944f3824b154a158a378c6fd0de1304e2798a7f09e1303e5968aa310b92e4e33f8b0107fd2e2e66f820a933f26cc4d1899e96770dfc6094b1f89b20d7c40e4af595a21534336405780ae1ec2442c5cb06c6027224ac5cb110908e611c84948ebb1d7459d44cb93722e4a1fbcad30b960f2a1fac363098a132a1f7c3ef07ee10ea1f7c3ef07e9183630681ac958b257c44844cb8c2e132c0ee4a998ac62172521c5ff01fd28ce6a183ff1417) (ReplayFast.packedGroup 6 0x23220c3cd6f19be085409c807119e62b243078beb08f225a44488a650d8213945678e871dae39243f081871dda383c6fd85e70a861ffc27341879196196c0c34097883e173c11a80c5061e1e7c13b82f90676014404b842a84ef0b3c03a827684eb23544ec40d19a86297c068413982722b220cfca0d15a20d8c2e589390e261fa45df8275033d139e41687c4891f107c2474187947a19142ca41559d0e1b5c2a183850f5214aa09cc58f045e2b3c5458729147e04e40aa882913e104e62728071159e3bb4568858f045e2c5451f872901862a2c6798c6d109627cc44385e710de1d243078e491ade2b4c7438e5d0b960d8c76b88291012195c40889f1030e221c3a48a55027230545b784e7035a159c45941878cb6061c7078dfb100a2c641c484310dae2f0c2be86f7057a09b41258a6711ae276c3d48b5f119e29942ed8b6319bd2c6642986a3033a1bd44df86c292933a1c47a8b1d0a55163e27287490b1e2424567822f13722c5434d8c1c9113242446689491685163e272874915a62b3c568888506c60d74583884f0b1e08bc58a8c1d1112079c506869503b91f1672e8e49163101be02083eb0096048403788870f890f6672e8e491d0e150c3ff838507b214ae2be8b5689cf1d342958ace87b3397472487a905760f6435744e595a62e3c27284e70c0214bc1148a4a9727242449b8998971f2b245698601171e06a40d3807315a12e3e038874907022b4c3008ad113f22fd42a6882306c605b429c8537046a25dc167813f0626308c60a83e696e72fcc26e4b1f9c920a3c37f8385163d1bfe724828f0ffe392437f82ba90432d8c3c0465f8cbe2b223fcc61519e6020c410410382061fe245dc7b70a0a2d62410c8bb104220025b7c9bd16dd11a61b184688b872b442a685c28cbf197c5dc4b4984662d22281c1690a05297e4f98cf31592337c3078b63100127663688a5e8c432c744ec862095530f9c55448a1922622825a9c0a1098a2d4a5b8c89305a52d8676b87d496a7278c5de844893c7012c5bc48a5938e278c0f0484b971625a23c0c51b01a115064ed8540851b383c72e8dfb07fe350c580884b1cba229414687808a83150449446b78d6e19e45a94b578dee276c46b8b53857a299c125826c91db23b456942af8ad60aba30bc6171059227644e8ae104590dce46b86b706e52d465db8ace86e70f1c53383729623155c5a8473591022c4439a4b518622171a5a6cbbf05f12d264e9856b055e39925a2c54907d20f824b2c235061a259259fc7d51e0e104a2fbc84107c5104e38086b10bed0e565688395067208f412443a3844217341d1841313852cf6338813a9613095c5bd46b38ab22c222fbc5f70d6609b20d1c1a317922b22591c4d10c4d275e783856c92d7146c4eb4627938e189a3a8c8ab12d50f3677683cd0dc23b5c2a08750963f15f44ed87509637235c533492985be1c0415e826d049624a43584b19870a15f44a5467f9a5a19fa589c8df01fd2c2602683f0929739944a586210036007c4ed884d0ea3235c35b8a8d14ce1d424a5ce650c42276c46b8701057a09b41258a670d621fd44a587d4897f155c18884be85873c3416142919e1a0a42358cf0d0d6115b6786856c951b3c2c1484a679e161ac2520cee11de91a3676f868c8bef3c4c2fb42bd9e260af21e3cf13078d1ace78986b28ad32c242b4422d845a15a21c2c3850ad11b7e58486de8dc32c24370489d845a1b822edc89d0bb523be4778e528c970bf4172864a93ef2ebc563493b862607d44fb467f927619fa4e1ca6715a505462fc8150872f0e5c56847af8f5e2b322d9c5b315a5249626b8924913f227c566400993860022437ca4110dd24ee371893a94f3180c07f41518632054253bca79151a29da318ca530c6125ce5648a0d0cd502de0ee80b712e5015e0b680568a032b441b184c5141a140457c85e9167a1f3c57ec04b182d2be656885e9150d189e31381e087eb2b4426b888506ba15345df83f48c532b4c53c8a8d0c5109f613e80e4946b28d4527840e85030064140491b93922f721c8c345072118363df87c30c1923b648d88ec84930d8c25d824895bf21dc56f4aeb95d20d6a399ce5d079a1ea2317c9cd0ead189e39983d288172b4c205862e83773bb40dd440b9736189a1c8c40b072106ee16f8ed703752a961b18038917722ec6a5461783161ffa1cbc5d5072e185c0b4890095332b441b1855909f12a4e1868b3e95132b440b589f894cf1c4c5a64a5194ae1d5c5288b5307ee2b4252bc74d139a0fdc568474f98221d3a4b6c28b19c109764b6825c949300645244a51817a232c5a24a4980421cec58c85d885af0b5c5664761861a086c3b044a386aa077224fc2f50946127a523ce5d0f5128ce186852484ff05ac18685cd04fd28a660181e28a070d8c2e58502872b15640298395048924c62ea821b061a05ac1448930944f34b466f840116020ffa3d7c75f12890f6673287af1059035e06b83d89417350c1ff8951169d238656688e1185127de33887ba93cb1a941d7495199e62542140c30f0436007c01089c916360a02146cd2d051a303a4f1c20d0d3d275e15383fe92a32b2466f860f153123460f48892918b2a947284577843615da40bca3f14ad1fb64e6866a8a2b14544e940db9dc23bb43808ef51e1a0b0c1368b5704e502160d3889301b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab4453805f17a2131c2468999132608842068265047e033c10789ad04ae24cc48388270a95099e44f822913ba01842c185a88487023417d85bd04c1090601f83351599072646b81c88473150c4c38b5e829f33cc0a741c9951a1f540e4418f86fe12a423581c70c7e095c433818e8393275c0e442359562044404a422f863e0ac2108c03f086d071639981c483f723d458e857d13b61bdc46b82bd14ce0726125826c838b397437f41ab847224b20c8c307118105c60b881c882af00cc1f1407190a2179c416403f80e22b243a4803f0c0618140ab8ace807f2b243a480710dba00fc567815795a627342f58530807f01c406986dd15a62a0c1bf84a916d2106c56885d506c612ec56487490a9a025c5678191147e1ca438787dd05ce27344558223007218fc0ab803f031d06465678729135905f6170847a82af01c4069852f05ca0b42091c235064903461398b610d61030e56789d5105d025e1c9815680e3030c03889ef159101c65648071147e2b3a038cacf15921d24061829b145601c404b8ad106c60cdc442853111be034204bcacf012e12bc564886f0e92030c4898a83135212c403880c505362b4419b89cd147e14c45ff866b0e52284446d8a530fd629dc407817d0d221eac17289af0b0a17e42c98123166105f6564893f038a256c30683cc812f025c5648a3f159d03463a48ad10b9603144e6866b05ca1b2426687130a021fa457f807505f1025e06888db11ba23540388ad1066e030c0be8b0706c613140508597012e0844564417d959e2b243a48071066e2b442e680c301a2088446a88cb11be2a0c14d89cd07de1b244b7825710ce246a068c29b018613d44e68ace80e301c4564407795a20d8c5a68af880e30a6c0618071159e18bc53f89cd1dae31b42f38eed15a20cdc6b780771d0e1d243ee8a3f0cd62fb44b785311c1e248c3648a1114a6095c46f88db0dae1fac319822f052a073406880c3159e273451f892305361d24508853111b61fac53f8295039a21bc5688633066e08843358a5317fe2fb439489b90e8e1eac37c816d0f2e1e943d381ab0f161bb44c086a5129e22f40f2824306d619240c8879481a3175c54e85710aba0d2c0688363095e101c433846f05a5034672483631cba37ec70789f319e617f453288cf10de19ac529874917fe07345908d43147e284436487290bce337c0688b630ffe195444e857d105a0aec73289db11ae05f400183eb10ce0fb424289a904ce1cac3ca836d035607ec194417d84821f640be86ae8483183c67989d30faa104c1b3868a835706ac12043678d120f2434242d395b2050c1bd8b2e845f08bc58a4211845e084214dcad101862b3c4e68337159228fc4918bf50a1e27e40b68a8312de095c29e836715b62d442a684d7177e12241c080c3066e2b243ee854d06c60f9c29e87290e92180411a8b110f0a24ac3e3849b076a0b4c3f588d10f55063e4cd818f03ee054c14d433781862b3c4e68ac90e9210440618acf139a2b2451f892312260cdc38f88ed10de186425386bb039a2684529838b07e510462f58bc88577397415d8e651546185a1dac80d0cb60ed21f9cac90e9228fc3948a35079b0ca431d43c996820efa150cad905372b443eb8af502c62ed2103c6c313ca214a0c5c08f13ed05ee300879b0182224a0b9c0510719053e5648cdf1879030e061814f02e61b340bd87351591053e0a78ac8830f0e0c61b414f80e2053c5298a0d01862b5460888810d9a2b4c56885cd0ebe21bc3bb87e51412249407f84c7137226cc58883630fd22ba45df83f1127205b4338833b0f762be424283e7168a0e2c17c8c2505d207fc01d89a90f8e22fa0a7c0c30d9a053c0b9817b0e6a2b220a7cac901861b34038875f15a61ddc3f28a09159e278438689f902da1d72099c909053504764e8837481870b940618ac9159e04cc3a48a3f0e52047460c8ad315a210442e68235095e053c45f88250d2600ec103806703ba05a413d414f95a62b44208814f008e010401d880d15a22b4c203807b06c62e240ee871309e607bc23b8695123a2b64432862b139e24d459a414f895e0234079413395a6030c11a811d095e13946b78e8700e2101c2e785b315a2306456785e708de2c0c588846918da17cc4f9884b112211e45328ac901a21b043f08e0f16d604cc08e8acf029e2b4c11a8a50826737ec3ff86550e66276c1e68f011e0614a442689530a1e1f1c0208133011a03f20a7c11d15a22b3c564872915a6101c5888c19046a173c2d9807b095e053c1e48c1313861e144b785af00760e0c12b88410ca60eea061cac901862b3c51f872913722a2c414822f12121a6c4f840c3823a2b3c568836315a6172c2038a3f0e521d240618a8b105208bc4048b15108a249423284350b5504e63e08742823b01c46b78139023a18546798ac919be183c2b1818a823b061c2f18e491ade337c10a813900e233cc564860f17d611e44b4889109ca158c6a188010bca1b042738e0f0a8623d42f38acf18ba2b4c56885cd1dda08d47438ed707e615f46fd87ff105a2c744a489db1e023c0c43488d712321c0415e826d04961ac43ea89d30d0e0efc1508c6d018a0c3c05084c5023a1122273c4e515921f84567442b8bc63924743854113a61a1c44483be87e724245458a3d134a19141f988cd0d3213444a6892f0e46) (q (ReplayFast.packedGroup 6 0x27a428881e302a603fc0fb8669078e0f3217dc63f0e42202407f407d86da129a018c0bd04520e7c5678a3f06da2b1c1d5835312fe024419e86b5122623e423585110a121c841c08ac705ca129c07f89a904de0bec1f688090166069c0d48001081a01f401881e287570db41a986d101fd0e7e1a9836d158e0b9411480bd083a107c44983ed01fd0d4e4dc89bd098e2b1c16fc3810906172c1b1854d007e0b9411484d7096a2f8c2c182df107d0a4e295805980b205342c180810b4d0166564814d04520b9405e813f05a206a41498205083e0b94114803f010222dc00a8313186216b402c82e91472116422a89f50e721ec2149c4d715a1053606780cb090e0ad409f80bd045205345258ad10a9a2efa0a6cac90e9210741c0836d0da20a4c0a68a0d14aa2b4450f87db06be03fc1cf8484829b0a4c5678a7d0a6e14fc20e8381019e032c243836d0da2244c56486b505ca0c4c05e822902722b442a687db067a0d7c4e089cd04ae0eac1d6839f07c223e43c683f9090a05343758b0d0b960f3c1a980f085270e0406780cb090e0ad405e882315a104fe1b68913057202f41148381158e00fc35a829306220c0c5678a7d139a2b444fc8bf509ae208c2a6836304d214fc29b83e718462eac09f84fb0c7d155616c82cf034e12222a7c8b10ac21c6a27bc6cd159a13dc11183a90da212a404b453b92ba14ea2a5c37915a514ae56682e516e113de27b898f0d8e1b2c3558ace89ef0db43668acc89cf048447440dd8d0e0372272c4c10d9a35ba260cac90c1e337c10a8c2d19e6158c3c044b595a22fd44fc84830b960d8c522434f8ff60d3a241c54d154911ee24180f288f3006400f802114d911a63a68c3488b70b944d843a594fa01541d243ef83ce0fba017c555005d10de77680d0886b16d42d8840c83631a74347819d0dea25f40d843fb939a3bb44a4412f958e2b44097805b18460bda092cadd12560fec0924423937a202407f429f95ba0a7c2af85c68837247c569441185ca13a418682fb1325103625a8c0c88130a2c42f43f3955a015452443ef8912102403e4205840a1d1416843ed8da21b3416843d387a61f84564433386662b421e9c3d3158e0b94114836d13b22a8416843e390f60c8a1e9c229034e06a417c8ac915a21f741e143cd86de1eec5098a0303590f261898881059d0f1e36886cd10bd0ed6172874f0f390b6e0d082db10a90e963f9880687331ab436287f103fa03ca1b6c6dd158d0d9e5e18ed70f520acc4ed8ad111ae189415e826d0496299c3588aa310d22d243ea435b8dba2b1a1a9cb0b09e629f432e434b8d461bc219bc31311020cc211fc51b047d0cd62e68ab8865312a417280f70c7227aa18fc14f169d05d61ff8d431a5a17cc06483a702e90bee36886cd05b10b9e009800f15a228042a68bbe85c32b4c3f980551226102a052c1a7001e004c3008ba680f3029403c82628483090456342b18b32192a14dc2e5056109e60b687ba80ab0a6c5c1805504f22b3a16fc08700ba0982169cdfb0bce0e2436b42bb841633cc307882085630bf41a98ac885372734567405d80ba2c5a112c0c90fa62a8c5f5417584161302068c2df0e020f1c068826c82e305d40b8407d844a01f2133c1f7025e1e8a0b3cad10a9e2b1c06580cf091228040b3424d84361e0a11fc2a707fd055e1cc8714816f34b42f980c913e61f4c6798ac919be183c5b1896a815f15943c888011a5a02bc2b1403186c6153401880430cc902be1208cf280ab015456440438086055a037c08f016d01565c18055113d017e56884cd177a137438985e880ab298456780af00aa2834335405580be166c574805514c22b3c51f82e9015e105c3a4806f09e902be5568ad106c6017c2cd8ac100aa165c56782e9070227e40b6841f083a224c2a68417158e0b9411480af155a2b441b1805f0b362b0402a8acf05d20e042a684170ea61f74242806f0d9a03fa057caff14960b3c3ee86d1047a0c4c24283f901fe1d2450f87b080db02ac057405f847e2a5c4fc8bf5014e01541748381017a2b1c1148aad15a2135c567816d0a9a1d24036805f05ca0d8c5318a95151e01bc3ee83a5183e19c4422899d0da2269c4d082d905aa0c4c1c587ba847f1d24563821105ca08a402a8ad106c629845318b83155a2b3c5e48a3f0d9208fc17485e90b0222dc04786bd104e282211fc8dd11b6235446f8acf15a22b1c3a4806d00be08a44ab806f0b26138426f8a4b005207740f48bf080df2b441b188df11b62b3c51f805514ba29845318b83155a190427b816d07a62824404869f0846095447d89330c6d01b63a98a6100da237c1c0833f159d01b65678ac704220b941148ad1152e0d8c5308a63155a01b451d859d02ca236c46e8a0d00de2984531805f00da2a545478b83098e21fc12686cd10c226645ff832280df116c5438af90146160445b808f185e189a036c05f00aa2b4454b836314c62a545478b83155a15344fc84d715d205b4174828b10fa01b4263824d0d9a0fe443087bb0f86161a036cad106c62b1c22d8a8706b6028c037897480bf1b7456340559592015456382fd05ca17ba02acac704222b4454b836317062ab41338ac704222ab4368805f083a167c02a85830b36259c206848900da2b3c3f487ed019e240202fc6d1158e08440438ad1152e0d8c52e8a631706) (ReplayFast.packedGroup 6 0x2b2c4308042808b002c5638221008a2b3c4e68a7d16962b44078830d04fe22545648a3f135a149c12b810f04421734186844f112a05ac13f8ac7019e032c389855905d204fc020843b15b2138a09fc3bb0a420eca087c85f065e1d242c981a30d92237c433878881e32b442e68d6f06da3a1c02c8221008a002c0858cf315462b3c4e68a7d1696392476b8ac71592337c51f89ad0e921f8427a82571dda1b2446f8867123631b462e80f0808b002c56789cd021629f40a6816711aa04fc6b78059021e08a45518b4b158e12a474384b10956392476b818318da2b2466f8a3f0e92149c3648eed15a2173462e819d01e233cc4b2816b0aee06841678339033601144dd41a195a217e42c98bab0b7503c62f38e0f1bf634b42f980c9074e29944678b5f07fe350c105879116021ffc416862113b6235c56382d3113a15f45b181990faa104c78380f10d1506762f38e0f1bf634b42f980c9074e29944678b5f07fe350c105879116021ffc416862113b6235c169889d0afa2a8c1868311060633cc4a98b63167e06662f38e0f1bf60ffc58087ff105a34b4123828d077e178c5aa4183821e002c563813f159e273453e814d02ce22643b2884f0b120c3c46a88df04522b2451f86c916a5059e02a8a1d052905364d48913158e12a4253413f958e12a44d48913094e1b345678a7d1226002c46e88db14e226a44e68ac7095226640e984c7074a0de452c88d511be016408782e5045212c425589b315a20d8c5888879168a2aec549814d0ebe2b44114844f060604fa0a6c14d07ca0fac50b858314d905363af83631332074c2638acf029a0d3412a81cd0ce228344328aed037e223a0a6c527155504fe4d48ac7095226644d984c715a20d8c588887917fe2d1449581ff15962b22087cac7095226a4489810f11c22652087c6cd1599042e563810b159201640058ac7011a16dc567820f0e4215fc5668a3b11ba236c44d88d306f2154a085c4af00162b3c564810f00162b3c53e8ac9135a2b1c4e68b4b04ae016404685b705ca135408588df10ce2c92087cacd11c228ea085cacf0e9214c2032c8b700c904260058acf159228ec46e88db06f205944e68ac705620a6c48587a50e6d02f651f89cd0a621b2441e406b8032007426e404383b22dfa005c00b15a100c61748956805b032c247400b80622b3436684d7008600c46b68ac919be2b34145874500b2244c56385e70702317405e8d4300d631b44a3834f17ee1ff42128dfb0cfa383c10a8c2d19e6158c0168d2d0c1e091c2b583bf11de002c2a6836312261ff433e88d915d223aa078c8690475002e3078cf300b20ffc1108d2d1d0e1f644e28289106e09c45ae820f13a62b3c76b8e49147e08ec42b868d1dda1a2c5578e5d001501ae0188043159a2b243a280bd0b9a08841c0806b012a0a24256831311c60bf4431864d02d22ac42c187fd0ff62a6c085810f160e094c5f2406b808608840188acd15921d1405e833512262b1c1c0854d00d603fc0b780f10c3a192c18988d505d20e042a68bdb156e2dcc5ef835f021206aa078c7fd0ff623944f18bda817b2b343f9887d0c3901ae2638381044215342e684d7066a0ba45b989b511fa23fc583836301420ff422e827d00a2012c035850305f101661088ac68087088425d841707262b1c05e80f113722b241b68acd0ea60a2c2548b6d128e13dc09f888100862b3c2e6836317a61d540ce846713f22fd40b6805900d60f34043885a81e32b1c1c980bd09522db402184d70b9a2f4425d8059103d010e564836d159a2b1c4898acf147e0e4c3a984f70a9a220433a813f069e251c3fe814d008212a40018a9110ce095c0c1889701e2124c1b18042829b0d8c25d8bd3090626f4373405995920db4566828b07261d4c2a6816d02c6016441f413f94d2172203eca73157a078202cc031159a19bc42c88810d9a199c5b7894514d21db41e64031959201f4563803100b2131446a82de812306644c0819c80b3059c1b185cb159e153401888df0452244c50f8059027e0e944408ba3089e0ba44fc83f908e901660188a1f159e27340b38ac705ca02f451f8a7d0452016456789cd02ce2b1c17280bd14fa08a4368814d0aaa14f412b88f90122068202cc33105a201640d381a90582095c5bd88f90d8e02440d0c031144a287c1b688d502ce01f45638acf0a9a237c26b891313f22fd457482df02da27fc50284c7071e10842c381ad111a302a0b3cac705ca0d8c2e5854d0062237c11484d7017a068437d828b0a7214dc46a82d705aa0f9c14f82eb083a059a03ec0bd09ae2b3c51f854d006208a403e8ac705ca0b6c1728a7d045202f450f8a0916f607bc176825707aa14f40bd84890526155203ec36309fe02f426b8acf147e29f42a6803111be08a44e688d5143e289403e83e716220bec0f48229122602f456389610d421a3c17286c70cf624f416d87fd04ae2f5429e82050a550bee17d841d06aa14f412b878d11f202440f2800314661494189813885f705e40f4817706c6153444988230a7214dc55d870b13722b1c40486a907921bac3388695071a0772102c14d0aa902465038bf480fb28744864031959215342e584d709a62f8c5fa816d017a08a45678a3f07020db456383ab066e0d4c4bf809105ca244c0188257115a22a403e89a910ce0bec5678ac7040a))) (q (ReplayFast.packedGroup 6 0x14d40be820f0a6e126c19484b3026a04bc41f40d985ca18140b9866301b1002656783e3006a2b240e580dd037e02f420d862900120bec3d78acb149e0a3206ec1a31bf60f8c7078cdf042a2b2412f8d2d01921d4c0ea83a71ada299446785e707fe350c3078bbb0f222c043ff86551dae2b3c51f80bd03960b4c72480c3051627b409e889d105a33cc04e80e30c42158c2078a350566091c52983bf0d0e03740eb86291882073c72e8e73058a06ea0dfcad10a9a0e4c56384bb06c6100c0df85d515f1075e56582c915be187a0eac2e1159d072e56781d903ae07540ed80c3027a0c8c04e80e313662e820d1c03515922b1c4658acf017a030c0d1829f04e227b4254899f039a02f456487530be2294c4658a37158e0b5401a8acb0eea0e2c0e588770cb2198417289f68397034c3d741bf979a14b4405403598ba0fdc04e80e3006a282416b40359cba0fdc04e80e31412088c1a48d43158e0f8c70783f31592097c1f6860f19be08546168d2d01921f4c6798563047e2dac15582b7186600d43a98e8715a23bb42a683630baa2b3c76b80bd147e1aec51a8a53037e37ec2f3838103961ffc32a822d038a15f44ed88d70c4a0c3c1c08acf15a215340468947018621144ca8bbd090629ec49b430f9c92030c422882d132a2ef42418e65134e14942e88685077e091c6b6842905ca0c3c5e38c6d109a0d840dd87050a290fde09e8ace86930d2409e8ace87e72b241f6825f1a5a2b3c17083279592337c10a8c2d0c1e33cc2b1851b141500d6564875301862b3c05e832713f600d21f6c3ed15921d4c5678327027a237446d854a87db0a2c5644031870200c21f1cacf05da2b221ecc6cd0c3d0f5e4d484a902650f564e3889e84e729041398ed70d1615b2003c285000d0cf6567833d158d04be033812e879f008c5ec42c3819600546184045808a2b1a148c2e5007e2fba139c27305220b0a1e6c2fd0c9d0f2e53e8ad3045213cc5c48ac7019619da0ccc21103310f2656385e909fa15ec0364399921e0e62137c26f158d0f0e2b98b22830f061c56843b58e8a189a1d9c555159905ee0bd8acc8763242c45243ad924e2b1a035c01b00d509361268acc8757139c56343a584360ed21d1c7ed15a505f610d817c84eb034c13a439f91422b4a1cdc5b709922b4a0d5c22903550e3e39f80bc83230b940c84157882a055a068c0d1001624a2113c2270dc90de6203800b0ecd0dde4348ac684bf00fc12f8ad286d700fc5c243678efa2b1a1adcacd07a504160828c6c857b2b3401f8d2d0d72032211fcd2d047d0aee2c68c3284db337c15d424b8dee2d7c15e87a904da276c58d824a86ab33cc041867e86a71bdc15e8a6704e7092c136403f807e2b1a108c211158d092e139800b04950d3e1f98ad28393002c0e4433d80160d9a199c00b0665015602a8ad283f7002c0fd43398016252219bc00b163d05560058154865f002c1ec43278a622b4a091c00b02450c9600585408523002c14842bd80160af2189c00b07450c06005894a85ff002c35b42fb91c22b4a176c7dd15a500260048ad285d728ec56942df8016101216dc00b07ed0b5e6158ad285ab11fc56942c180160c0200bc00b002d0ac60058c18853f145c569429b80162f2a14ac00b0b450a4e00583c2851b1c94569427f80162e0213ec00b171109c631a8ad284a7002c53a424180162932117c00b0c8d081600585a080e7002c03941938016064a0ffc00b0795074e5018ad283972b5c56941bf90722b4a0d7ca2115a506ae0058a0e8347285456941a1801625da0cec00b1241066e42b8ad28307002c1cd416f80161daa0b3c00b0649059600583b0829b002c2d2413f801613c2094c37715a5043e1b58ad28217002c17f410980161972078c9d515a5038e3fe8ad28187244c56940bd939a2b4a04ec7fb15a5024e005832681231ae456283a70c2a03241208d2c80872ae4050806b14d62d1421d844917c2021c094822e806b237446d830880172b1c00582e502122b32005cacf00862b2439080c31412002c56687fd1851002e0058ac700b2010c10780c311aa088456789cd021629f441b89131592237c56885cd0fda28345298a4f006a107426f835f012617a4320825705d223e41ee8485156e23ec5028671035e0f8c048403581e2002c5678ac9158e010c10780c311aa1c8450481e90fda28345688059044220dc46f81dd091202f401b8035098e2ef441f843b15d2160427d40358016030c5688acf139a29f456480430e421c9c563820f02ce28240f480f10912077401d80bd006a0d8c46d880911be190c33880370fda28342e68059044220dc04e816f027603d417481e30776001407780e3153e19cc1d7859b0e3102f60058acf01862b243f68a0d0e922b44014800b11aa088456789cd14fa059c56480bd021e0fac1f283030a49043e00588d504422b3c46f8ac90086083c02c8ac706c602f41eb83eb07d20f9421a8bb281e3002c5678ac90fda283456884e1177d030e0058acf139a2b2451f84f4813b002c56789cd1592232c3e68acd06b6228202fcad106c6131404e805e808b0b9404080cb01e5010e0058acf0086273453e816709ea2aaa021c00b159e010c5668ac911c228ea021cac9008a0db40058acf139a29f44898a3f14760594061852711ba072c1bc8a71039a074436688790d9a) (q (ReplayFast.packedGroup 6 0x48614788f4821f195444e41078ffe20b42a181fa820333cc4f985fd0e0e0ffc6a18d2d0f220a9c15b8b6300461b04707854316d637ec3ff889d105a18841598e870202276c17f41019d0e383c1ff89f31a8634b43c88cf316c6008c6fd87ff105a296c1df8b2d12a103f60f1820305c61b7c32a805281df08842e78a4881d3088c1148c2881c70db44fe8acd0ebe278206fc38515c223d206ec121026e1942063c381018e131c4da80dc818f048402080df070224241f58683076e146406389e281bf1b4433240dd803a006c00c84dd15a1031e46a89b51212031c1d540d9811a12bc07e40d795621d044ee4057934a232c02b40a19a860692029c57d00a5027651f86d50da6165446d83c280ff1d4c2e289b9062e1fbc60240518e9a014202bc4c70d9a265a029c3d106a5014613f8ad0809f013c3a6800104422b5456782c10e2d013e46a8a55159e1aec5644007800e000402788d515a20a6c4de80fe809f001c38b8ace805713cc5bd4007800e2b22011cb4f15462172003c357012601fc46583e511b6237401580dd00421d4c06b8acf1dae213451f80070ea60d5c00085cf07ca08843a68a1b15a2184c01185b10b6a013c2628ab701420f7c5a2855716b6037c56e8abb061621c402b8282809f01646968cf3120a183c56888dd09a2286c1ab88cb07ca383c1698dfb05c639243fb800518da03644f9867107f21f4c1a685570a9212ec5ac8c5d010608fc4678b5f07f620b43ff810d19bd008e00080590e9a184c7768ad111ba13440f489d11436173c46583e51c1e0b4c46d82e31c921fdc002822104a6053474380230e9a094c20e822103421d4c1ab85cf07ca00142628ab707be2d140a4867100a2077404e816901d2041c077850b0f6a16e40d6814507620564092402398da0364338834d12f62f0c2be835311ae276c3d48b5f0ef202da003c6c91676095424289570ce22f04000835707ca2b3c51f87530d92255c4d483e7009e0d5c1f28acf147e1d4c3648ab712ae19c424280010b9e0014011800700a600043a980070b9e043a029c88115a2302c28281ad025d013e07180530b9e0f941108ad1047a1f8c087816b05f2020401685a715322ea414a8b9f009e142c2dc81450e39038e1ab83e50ea61b2455b89570ce22c3c1f38485145e00042e7800500460884071810111020a145688c0b09c206b43dd816d175213e42dc83bb052e00ec0a282f9030504be13c84f8821f2b440b585051531001e2da85b107ca255c3388b0f06ae0f9c5de84850b9e088421a8abb05e604043bf86f30e3a001c0ef828282030d5c1f28ab712ae19c42428005004613bc4408c0b035a1eec0b6881b04f5038e1ab83e5156e255c33884850ea6001401187e9110205b460581ad10b1037e255847281b322040d881ad15d9035e1ab80010b9e024c03f88dd0056245448b8909130a083445c875306ae00042e783e5000a00840118acf147e04742688721141a149c4ab8ad90ce22b4427c816d02d621643cc80d681272b240158093177a00ac03f80930516287c00280210046131c01884c50ce22bb444080d7981606b2049c54d15a101fe0158001044201fc1f280d70bfe2b441ac854d0126122c1f040d78042008c07f84c715a2153441f407f80fe28343af80d880ff00ac03f80d681b3278456740d78ebe0004110835701b2035c26388a303d21a0c07f848b09220f9406f85b90bc20d04077803b14de077206bc22101b2131c451868301fe122c24883e507ba19c406f83bd01de035c2f08acf008e22bc60e8ac881bf02d40b38ad081b30f941f0407f8046000448a8917122224241a185cf06ae2114230807f02023002015c8df070200ac01aca0d0ebe2784567402b8002237c568835901b22b441ac85cd11be008c48b8909108a2c143e78939006a00ac21340d9891a03641bf80ff137224e206cc38315a21c4c06c833a81bb0004257808d0b6e0f3a06ccad10b9a05a406f40d7816a2b441ac866c813b1d3423b407f93c22b3a01ac10101ad004640e85e9141a2782000cacf000200d405e8ac90ea60bac51f8a1111b626344fd83088013084404688671556095c21c825c800300d41f18ad10a9a03545688ac7006a0e4c564825f0ea62b3c00484e900fe004409e88470592038c05e809d146a282406189ed05ce28fc0e5867101b2011c267877b0f7e0004087824881b30024567813d108e030c4f68aad13f600d45688ac715921d4c0d181d504360b9451f80bd0952097c06c852f0572148c0c7844f041e20dc23640d98ce22b44563803507262b2412f81a30ea62b3c00484e900fe004409e80e3013a282442380c313da2ab44fd82e70c0a28fc05e84a90e5e036400084d9043e1dec0c7816d0ede24ea06cc04503b9004651f80bd027a038c3a9809d081e294c42382c9141221244fd80c313da086c1728c110a9a079c008803700760e342a5819b0ce21f7c454820f06ca18dc4a188370386050c306827880ff2b1c00482e5006a3044254808d00fe00ec079407f87c600d4564825f0ea62b4456381d5159e28fc00480dd037e03644dc841b0722023410d82e50c0a30442a6839305ea127c0ee807f044e11ec051804109de19c45148287116e216c1cd88470c71037656382e50436125c1008ad10722023425f8605182215341c98013001e136c10e81a70462) (ReplayFast.packedGroup 6 0xfac0208003000e3a1c1dd825700d600542798b7b0f1a18dc48a81b106d2065a03ec0ff062a131c038c363007101b6584890680d7093c332405380660124563804115a21d7c0038e87009e12bc2db808d0626036400a886b0dd101461f58ad1159228fc4328956809b1b34568800b00a20ba40038063009a15641b18ad50d662c4c4ab4051800e013c02c8221158e0a1c0af8ad10b9a156444a827b15aa08f454c8363013e0cec03685070a1a0f9c57b40378afa092a003c717000d00d62b18cde800f001c568858b0d9a0fac00d837f009e0db40058363082e12ec0db8039069a30a450686710ebe22044f087b111b623744c481b500fa1b9a003c04f15a217341bf8ac709520db402c822100160d8c20b84bb0e2e1b340038063087629ac440816304f6028c01a8ad11062132c1ca40358ebe30a44a38b5d006a2b1c027805904421d7c4a38b5d06da30a42e6816304f6028c0fc8909137204ec2a784ed0ce21b3c19089e111b6260c01b40358fa20144338813b1312004401a836707922da2028c0d5141a278459488db11ba260c4c68481006f11c40ca8aab0ee10056366804f002a232c51e8ad108d206744bc8a80802b1c5c6fd838900363b5c3668223009e002c7078bfd00e2005446f8c0901fe283404e8e49006e107c0c340379812283446f85e7009e014419f8ce10172061a00ac04f044601c42e783eb158e01043668053098e130c4228b3711ba00dc5558ad1002a12bc52b8407077601ac21981e9013e117c50481b317250056027822300e2014c26384c30d9a211446e80371dda2b4402c8d2d098a31b42f980c9074e002c5638dfb0712006c5fe8e0f003a0fac02083ff1a863b5c2f38e49002a3bb4568804f00b234b463685f301920e9c0058ac70712006c5fe8e0f07d6000c1ff8d431dae1b3411189a907ae266448b897900a21a5c4ab8b7d009227cc38988810f2200b460582a71ada2b94050832e802b0eec06b85cf158e0054016841f04b204fc13581450c12181a06bc06b12f6112c21f8e710dc61e4404a8bc3054e35b42be88cf12ca2d7c5cb88c5060102e602c8d2d042a03241d385cf158e00b4060809f1ada31b444589b904163bac72e8094813b237c52b833f1591025653288cf16be016c2be814280d7094c02887130d2e2c9a01bc04f0b9e0fac5638041003a1b34111894107720edc4d484b11332245c1068979027e07bc05c825904d6182427586070932304401682cb006e09f2029c04f044601c40058dfb0712006c5fe83eb0036013c02c83ff1a863b5c2f386cd044634b40058aab15a23bb41b1806b069a0f6c01c8c6d0ce233cc4f98a0d0d9217cc44082250f2227843a689d114ae06e415389791412392416387790fce06c45af86e11cba2b94029407187d62b1c02084a906fe105c25d83b700a21a5c1f0836315a101a64dc80fe80c7002c563800703c5016e47a8ae10ad1002e005804f8d9a0002005cad1054a2b2466f82150ea627143ec8ac700c603dc1088d2d0192151404e8d43074e173411082890d9a0ab40278e0f1102179c04a8c6d041605d415b8c3300b63044214861f01420bf44318c5d16d62d7427985dd1c922cb42a180710dc218840348acf1dda002c21540699cba03bc0ac405b813a018c02d82bf1745016e03180f7013a1734564821104421b34156809518da2b1c02785e70512220476b8acf0ea6337c6b6861f05fa218c5ae89dd0b6a392402d80690b7e0bdc481814b0546099c0804095958e1b3456480870ea6047c1408095160e12b408883d7079902765648acf013a2b24108875300c62b1c22d82ad010e05244d4812504520b345f4806101ae209403485751205049656480f702922e4403f8124829303dc0a480f7029a131c5678ac901fe266446d88dd122a0f0a0a6c063059a2b241088753158e116c15680d7179d0526092835117290496564821100c60ab45e7884511b623741ea40f795922b1c0438063093a12a41b6875311020f6409280f680c72b243a98ac700c60db425480870326106444083670e2600ec0b34063829a179c3668c6d15920de4724828904422b3c51f875302d23bb4564860f029a2b542f38e0f18da08441bc8e490512088474380990b963b5c567875319be27143ec801900c62afc0a4877f04f631746fd82d319e605b4086810704a21cc20b4ce5d02b203bc498816b06a2309a0b3cb8d07b105665648acf158e084404387531dda183c66f82151a5a032410587d315aa383c2a28e871dae27143ec81f7003233cc05b82b718662f0c2be802518ba04320a6cac9159e28fc3a98ac701821f2438b8363029a11140b7838f09c21c4c364833b099905365678ac904420a242e5809906361c5c2f38cdf042a30b477683791c922b1c0438ed70ea61f640fb80191cba0564564821104420a242e580990636183c66f8215185a33cc696814d0ac61e020acc14d1c1e337c10a82111a5a03243e98e8714ca0aec2c68bc30afa00920a6cd6d08522aca012ce87159228fc5b581c102aa0c04398882d004a12da031cac7010e2b243a98021003e2424366865108b601fc3d980630af1052666f82150416257c15289c51a5a1f4c1538c5d080100960c08ac90cbe009417e885a824b016c034812482870c04050882a826b096c5958264825f13145e74125882e172c1b184bb08cd)))) (q (q (ReplayFast.packedGroup 6 0x2b4402c828b00862b1c22d8bb1070215341b185cb09ae2b3c2a887c10f7a2fd425a8051055a07dc043805d147e2d9c0f2885b0acd018e3b687730a4d010e034806b0f6100be17c81aa804f1b34001802705162b22013c02700062b1c02c8d2d005e03041ae861b1ada1854050402f80b234b4013800307fe350c636805b0f222d3c0a740278ebe01c42e78221005e009c0218ad107d62204001838106c6153401a83f917820392021c00300e20fd4013800d00b2220472e80630bce000c16f8e491bf601c470787ff105a399416983ff1a863b5c6968e8718da17cc02d8ac50f220a9c231828f021e07142be89db159e00347438eed15122fd44fc88d7014e05b431284410f62274c33487310391009e00680590b9e397403185e700060b7c7248dfb00e2383c3ff882d1cca2b1c169838107fe350c76b8d2d1d0e28345688eed17ea27e41fa84d706c6029c636890500b60e9c3c882a708c60a3c08781c50afa276c46b8625004e2834001838107d6287c02140278882274c0e48a1f109a03fc4228043010e02645e7814700ee30940a0802701f100be0018071050e0a240178a0d05d20e045688a1f008500be143828900e2000c017867100621534568402f80e2000c563807d005e22043d8816d13f101f60018093087501c60068ad480d723c447e80fe80d323cc47f80fe80c7018c568800d0006088437e8a8080c7003400188cb150214cc07f8917098e2b5425a405b93e625b4105405795a2172c5f140538d9a01fa028c6410bd2012a027cad10ab2172c1b18ae902c216441e4404b82060f82006c36d159a003400140238e0209ca006c29b15a1002e1368ac8800b0884564828b15cd000e56786cd009e000c3af8005001a2b1c22d804b11b623741a88c1100a2002c1eb802315a22b1c01d871315d1008e1cc83c31591002e563804f00b21d7c001845b00960d441148051006e07e460888db11ba156c4e3802315a221f4002800d0e2e002c1b185cb15d2017c3a6871317fe00ec029817707862b22029ca09041a1a9c0fe88b700a615e427989bf12fa0fc44d9867110262b2454f87030ea22b2a029c01301e50146001804b11b6237438b802315a2001400582e906c6255c55b84850ce220ec0bb83c315910136174856f0ce20fe4514835901ba09ba025c02315a2001438b800b00962b24027800514622ba2025c2e900870d8c42283e0806f16dc61c4035898e01c2011c04f000a00340c3400795a21c4c11e8b7d05f22ba400381e2803b0d0418e80e080272b1c25489a9133100160098a0d0e2e179c7078003009e01640058ac7003a2b2466f8753147e0dd408e821513c22ddc3a6889b141237ec1698ad11dda116c48a87f10d3e156459c8ae515463b5c6798c2d10fa049c4aa824f0ac608fc46780050ea63a1c56389a9095e39245af805b0afa0d4c46b89db027204cc2188a46800b00f402c895515a22b1c22d81390b96079400281e30876239c09a401d811e28340018ac90ea604744f08a09122a0862009ca0d0006038c027400d95922b1c00680cd06fe12a4027836d010207a400187530d9a26c456889f700260034001804f06da27f2009cc1d13c21b3c11b400d80062b245688753009e2b1c0408013001a002c366845b003a2b2400181e911b6237426883b4803b03fc49289e1098e26e450682f90b960d8c5718aeb07e200cc2bc401595a2172c5be8ad9153100460f984fc800f1c4c25140038016000c4268007009e013438b80110d9a01646968905074e0ffc6a1829d0c2a1e4415382b7186624242f18ed71c1e3bb43af8e870bce0884563806315020a1c4a38dfb16ba392408383268023013456883630016000c4268007009e3b5c2e687170ebe3a1c02c82211a5a2b1c72e86cd00c60a1c0b1894716ba00546fd88cb0412004200ac905074e0ffc6a1829d04422b442e68ab918da2e2c3c882a7056e30cc7078eed066e2d3c0a7400395a21d7c003804f0006237c6048a0d002a1b34021401586c6012a001c015139e2744485874d07d62b1c0208003000e013c0268ad11dae173402c8d2d19e624141d387171c1e3bb474385e707fe08846a1800b03fe392400e85e3121218544dc8a8113321e4407f8dfb05a626a41538a090776095c01a8023020e3c0c3fa8ae513be0c8435081970cf5007602780590442013456885cd002a1d340ff8e49158e006c00e87b7000e3b5c6968cf3120a0e9c38b8e0f1dda3a1c2f383ff1a86397401b8057098a37ec1698c6d18ba1fe404182a70046233c3ff828f038a227441682b3060100de02780590442013456885cd002a1d340ff8e4906c6273c4e8890b17320fac00e8003000e3b5c6968905074e1c5c7078eed0ebe3a1c2f383ff1a86002c60b8a6b07c219c46368a0d11022e2c4f081b916ee1e4446e8a09086237ec16982a7041a06c45e188cf15ca00da025c18712721b34422404391be01a200acad10e2e001c366807d003a013c56885cd00b2088400a8c6d158e13141b1875f128e1cf402140159592013c003875f0e2e1d5c3668051009219c45c58059158e251c44088dd1c1e0b4c6fd83eb15a23b5c6968905074e3bb474385e7147e21940298e49002a26a41eb8e5d06c6025424282551ada1d5448b8915041a00b41e581ef00d900563af8ac7128e014c51f8033009619c444086cd0eae) (q (ReplayFast.packedGroup 6 0x340018d6f00b234b45668229057a009442f86150fa629941e282e50c4639243a48ad11dae3bb42f18e87008626a445f80f5020a02cc2f383110b9a01240018acd159e0f4a024ce0f009226a40018acd04522b4456383ad0b6a0bbc05a81088093041c0054043801a009448484a68083003448489b91332016469684e480733c0478185290a1e24ac45f818b060a2b9201bc5cb00e601d43f44033804a26e4006802512122e92017c56512da1852013c5cf159a009c167402b9bf612f2013c02d034e06a40174025958e009c56682e5045200943008ad109ae0a4c00b822f0342245c20f83b3112616d416883630a9a0e0429a860b07ce14dc61140258066003401589151502009c01b8e0f05a600942038e4900b234b401c8cf3120a179c6fd8ed71dda2a8c6b78e5d159e3a1c5648cdf042a30b43e98a65119e2d7c06f857d060220b43ff85630f0100de006802b02f205dc46a8422804b0034015817902ee009446a8422804b00cc006802b122a2a040f48ad1004e0d8c2e58acd04522b1c1728acf00b200943a684e10e260cec01d8041179e119401b8ad106c613344b9403798da010c7248037095e10cc5994043804e00cc006802b122a2a0470782d300b234b401c89050bce37ec76b8eed1ade39745678e8713e61f4c53288cf16be037c2be8301105a1ffc0054041958e00cc006802b122a2a040f48ad1004a1c4c01d84e1004e2b3426f84891c1e0b4c02c8d2d007224146fd83890bce0d8c76b85cb1dda0b946b78e5d159e3a1c26384c5002631b4439806901ea27cc72487d314ca0254353888706960ebc38d8ae5026e1abc0058154804b2b1c0138e0f15a2172c566822905b6059412085f90bda00942a48b59008613140204043804e2b34114824115a2172c0b285f90bda2b1c012854916b20b6c707836305ca2b3c24a8041018a045408b832d0eca305c3a582991082064404d80ad0fad01067248033001a00ac48a8a81004e0b4c02c8d2d007224142f38dfb1dae3bb46b78e5d159e3a1c63689f30fa629944678b5f01be15f4180882d0ffe31741aa4025804e2b3456885cb02ca17b42fc822905b63924120802b158e383c0f4836315d219cc45d804100660034015891515022b1c01382d3007237ec1c485e715a23b5c2e58eed159a08a46b78e5d159e0164743801903ee1f64043812f114e2f0c636857d18ba0d5456480b70e920092020c2e9008200cc006802b122a2a0401382d300b234b401c89050bce37ec56883631dae3bb46b78e5d159e3a1c26384c5091a31b41fc89f30fa6025435388870dd501061f08186807300ac0f48ad1004e0d8c2e58ac7159a0b9411e855902b6308417c833b120e1c4c3e581eb03e607c41968275000e0f7404385a9073a0e84316402b95a2009c1b185cb00662b1c56682e5159e003401581e70ec6237457989e101fe21145068039179e01041f886b303ea07b457580bb065901060158acf0ec62bcc707804115a2172c019802711ba21141b181e7159e1d8c4f08a0d007211945668229158e0b9402c85b7011a0b6c25783cf0866019410480b50e11010672480410cb62b22020cdfb05a62b4446e8763008224945644041804e179c00680591a5a2414568803311ba21146b781e7159e1d8c5798e0f13c2283401c85cb1dae3bb472e8e870a0231b44f987d3012a067a01ccad106c6107c17c87130d2900ae568802706c6003476b8eed00662b346b78ac71cba2b3c02c8d2d1d0e13443ab8dfb0bce010470782d30086237c50481ef0eb62b2451f88650056101c20f841d05f2392461084cd057a31b45c587d314ca233c5af80df0afa0c0441687ff001500ae5688acf09a200cc01380410086237c5048ac9147e1c84293875b10ca1d5c70782d31bf60d8c2e580390092009c2628ad1159e134401980410086237c5048ac9147e1d6c4328757158e383c1698dfb159a00ac067804f158e009c56883630b962b341728068809f018c1f58b268057009c568804315922b1c566802d159e28fc50481ef11be241c13e8257005500e601c8bcf150e2b6402f84f902c2018a024c027098a131c56784d10066010c46f8a09159219ac51f81ef15a22b34563815b0f5a0f0437580a305860f2c0364043959e134427a8aaa80832b3c00688d512e203fc48888f70fbd00ce564800d00862b4476b8eed004e2b3411486d1057a2b1c1728d6f1cba2b3c02c8d2d1d0e1f843a48a3f1c1e017463686cb0d8e317426885950bbe1b2446f8981131628246fd82d303de1c842f383890a4e00cc56883630b962b341148ac705ca01640ad8b7d10be0be40278069002a07cc514403393e61f4c53288cf00ce0d8c56382e500820fac1ee804900660bc407d806f0af1019e03181f70fb2271404389dd00c21b7c1aa80670b6e15f4724802480c735bc02c8d2d159a0af463689f30fa6299476b8eed001621344678ac71cba0034743806280d316a44ee40638ffe03f4148833680bb010c5678a3f0e921f8456885cb0da2009c56686cb0d8e13442ca86c911be2acc02f4043804e2b3411486d1158e0b9430082d1034e06a417c829315a1009e5648027001a000c51c874515a21b34145805d098a094442284c710fa010c1c0854d09ae2b3c5fa80571816206446d8a1f02e2288c3dc80630ab50176006802710fa000c51c87450d9a) (ReplayFast.packedGroup 6 0xfac0c48253089209ec21a81630166184200bcac700062b3430082290702009456786b5004e0c0c1888ad109ae15341b18123045e113442083e111aa0d6a002cac70006001200ac059016d004e56380030d6a004c56682290c02031419883070632046c08c801515a2000c1c3854d045e0d7c2fb4015802605ec001401395a2004c0628014802700343668025121226e44cc8ad1159200344d48745004a2424440800301d22b541ec8053018e2fcc17e83350b9a08d40f140118c42276a003c003000e016469686cd159a35bc56382290c020f1c2604007800601640038ac700222a8c114860105ca004c0038ac7002e0042009cc6d0026000c564840915a200943c780030a9a135c0068909137226644d48c5d15922b3c51f83810d5a0ebc02c8cdf18da34b4679800b021a35bc64089c5026e013407f81f91446172c5b2810911560a84516401795a2005611480030c0205cc0608487034216c41c080250526005c0a8854d0216111444980a505ba12e2009ccdf041634b46a183ff074a1e4418f4011959a35b4012800d1372000c02c8d2d121200bc00880a0800f001c4848024800f10a4012800d1372000c0038ac7018a2b3400880591a5a00bc0504007958e31b42148003004a00344dc80591a5a001c566805b014200461a88992800f31b4001860105ca301c21480591a5a002c22140039592000c5668229000e0ac456384af0522016404685b705ca018401e83cf03c5001e00880071c9200a456787e1005a1d247808ad11e06144c0018acd159e13141b18ab3109a0ba457e4011800e000c5668e4900522b3c3f08ad1004a26e400880331bf600942f18eed001a3b5c72480030bce2b3c3f08e0f05a60af400380591372242434d87491ade34b474386c7183a237c0098ab515a1004e30a87d314ca041c272401194f2237c55a8025001a00cc6fd85e31dda3b5c00185e71c1e0b4c15e8aa31ade01646968e8719e618543e98a65020e1e042b18cde800f00340018acd1c9200a456787e1005a0af40198ac71c1e0b4c2f385ed0bf22b4476b82e51dda35bc01289090bc637ec02c8d2d1d0e31b44dc8c5d000e1b8c3e98a65002200cc0068003159e1f8470782d31c9235bc02c8d2d057a31b462e80070dc61f4c532802b01be179c5518eed1bf63a1c0098acf001a00a401289b912121a6c36384d115a228fc3a48c1d14121c8429386c9145e260446f8033158e000c3f08e0f05a639246b780591a5a2b3401682bd18da317400386e30fa629942f385f91dae0b9477685e31bf63a1c3d0863d144e011c0838f01007220cc48c87870e2207ac4ee8014802733cc1aa87ff105a18841928a5b077e08cc66f4011802600440838a2680232b3c7808f031066246413782670e220eb2003c00d004a26e4484869b159e1f843a48a3f15a22b1c6418c81138a061415487050e0604dc00386c70db61b6460e84d11412237c4c08bff145e1b243908a530a4e2a140a9853b16ca230c0d681f90e5a0d6451480110f75001e5678ad106ee009400689b918da000c5668e4900521f8415e8033158e383c16985e71dae3bb46b785e31bf601646968e8714f2237c003800d00062b340148025137229e446d890900261c14154869b1c922b3c3f0802d0e9228fc56382e503d2020426881e1045627dc5ff872114a61cac54281c716c9001e003815b0c2a1f4c5328107001500b60018acd158e009436880c5019e032c4dc8a7911be001e0068025121226e44cc89a1134e01646968c6d0be6032462e80330006383c16985e715463bb45688d6f0bc637ec5678e8719be26dc3e98a650056037c0038c4113960ddc60d8a27042610043ff882d0c420c940cc863102fe081a003ce0f05a6179c0068ad11dae3bb40018d6f1bf601646968e87020e002c5138559138a001a014ce49001a2b4476b8003159a08a47768d6f004a24242f180331bf62b1c1c48acf00b234b474380290da2031406780cb18da179c38989b90be6266406489a7136e1f4c53283c5005a2dd431886ad1c1e0ebc36181070666002a016c0331bf62b1c1c4800d000635bc02c8d2d159a031463685f30192009462e89b70fa629941e28cdf12121b444dc8999135208a456880cf01961c4c1028ed71dda178c7438d430c2602842e68123029e33cc147833d02121a04229897b0b6a0abc588836302162d342228277067229bc2a482b506063c0c4a9815d110624645d64029806637ec5638389001a000c6b780591a5a2b3411482bd004a217c30a87d314ca0f1467982e505a2188c7248ad115463bb42f18acf1d0e3174014804700762bc466f85630f020a3c42787850622173463689b9101a0cf400b802d0e2607741028123006e04240f78477177e25ec22280a90b6a044c44189cf09a21da44048ac2805300cc006804311aa179c70788df1bf62b1c1c480031ade01646968acd04520af4012885f0c2a1f4c53283c505ca188c724874915a23b5c77685e31d0e1e141888029135212ac2588953020e0102014c00d00b22b1c001884f18da1734566822905ca188c18887851c1e179c6fd8389078a217c1688acf147e3b5c6b78d2d1d0e011445f80f500921d3438986c90052002c0838b79109901262f38dfb07120f140068ed700062b341148d6f00b234b474381090b6a0eb4083800a808700cc6fd8ac70712))) (q (ReplayFast.packedGroup 6 0x83c279800500922b22002caef0c7e07342a68005094e0d8c121849705b20c0c56486bb03a200545544009958e2b440008acd00f61b440678a01001100565638ac900022b341728803134626ac1c58216802713d45554011958e2b3410d83a9010a0d140ab4009958e2b440008acd00f6000c3ac83970a9a0d8c5f185c30046264c26389bd15f602640254003801a00240018acf141a010c564400980061534568400391aa000c56740058bf60c442e94003958e0004566803f04360b94001808d000a0a1c03c8265015601143c98ad0800b000c46588df00222b1c1748001159a12bc10d82e5000e2aac002801300a2002456382e9095e00fc046821b05ca0cac0f18357161e0d1c1bd83e702562b6455d842f0b7a10f2009cac704360b94257803f011a2aac003826104ca10e410788670a4e210c0f14011958e000456682e5007e086c24b801900420a2402384790116090c096813100222b1c01f821b05ca11e4279803d002e00dc3a68013177e00541be83ee802300b40138045085a205428e846f062226e44ac8841173a1bb2001cac71196237c0008acd043639240228005000e00940138003144a287c005801107d60f941748815087601540fb836b0e760264107816d01ca10840c6804c80232b1c0008acd05ce00940228e4905ca00445be824d08860154065851f003a16e2008cac719be383c1698d6f159a00fc6968bd518da17cc06483a714ca00ac06f80531d0e3b5c2be8d430bce37ec1ff8aa319e627cc0508791094218844ed8b63033219e45688c5d00660042001c025008a392446585e71c1e0b4c6fd8001159a000c00f87611dae016a001cac700be00940228e491c1e232c1698dfb11be0004566803f1a5a086c6b78ed700060fac1f282e90882147402a87b7139233cc636890517162b441d380a114ca2dac11c84a102421884159801b1d0e26244c882450b8204c4436401b9ade2b3401f8d2d120a0e9c5328e0f171602845b58239094218846a187911dda2a8c4ed80d103323174041400380022b3446f88cb1dae00946a1802d008a392470782d31bf600fc696821b154635bc00d87d9138a01044e48cf318da24145c58ad1074e02843c8836314ca2dac11c84a102420f8462e86210976020c1598e870332000a00dcac700022b3446f88cb1dae00946a180451c92383c6fd83ff04362a8c6b7805d061a2df45a3884d1d0e024453288cf00722c040578cde80232b1c0298e871c1e35bc566803f1a5a2f5463685f301920e9c532802b13e60284250862113b6350c3c88cf305a6037c76b857d1546337c5b181990061002e5638e0f1ade2b3401f8d2d17aa31b42f980c9074e299401580531d0e350c00d801f0ec221340058a5f1dae128400880588007276c001405f9dae2b1c0008acd010e00946a180451c92383c4658dfb11be0ffc10d8aa31ade017c00080251c92232c46f82e700c22b1c5668081010e0b945be824d0ec2308407680eb01cd0186679805680bf01741868b7d168e2134743809114ca233c01c8b01015e337a01cc5e71c1e0b4c6fd87ff1dda00e202ec0251a86011472488cb0bce383c1698dfb11be0004566803f1a5a2a8c6b78cf3120a2b4477683a706c62994467802b01be016c1748ab707c231b462e84bb13e63a1c05087910afa1ffc25080390c420ddc4ed80830332034202dce0f000235bc566803f1a5a24141d38a65119e3bb456888df0436006c3cf884d18da27cc05087ff00723a1c4c48991167a091202ccac719e6014c7438e0f05a635bc566803f1a5a2f5463685f301920e9c532802b01be15f45518cdf16c606640184057958e00040298e871c1e35bc0128acd007e34b45ea8c6d0be603241d38a650056015c05084a10c42276c6a1879105a6037c2be85e71bf60ffc5518cdf16c6066433c8ad118ba00c4019c377047600ca02bcac700022f54636820b19bd015610d830d0bb1014e5638acd0436034c1d484a9012d014656384af116a231a027c1f7035901365128a19143e18fc0e381bd084100e632a810f105a15f431089db007101260038816808f022456340018d9a0002022c5d515a1000e00184368003000c000404380060e8a020c003069d00f600180548077000c1cf403980060dca01bc003081500ce00180da8063000c0dd402f80060bb2016c00313d900a600181d2804f000c09e402580062a9a011c003035d005e0018834802b000c0944013800603c2006c0030185001e00180bc800b27ec001c00d002e2b540198dfb000e00140098c6d001a016469685f3019227cc3e98ad1002a118c15586bf078a0d8c2e580030a9a135c00b86cd11020e042f38cf3004a26e47438e0f07ce1ffc08786551dda2b1c02b86b50052350c1ff822105be1e447248ed7105a15f431089db11ae009c37586ef004600940018ad10a9a135c00b888113721b34013800509a605b4226816f14862b2450f836e80472d142418bbd00a214943db87b3010e258c222847d02de308c2fa8d6d0a8e317405880831a0a337c0cc823b0045009e0148221158e2b44001838117a6130c013402980062b1c35a8ad109ae015c1b1854d0026005c3668381004a26e45c386510ce22f4c1fc80310986111c22b8299010e04c405f402780061ad456883630b96153426b8381004a19c45e983f908a2111c22b83e507d2) (q (ReplayFast.packedGroup 3 0xec0058ac9158e2b3c51f800100122b3410d89bd0702131c0038025008a009c00182e50e920dc45068ad1177a0d8c01a8815107e015421d80870e76216c0b68029009e1542004cac7159e000c0008005001a2b3410d8411001213dc01d8ac9005e33cc76b8e4900ad002602980fe800b003456780050baa2b42002c0070006003c0048004801f13d45554009958e0004566807b04360b9400482d904d2240440f821f001e06a44f34005958e0004566821b15a2001c001803f05ca02341308013001201ec1cb84f304c6083c002825708d621d2002cac700060004566821b007e0b940468261094a004c0088aab04c6) (ReplayFast.packedGroup 0 0x2b3c0008007000613d45554001800200147248003159e009400489bd00a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840082000000000800090000000000000100080a00000a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840082000000000800090000000000000100080a00000a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840082000000000800090000000000000100080a00000a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 77, 79, 87, 100, 156, 159, 175, 213, 219, 230, 235, 250] 0x4000840082000000000800090000000000000100080a00000a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
