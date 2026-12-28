import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15b6af292)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1aa34c62855)) (.fork (leaf 0x20220438861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16c6d129c)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10116f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c868)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bb)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842f851) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1be36c6585b)) (.fork (leaf 0x16224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433829) (leaf 0x11a804))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15eeb656a)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xee17c2b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0x122814))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1686c929a)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2444688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846f8d9)) (.fork (leaf 0x10d197) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6704e)) (.fork (leaf 0x1da2c45688d) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15deb4566)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa25449815) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2981b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x108a0f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde19c31847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1656c3584)) (leaf 0x1622bc568a9)) (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1b235c63857)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca31461845)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a6ed2a4)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742d855) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61dc39863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b435863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3d877) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x17a2c4568a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc296)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c23817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x151872)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b616c2981b) (leaf 0xba15426845))) (.fork (.fork (leaf 0x105139) (leaf 0x1ba36c6589b)) (.fork (leaf 0x14224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1696cb594)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15d6b3294)) (leaf 0x17e2c4578ab)) (.fork (leaf 0xb215c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea35469855)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e88d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x164ec2298)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2bf)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842c851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xf61bc3686b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021f43a86d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb296)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae17c2b817) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19631461883)) (.fork (leaf 0x1da1b43584d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1736df2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x168eca592)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x10f1c5)) (.fork (leaf 0xde19c2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x154878)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x79072)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e6b5568)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba35462895)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43582d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235464859)) (.fork (leaf 0x13e23c4580f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131c7)) (.fork (leaf 0x1021c43786d) (leaf 0xced96242))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x165ec4586)) (leaf 0x1622bc56891)) (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x153876)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742d84d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x12e25449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61b43584b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5b036)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd296)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x176ee62a2)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b616c2581b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 50 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14e8ec)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10113f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235469855)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14a864)) (leaf 0x1622bc558a7)) (.fork (leaf 0xee1642b847) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea35469895)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744a81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16ced229c)) (leaf 0x1822c4568a9)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10416f) (leaf 0x121812))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bd)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1021842e851) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635469893)) (.fork (leaf 0x10817b) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15422815) (leaf 0x5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14b866)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x172ede2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b23544c859)) (.fork (leaf 0x15e27c4780f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0x122894))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x168eca29a)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023846f8a1)) (.fork (leaf 0x114197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f52a6)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1da2c45682d) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15e6b5294)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xbe15c29817) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b43584d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101c7)) (.fork (leaf 0x10c16f) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4298)) (leaf 0x1822c4578ad)) (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f897) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17aeee2a4)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x17a2c45688d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x161ebc576)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1518f2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14e86c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x103163) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15deb4294)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1642b817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0x10716f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21642b855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b857)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x63e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1bd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x17a2b45582d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(finish h)⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1616bb574)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e195) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ba36c698cb)) (.fork (leaf 0x12223c46889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1696cb29a)) (leaf 0x1622bc54831)) (.fork (leaf 0xf21642b849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1548f8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc21742681d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f4568a5) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15eeb6294)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ae15c29847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba35462855)) (.fork (leaf 0x13224444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xfa1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023846f8dd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1cc31853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61b43584b) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x17a2c45682d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1626bd578)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x420740c815))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1be17c2781f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b635469853)) (.fork (leaf 0x10317b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16bed029c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec35863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc649874085bf23e4367873e85bb218442f817685b72fac46786cf0e390b664f6817685af1b4416acaa314dd0b4e5f788e305a3085413e42c385862fb20adc15b17e509ee13d8bee859f27cc43086d70cf50b365f6885b175e21e2165c9f102ed0b2642d8bf48587216c1614285850a2fba163c58917e90b16190831b02e909b6196826c85872fb45d8887885832e2c5bb42bf8f4205da15ec79f10350aee1428c5304fd0ade216842902f10ad60048b5517522f52157c9b1197e26d2156cb7b17e90a9e4df89bb02f50a964bc8b4b13590a6e5d68bf485331c845f54293977a2fb2139ca3d04e509de5408a791801056e0ad8a1d04e729040bd42718e4a2faa136c32502e909a63cf877e84cf04b4097817884cb24b457e8acc84c71614130c3cb079205d20adcbf31432056c50e425985d20d9212bc3c1077e05d20fec9cf03f909461cb839d02f1093684b90a683c7078c77b424983c63bd2123c1e31de506960d28e0c848b06947054239834a382211ac1a51c0d06ce0d98dfe846706cc6fe4231836637ea117c1b31bf106de0db8de0845b06dc6ef422b836e3772114c1b71bb508960058dd0844707646bd421b83b235e2107c1d91aed08360ec8d74841706e46ac41bf837e3522104c1bf1a8d073e0e78d3a83b7073c69c41b59a56076c0da8d1c840f076c68c420594da33245384203975a08064a28aec83ff279c0feca9b14d507c61e3817483db14c43cc882283d71d743af8c0083cb3c2c786894683c73bac0008eec83c3021403e41d196962bd20decd511aa6024e349809317e506ee3568bec836f37540c08dd6836737cc3d28df48363378c61f8de4834b38040c28e02821337046df8d951872365a06fc1091b55002e0058dbb1b56067c00581d303b236ec06f8d6b1af6363400581d9037236ec06f8dbd1b4636946ca8d971b1235e40f08d68833f35fc61a8d8081bf36ac6b08c2b1ac5002e0f180df03b235f40e98d6f03a2357c0df8d4f036206940d981b70376067c00590a52146337a005c00b19d9067e0cf8cfa837706ec68241b7836e344a0d9c1b31a4506960d28d32836306f46a040df83b2074c0dc81bf039e36446c98d811af635ac6b68d631ab6352469d81e5036a06c468d8d1d1a2e342c06f8d0883cb34ac3998d2683c707640e981b91b4e36a46ca8d9703be36346bd8d6d03c335646a88c251aa5077e6cb8d951afe30c46c041db83b6341c0be8d0883b706c468541d99ae2060c6b941d3837207446ae41b983a607640dc81b5036234b46978d271a36347468b8d0b01ba34220ecc1cf1a79074e0df8d4a83a307440e781bd1a7d07460df8d4c839f34d40018d36837f350c0bf8d44837b06940dc8d30834b06cc0d28d20836706dc0d98d10836f06ec0db8d02837706ec0de90a3214233720dec00b19d506ee0cf8cf8837306940da8d1e834b06cc0d28d0e836706dc0d98d00836f06dc0dc90a1213e336a0dcc00b19d106de0cf8cf6836b06940d88d0c834b06cc0d28cfe836706cc0da909f213a33620dac00b19cd06ce0cf8cf48363069467e81b10366426c84c8cd48367002c67141b1833e33c20d2c1a50362427484d8cd68363002c67241a599e6067e5f38cee80172f8c6704009801231fc0054195801231f4005418b801231ec0054189801231e40054187801231c400540078012315c0054005800a30440034185800a303c0034183800a30340034003800a302c00340018002302400141818002301c001417f80023014001417d8002300c001417b97d22f945fe417997ce2f8c5fd417797ca2fa45fc417597c62f9c5fb417180162f6c004416d80162f640044165979a002a0afcab500150576559800a82b7255c003415992aa001a0abc953000d05564a8800682a7253c00341519232000a0a7c91700050536486800a82931edc00341438f6a001a0a0c7b3000d04fe3d88006827b1ebc003413b8f5a001a09cc7ab000d04de3d4800682671dec00141318d8e001a095c6c3000d04a63608006824f1afc00341258d7a001a090c6bb000d047e35c8006823b1adc003411b8d6a001a08cc6790005045e3398002822b19bc00141138cd2001a088c667000d043e33280068217198c00341058cc2001a07cc65f000d03de32e800681eb196c00340ef8cb2001a073c6210005037e30e800281bb186c00140db800e186400240cb800e185c00240b5800e185400240b3800e184c00240b1800e184400240af800e183c00240ad8006183400040ab8006182c00040a98006182400040a78006181c00040a58006181400040a38006180c00040a18be2002204fc5ef001102762a78008812b129c004407b8946002203cc4a1001101de18a800480eb0c440024073861e0012038c2e1000101be16f800080db0b74000406b85b60002034c2d90001019e16a800080cb0614002406383020012030c17f0009017e0ae800080bb02cc002405b8162001202cc0ad000901560558004809702a40024049814e0012022c0a10009010603d8000805b01dc000402b80e20012014c06d0009009e0348004804b019c002402380560002010c0250001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd260c08348861b2be457d837906ed02160bf8085076a01f2004c00917a90c2e0bf830a859f05fc167430380120c320e8c30106060742197c327065e07fa134c18104d10f86066817f01360ed410983e0808b0164022841e898f1094614841e898b2fac38f8c8b04e1130e5368c9914e90a065f7834d188a0a020e3c1c5187a071a260c90700122d7c5558bd4897f16345fa44bd8b0a2fd225dc58f17e912e64408bec895321fc5f644a790f62fb2003c00712210fa61f48bf2894b000448e418b83162f0a0cac1950bcd04060808bea89471c745f544a18e3e2faa24fc8b917dd127645a8bee8933060c364449594362fca15acaa105690b8e00082e2892728745f94161830205821f3c3e717e50fae1f58bf287db0fb45f943f187e22fca1f7c3ef17e512460c287b8891705fc03e40fb81f62faa07ec0fd17d503fe07f8bea8207040c5f5402f82fa00ba18cc0050631121e0c0877e88ff06545e7447796f22fd223acb7b17e911a60048bd488bf2dd45fa445b91762fba22ccb7d17e9115e5bb8bf488a7161c5fa428385062fba15dc2bb17dd112e0bf867a845722dc5f7420f91662fba0e7c0090bed02fe11580bf1b92372c6e08dbf0212073c05f8dc91b7e1d546e041cf97d604d46d58daf1b36073c0cfcd7f0dda360205fc44b041e36ac0cf820f1b56114c22580bf039e36746c1820d07ca06f410481db0822081c68a8c171a2d114e1078dab08962fac6cb8d9b017e073a0cfcd951b36067c0e740bf9afe02fc6c0433995061b74102433386660ce40ba40cf81a6033c0ba445194d63314538444f9642331c58c4411882234a2107c20f1b651006200906a889b1004834444b841e36d20dec1bd1aa90f961f28d64805700f40158366877b035c10983bc888f41145a79046877b05fc1de83e0888b3a4c4478e9488873a4c44a8e9480e70d94039836688833b441888ece887f3d7c4e08f60887b21e45f6443b97d603f461680fa886b23e445944338dd222ca215c97f14d5109e59783d688332fcc1d7846707e1105e06a85d7050d09de13b8a70882b2fbc0ce828f05050dfe29781930a110c464828bec84fb2fbc14a834c844b2fbc14a827d0437088410f817484171aac39f41df86222fd20ecc7a31035074e0ce834c837305ac14e81c2836f05f431641b393ba27640bb41b18856109c5ff41a594de333453540df94fe2a14162837e801706c420a81a5036606fc6f881b70436082c00581b903a607646e88dbf1ba635fc0ef80df1b0235fc6e08dbf1aa2354c07086f317d5037e6ac8d6d01be36046e087271ac5037e6bd8d691af2363c6d180df1b6d082e1058d89044a04246cf421b844a042410d8da31b72002c6e944159c22386a0d8ce2d1c5610540d88e1c882b06fc6f68233048a08b67088e18837f08b420a820f1b7206fc10d8da4882b373c1078db31b5637346e08c3b1b7d083e0df8da11b3e077c0e7c1b51b0906fe0da820b1b1506d61078415082e06fc0e784110369105e0de8d56882b0f946b344119a4e194c692440f9dba001c76f440d9e32001478d440b9e4e25fc79444059fc22ab47f14403a076146c81e4401a0ce0e8483243fda10e06548444223a11e0024848421b8416363c11183e503a635aa105c21b07fa06f410543fd87ca35a20decd51037a2fac0488d5287f702340448bf315062faa1fcc2cb02ee25bc53543f797da1e8c479888084ab3a4c12a8e9487eb2fd416e82cb16e90f966b081bb1ac50b365f687a311e60b321f0c08700f90f7e5f983b105d20fc21eecbf516f62df44f882dc87b705ec0c1817887b32fd45c3884b16f50bee17d833305c50f5e5908ccb16350f5636686330c590f4e1c986cb0d9a05da1e6cbed0d3e1d04095887e82af055c0a983cc879f207c09b811302f50f365f983c1199e287a1e1cacf197a2b421e0ca1717e504de40d8137103d0efe1d683a502f10ee65fa8b75199e2dea0f8c3c303e10eae2c58bf487532fd45d68b74874f067428981c487432e242ce8bf487271d0c1c083918e9e05ea1c7c50b0a1e2ffa1c6c72317d50e2e0c9816582d207cc0e4403b84ce05e401d810682bf25c44bb8176829b057c0a6816518010e2606080c502e90e1e25b84b502e90e16286851117fd0e0e5f98a1d197a287a1c0c743023a1cfa1bfc25106cd0df650c8bf286f7023c07e43798ed21dac600437795fe2bec57c8afd02f61d8c3b28c0086eb4084580902286e72fbc1588371831e0aea1b7c9f30dde29aa165c9f305950d863688a7686b3208c642882086ab2fbc47a885b11710c4e3a8875306250d4e6438748869f28845f9434d84fa2fba1a5caef197e2bca1a4c7850efd07b629781ec824b046c09287448313413c0c49050868f1e640bd42d795120b5a1a2cfb1085e3eca169c8cf05a50d0e1d9858886833e0c7cc41879fda061c7f7433796a62c9218bd071062d0cc62558584865731ac2c6431b91062fb216bc96105ad0bde17b907a862f0bdc83c431595f62be4600431397522e7460043118b1e31442c2427f97de09fc627827a861f1bd437f8744861b2ea447e8bd486171b2c33d43098f1605ea183c84d0efd0bfe2cd858a85cf2ee417342fd91d620ac41142f7a0ea062c83b42f38f462bb2178c5d91512258416b42df8ca20b7a177c86510c605da173c7a310f10b664f782d885c3)) (q (ReplayFast.packedGroup 6 0x70c01381c8886b068c0d38174835f10d45f741ad835a06bc0ba460b964e2cac60043938166190c1c9460982f6147449d8af08c0f0a540ce81c2820723e445f41018206304c0804605892a32e42494477975e2e1423b460380ea05e2126cf5f049a3d82300c03501f917fe5a68b208bfb0c8c19481748bf72fd442d8bb108bd17e642d8bec85032fbc14882808b5337043aa8dbe87fb14741a5439b97de216c5f788f511650e661b3839907362ffa1bdca9b14ed0c5e31e8631036d0bde5f5803f08f60dea103c2f707fa0c5c103422d894e32bc21e41b591ea21640da41bf81920a442eb82808017091c116800b0b5238ba005c1bf0015091e6f1816b1bc906f61238043037917de23e8bea840f421410345f58dc61a9422545f397ea2ebc15645258a4a14222f8caa30b95121624284608bdf2fb434f83cd087a192c15f437397de02ec1b945ed83761aac20f45eb975e2dfa2f3c1770bcd17a65568a9f0849179e3738649036d0be617c8429098d04d66e081351b7d16ee2dd8af28bcb11ac23045e38dc61b9c0bb405180a200cc01745e18e8a03bc39f45df991212822eec7510ea630022edcc8b069d173e0bd86450725172e5a98651079d011e3a6869f0e8900c60188047005d149e293850886171a9418545c7928a2bda2dfcb530ca226b223ec47d15222fca170c64505c116f601b802e85c31aac170407f812e01fa2ddc15915d916e65f68baf0aa1076e414817a836b1a9421e4109836a04240ed45b78116137a2dacf3d1ea516ce3528176804b040401280fc8b5339040fd8e4282871e645798143104503d60ec87a301e9168e7348e7082832fb43cb84b90282208a2d0c11f02f504e62548139087904a61a7812906f9167e108821302e916763d18b4d03b203d607a88228b17221c2c5455197da22242a84593828a052c0bc458f890e05da2c6c17d0435162e4468c008b133ea47de407f80fe122a2c3cef905da3bea1b9c37317dd16165a8846886e70a541b9457f9ce23a1a2becaa70d56194439f457b97da1e5c44484b88af3052409d84b88aef1d3435087448aeb2fd410a85738b36114a2b7c6a708950a365f7828d05560aea2b6cbed0f461aac5dc843c8ad7233c45f45238a462fb22b4c0c3018e05d2176c93105da2fca2afca7d15160c522acc9290995155e2898555807e0d922a9c177036d15463cd84b88a9f06ec04d873e8a9b231c45f454b80e6137c0e2410d8376043439f45498d3e1d343a5454785420a3c24f4545833205d22a1c921126e12922a0c48f017a118229fc7fb0fea0f0a1e7c9ad136205541e7453d82ce05cc0b0453b82ce06340b0453996a62c6226cc0cf09b114de08f812b0e8914ce5f5868d0e9a0a62298c6e917d62a0c346874d119e0a62295c17b054e24ec4db4529918e22fa291c69f1116148618d8ca30951147657e8aff02f5144634c83d48a1b12ac5c384568127024c5f541f783ee00f40e3450b984e0fba282c59b0742115a281cb2f164913fe49384ca86f72fac14e837a89fb0ba417144f58066031c0c8802e89e70c0417144ef97ea166c1d5885d17d913b65fa859b043a0eaa274cbf30b36021c1f444e591ea2fb20f9c1f303ee0ada271c18f041d0aa614a82a9093d138625984b102e907060e08c410385137e0f981f702f1137606a84d9891e11821aac2a1051e0d5226bc29d02ce070a26acbf5170a115a268c035035600ba226c6e108950cee19d833d02e910064be8a6a87cb2a1423e8bf287b7054457643ad97de1bc410743a59c4238e2183ce211c6507860bf801304ae0782126c3ad138e27341d283da844706043cf8787060d06d60da822283b706d46d781db049a371a124c1b507ca09246d8418983121002220d01f20551046800900e846b3f4411a440f9f5a3f02206cf5b1ee1102e7ae8f70880b3d747b941e39d76078a122ce911d4d08ce7328e788017002c72a422d8016394a111cdaf07c906d611181b51b0d088e6c18d9c840f41fc11140bf817e38f20dfc0bf1c75002e05f800b1c7d02fe103822d048a08cc05f81bf1bdd081e1038e288807081c7134223a102088a17bd07305ed1006830840087fb41742264189a072062211cd035047108d67ef823484633f7411841879fb6061c2028fe6830f061c7f941e59e0e0792117cf05045d08a6781822883c73b340f1420d9d960832104cec904110f966e281da849b36b4124cd831b3106f668b81bc848f34540de4223848e088c1fe908c8447088c84a4247849a091c1fe908a848f088c84941898312413420190428313062482b42398472412c20190408473062482a4235846a10147f54235830e3fda118c231080a3fa2118c1871fe90796118823503ca3c5a11ac40d1e4908c62058f32845f08bc11881e51e2908c62068f22845f102c7984229845208bc0f28f12845f1034790422988163cba0f1c1e30452110476d4229881e3ba2106c249041a110476c420d881e3b9a104c2470412110476b4209881e3b92103c207047202fc6f58230840f384470b41db83b608d411782291bd1076e7088e14837b08341f281bd0412076c1038410899f3f5c7ea84cf1faa11f47eb44cf950a2fca131cbf50b5a098a265c00112de250448e44c997de067413e43d582fe1a0433d407d82fe020c03e437997de23e421942fb80020bea1bbc17d07a9) (ReplayFast.packedGroup 6 0x1f6e23383af08c11f661d783b704090b065fa89db05811f5e5fa89e708bd1f5601f86068ceb1b3c46488be8b4708741e5809b00f911167508675088a168a3e9c7a117d91f461d08b8704751f3e1f2846f08f629b44ed8bf28f9b2fb447986cd02ee1e7418d47cb8ca223e409b457d91fe15f23e4c59903291f1e47f87a311091f1646188d118011f0e1f28a7f0aad056e0ad8bf28f8318cc0bb4005800a05ea276c85109d91956044810682b719540ad475d8c921d72123cbf3147a091a3dfc51d127a2bd23dec0a501521e143ce858e8f771e7424347b98f42121a0fec97303f91ede5fa876708bd1d665f58759190214ca3dac73917e9161e76082a11d7d02fe2c380bf0f6638da05fc0bf1c9d1ece7208e43189a38ba3d8cf771eea0edc4ef8bf28ec30e845c283ec8eb71d6c3b0817a8ab70e842ad847484ff0c44272827e8f5f1aac2f047ad97de23cc10747ab92d22d345968b248f532fd412b857280a3068402846e5959a32ec56846e18dc21b940bb41f983f207d45ff47a785de2dfa3c7c68508951e262ec81a9050d124e5f98a85092519ae1d986b90cd62fca3c1cbb508d11dfe5d7884b170e2dfa3becbbb0b5a2bb23bdc6ed059629aa3bcc6510eb91dde47a86cf0e891dd647a87738d9e22fa3b8cbef05220e241a6476f8dda0a043688bea83b72d340ed88268ec721d43b1476d8f462d34576476b808606da3b1c79b10e61d8a3b4c08f04751d9e1db89db17e5091e49682468ecb11b45ff476387221d223afcbef052203241a647598eb22faa3aec8ff03b11d66346874d07191d1e25684af0e051cf61208c2704851cee02f87028e73276c1c7473793ce2a7c535473597e60fbc61383f08e6725ec4be82dc8e632fbc1a68c3305050e3e5c2838e848b091473e8e8a8e5f17541c384bc8e5725f458d461185220e6610a8286871f2fd422b8cb708b108a61c78398841308241144587817e3942117c61120190796117858703ca3d1a394c22f1e851c9e1178f408e07035c38146fb81621bea360c9390d811c964be868e8e4702b40af82ed09491c865fa821701fd1836367860c8d170f14345400996a2002231bc3a10c6d0e4e058839280a302e4028453d8d9e23b43a88742831b063429e44d1865a13420f0c00d03c11a6619284ad0a9915be4f4856e8ce719cc5f746058c0a2fca0dac1b517d919fe42786990cfe113227fc9d909fd0e9611983a485770c4447a82ba859f1aa4167471f95061b44538422d845a2fb238ec97d12f605da04ec09d17fd1c6e25684af02e91c5e5fa838708a511de16e84768e272fd42ea84528e232e145fa456b91e6216c2b542319f9a08c2387c65110351c16029802e8e0703640ba46fd93a62fd237dc51d0f1a2b3237cc787090d1bde2dd817a8deb2fd42eb83aa8c5f18bc0db46f381ae122a208c0cd01a205d211ac23508211b7e5f788f312fa1b7a378ca8314e11b9e4b789750d99184e5a58502830f3ee43098fc9030d1b8e467849c8dbf1b34107405980b2017411f46d797d60a64640838c83b720b40ed46cd90b2215c0bb46cb85da2b3a35bc6b914da2a0c35b46c992e62a8c53546c7972611fa362cbef054212761158cb509391b0e4b986828d83248425246bf924e129235ecf5f18ce3d8235cc9df0d711aee0d286b987662fca35bc3b317e51ad65fa845318da12fa359caa30d6319444d846af95461cfa356caa30d2f2a0c53b4695839630640e4445b97de083c64a845a8d271a7c5f646918cf205dc4bd8a6a84032d2c100410182022faa347cb4d16311a2e1d98bf313be0ce2344c23b00aa0902084cbeb1b2e0422341ca75192e29aa004c90700111a065f5803f053a03ea33dc59b0b210b9e1738bec8cf327944f481768cef27a4354844a8ceb3a8c73e8e868ce70a0c617827a8ce31474579466f82ea0e24017466d93b619ae5418a6c839b059c0e64669852a0712313c62714d5199e1b48c5906cd199604d848a8cc702dc05c8174805701cc01581788cc30f94538465f8c22402a32ec1990c69196e4658b3908fd196617581788caf31641f646558d1a05ea326c6f10dde05da31fc16b1591131e4a384c68c7b108462d841e8c772fcc1f88c2307d518de5f9847b011e0fb2049c8f50879024604880928c6b144c31543ad875a2fba318cacd19362b4a316c85b175e2dfa315c03f038518a60dd82cc8c4f25d41fc462582ce0a7411d440194d610044bd82ee8c4711ec1f443ad91e60eb2310c3ed07e2021c17481748adf1b8c2b740ff975e117a025c0fd009603fa30fc3af019212342f2450b87620ba428583de87231d341c8461d838601840e243dd97ea2ebc1ee461b8e8632343a34619951229ba30bc23b00c608fa30ac2eb06d9176e32887428a9b0ec418084fc89db23e42a644bb92e609220cdc0370336070a09acbf5097612dc09a838689772fd42cd84bf0976086412b413584ae13b2084c109037a04d46d544cf86c6318c1b543e797e60f9c63483e8888f2fcc1d984038b360fa2124caa30dd229aa123cbf30bb6125211ac4cf0469061e26781868467091c20142298b0e08a2117c587045d02fe12380be837b091c0de82488213091c0de81088017002c1194189888e062211cc447047110467fc84108463133c11846139ff23ff2308cff91ffd183e37189f314d518364648102804f))) (q (q (ReplayFast.packedGroup 6 0x1b322d3c6410ae718bc0bb45558a3a2bd41a5893b0f3605ea0b0c16702c115361e281de88932ee410040ef81de043c40f409f8f360d2a03dc365038e11b40fa8bf506ca112422984bd0b2a027c03d452997ea0eec2b9437b92e61ab2129c25306f60a62145c28b17dd0efe0c0879f077e1c0a1f3c3e702ed0a2e14582ab05050efe576894705c50db64e78a9b14e501e63b28bff06da01e423041d1928e2bc465181d086d3193c3b542fb84c20bea04ec3bf02ed01ee1b2836900f60272282c9cf153e1c7a1a0c7b10681002e333800a899f1ec47bf44ad8cce398a240c6671cc110e63d88f808857250435f4081812e02043794337965a258c19b4427917e23cc5f6442590c621940af8b2486c725cc1b1435386a61d121f3c7a115d90f8e553864b13590f6647c83bf8c92206a1dcc79915fe1fca1c2ca830dba29b21bdc47d06c90dae01b80d286c72a0c36e837a840f1b7445f41898d9e2a9c2bb85ce82df11bc2ab414790020624103410d8742092c1f34029805225ca075c16b159903a612587d0805304340a3827904ea00a418f85130a4901161d987b6805304340a38029018a0304064826f04f2097c13a86eb02de098c1c480450bf21f74125836a808b09bc0628279021a1bac13a825f01920304014814702de098c1b1873707120c141b580eb01d22c6c28d8b2d0c3a19a41628365005601a4022436b858a00fc3e7854d01f619b45f94363965e2c6a180c51b038905be0b382590fe9043606280c104de097c13a84e1095a05bc035806f018a03042708bf5095a1bac086803f00de01ac5fa800112fa0bbc0b18bf308f625a41b2851b087104360868b1b0a361f3c2aa416f8712060402f816f1636096628d8b2f0c55092e5c2808f17e505be5fa897d12f60b2c17784d508ae2fcc04787d082c72fd44ed84d4828f032406280c104be09d43758aa3028e13842568bf5097625cc21389db14de2fcc240810d07ae146c01f81c300be0e240378258828f02ec0648aa3005209bc13c825f04ea1bac0b184bb12e60edc4ed89f313e229bc5f98147090205bc28d8b2d165e00fc334861d03e6165c125850b17e5092e1c4818102ee192c0db871901f6022c1f18363077e0aba0b7c9730fc1058e5fa85ad097a0edc364414b8ca20e041e7414792e62a8c47c8651070217c2072caa301c725cc53740e184962ffa04acaa312e60692014c0c9018a030413782790dd6025406486eb00522fcc4ed86c8812b2fd42d684e1097a0edc364402982960254064802901ca038c07080c5018209bc13c825f04ea1bac0b1814704be09bc07080e5005202540b183b70766115c43188650e3a2d3458c4147828e06040b78b2f0e562c6c165871d10ca14141b58456828f0e2418085e907ae146c59682e9028e10ac1b2436b89c216420b7c16f0a36135a0b7cb4d1641058e3b087d10762059c1c4414b805216c42d685f917da1ce43db86370fb9051e1db89db07dd04365968b1a812b12b405d88f90052039407080c9018a09bc13c86eb154619440868095014a02b40c0826307120bbc1808bed0afa25cc0a34095817623e40648aa30dd6194439f80950156045c3f6409597da032437580bb154609bc06080c50ff6025431383b70052038407281a507da23e4328810d0afa216c0a5863d0b62156a0a5c0c90ff61bac05d88f900ea052c0a28aa301ca038431381a5076e2d4c3288aa30d6626b40aa875b030a1f8a0a3caa3049206941db83ed083e16c42ad409597ea16b435d872e80eb2a8c2ed402980522cbc4b987e080b723d442285288053016c2d885ad0bf20ee403a805b0b5e169c04a80e304be09d40a38029038a0e1428d83d680eb016c07180e104de097c13a8bf307b20adc0b481cb00ca090a02dc05b04be09d403a84ad099e10e203ac0c90dd609d412f827904de030406280e301ca05bc02d807506d605e430e81630a36144c1c4842517e615344bf8b1a899f0394071851b165a070c30e81c50056017c0378388895b12bc256838888732d345904425970a276c5f6885b0bd50dae01481c5074e146c1eb434f8702109203ac42900ea01dc21c8bf3170a276c1a784cf06d60d8c4bf851b16350d3e497834e82df2fd427084bd0d721b220b1c16f02c605821ecc5b10b5a0f645f645f98b5a17e45fa46bd9e921af2400cbed20da2eec83747ff91f222fa129c299190609c2127c253049e05e23fec5ad17761db2333ce571cb2085e10b8bef10ba2fb21cec7430e0e06da01ec03d073a199a3fdc96f12ea05da3fcc04306c9161657e8ad28a8b06842a244a5856e0ecc1f941bd954a16120cfc1770cf21292084c19f037a04222d4cbed0f462d342dd43c197e60f046668494837b16a40de434f97e629fc1a747f78d5628e23edc703091a1f6a3facb4d163d1fce5788cc115e515b65f688ff0ad91fc65f7828f17de08540e9476588c61d92104c2091d3a3aca3f7c3b102e91fb62f186c88fd300dc0ba4587906e2072104c587041108362c3820c83c7161c0f147e7975e1db23f2cb810bb91ab636886ac8fc72fcc0bc82b705d60fba3f0cb5316491f7e23d8bf28f232d2c59140d381a6013c017413d8f22121c09e88268b6f032406a8beb0da615f22cbc3f107da0bac2db442595460f3a0cac59703290ede1db89df17e50126212804908351f762d685b108e9) (ReplayFast.packedGroup 6 0xd0c5fa43f787ee2faa0d7c1af17dd0dee4ed837a89db1ba427646fb816a1bea36fc97b0dbd1c8e39c8bf48bd702ac391450b8a162fca2d1c9dd0bd50a7e28c829e837b241c0de40b7816e168a1a4c8570f420d223cacbed10b21aa447982e68f1f190c3a140938f42024a396c72d0931024e5f686ab01251e3657f87950fe5064619481908efb1e8422446c7951e1b1a1b5c5e10a3906460c8836a8edf235446283148ecb25cc58c45f9816617e23b1ca9f14e10f8e4a283e28eb71aac5dc80470e8a178428e87f315ea1e6c49e83908d872a6c361472b97de0a3c10a82828e431a8424c436192d22a7c1b045e995061b442f447199746182a37bcbed17721aac47f87a3045913de2eb84f68de723cc22d46ef8dde1c7236bc5fd0b791b1615882868d7f148c2a8817a8397072c0b58aca8d672bf449d8af48c13036c05980cb0c111ab64b98b18886723d4219422f845e406227bc48d063a13da268c84709a1128e322861a83bb077425145c397de0e2413e454d94fe25a4536446d97ea16b42a6420d9d6e083214fc5c308da0a7a34dc8f30d9a116a343c973169a2c62336c9730a7119ae72584808ccf146c59044f38bfa13ca320c59f02c10e3e1c78bf48c7316542c8409b8796026a1a1c59b068517ae34385ea8c6f00fc33443d58d360f52317ca7f0c9a08120f5c1eb0a3918ae10c821d02e917ae42485f48b770e5c18c409b8136106a185c859061516c642d845a89231e6c57f878d1112124211ec23d187a08fa2d7c69f0c5d133e7b484cf1f21168607a81428b0b0a3c0c786948ae7085c10a8bed0a772fbc479845a8a3f25cc29c44fb8b4a16541d5429f853e1f2227ccb2b0c160c545d28af28287050c37b4147851e08540a344d18f421be205cc04f0172134217dc6e102ee192c0db40798f5601e204ac2fb02e901e604a84f900f22fac0b787c304090256374809489ef0f1423780c908c100be01a802e89072a6c4b98a7485470a8c24187c8835f23e40d78cb10455134e06486ed0d91025628f84d300f22fac27d84f7012914b61e2846f09b902565f782150ebe1dbc04a451f969a2fb43bc44e7908e21240bb44d592d22c92269cbed0e722fd21f1c15f07c511a647d8468885708543908bec884f0bbc08143f78c721d3c26243e7878a11bc2a041ef87b207ba1c1c79d090d0a26155828905050da61c884c483a321640e842e391e622fa03dc1df078a01ea0fac3c50cd501e627b807903ea2e145f687b505c61b4c36e87f085c7276c33687330bd507d627b8bf503ea0b8c36e87f085c701e404a4299851e1b1211ccca307cd07d603c86d3012901ee4b98aa314e501e603c89db00f507be1f383da83bb03e414c407b80f601e45f684f703ba1fc43da41dd970a18b20edc21710b60d341478bee80f32fd403d84f70fe21b7403d84f717ea1fc45fa83c500f10746354878e80f3074403c8bf5042a2fb4479845a83a32fb427884f7097a01ec03c8bf509f62d342d68bbb084e23cc3d183f70542083c21e811f050e15540f7859c828f0ac420b414184e61a341c141198c9e06da03ccbf5078a01e403d84f717ea1fc410b84f1169a12f45f68cb50ffa07440ec40f18472051a03cc07900f613dc5fa86dd0fe101e627b84f1042e01ec5fa87f109ce13e427d852d0a3e2d3407889df0232114c2cc859517da215c0af81b30c26043c03c81f506d2071a078c4f709e201ec5fa87f109ce13e427d852717da0f1442c885702be16bc65a8aa30c96152410b84bd169a2fb442b8bbb02be1554322842b0ae501ee03d80f102821d9c1e284d4828303c41e28bf481e301ec0788b850282276c5bf414181e22ebc5f6410f965a258c59240f180f613c427b8b4d17ea077c26980f1028203c427b84f103be134c03d8b4d17da2eec3d188ff01ea043a0a0cbef042a10541888bed17761e8c2dd8af3097210f457f811f02f61672087c14107ee16ec2d0843c820b2aa423440f189ee13c40ef84d300f61b4c27384f909f62d340ee8bed17761db43d188ff07ce251c25c843d05c6047c2aa864703b6071c07884fb09ce2d344138105021e131415081c902ce1c0c1074363939e0d8a1f3c0b3019615521edc0470b9d0f6605880b50aa90c2e342830a80f701ec4ed837a877f24b42c2415b848e056a0f3c64302f5027641b883f02f501ee10b84f109ee0dec4ef81190c5601ec04e807b09ee13c41bd89df0c56085c25e8b4d17da2eec3b687a302a20f64366409d97de13dc27889df097a13e45a6841506222fb45dd876d0f460efc0a8809c83a325042d8407b89ee13c45fa837b13be18ac10b84bd0232074427b84f106f6277c315807b042e13c427b89df097a04645a6868d17da2eec42b855502be0f6c32081b280f713dc27884fb09f20dec4ef862b09ce2a0c08c89df17da215c0af8217097a2eec5a6807b0232215c0af864507b501ee2aa80cb016a32d410b86d3169a0e44349862f017a1b5c1c68b25165a01ea0e8cbef01aa085c36984f109f213dc5a6841503ce2fb429d8bbb0e060004171894703a21df41f38afd0c961d8a03dc04300f518be06580b507221d24643804687b702cc42b8119042e1b4c2b9800107b61e943b1853b019d18ae10b84bd0b5a2fd2313ce93049e3a522fcc3910726190c64787488bd31c7454f8a768b63193c36645af8856)) (q (ReplayFast.packedGroup 6 0xec417483ee89430e842cd847488e3131413884a1012211c41f44805955a123c53745c3896a12dc2c185c28ed30a442cd82150ed11f1610a859b0c2d1e2e0948bb109791dfe43085f48ee7251c4a2841e8ec72fd44258baf05591cfe5ac8aec84d3218c13446598ff6092211ec025056d0176046805d04790fee2ea8bef06f2216c5f643f187ca2fcc15b83eb07e20fec32c472d872e2a8c0d28a6f17e60f9430a46878d0e05e2360c29d0ed11abe0bb82cb09951a764ed833880ab015402e410181160402338c1f30959014619980508caf0b2c3bf422d97da23d41164347868e19c230cc79f0b1d129617584a487e7023402c83f28a9f2d34590437197de0a541b842c582ea0b1421ac4350e090fae5f9865707d501765f9805d0cae153a222ce7117da3a3422245f792d218622e0c7a317d9169e5ac85a68af32a6c4b989451359153e02e805507d5152e36887628a7f23fc36886510d5d057e0af82fa80972fac01f804b0a95138e28e81eb0c8a1d0a225c69d089511c623885f6891721142714087801a095c043848a81ff2fd442d80fe8a63216c22f451197ea279c1d444e5875e13621b0ca8913ce0d82261cbf5175a1f5a210c421155a26b220bc217042a083a207c5450a2614220c5c31f03150e6e158841680b71ba402d438f91ea216c3b9418b83162fb45fa89db071d02162a7808486832cbc3ac418b97da062a18bc9db10090b6e1a0840e8317062c5f586dd119e0fdc541834911ea14c428e88bf10b22cbc16d871d0d81062e5f688f50dd20e6c2ea8579041e215c38e839b09ca17542e9818b073613942ea83168317062c2614317952e2a9437488f50af208ac46888c3062a083c42b81b3062e2cbc28885030eb2217429f892d13fe2d040bd81b70f8a1a7c44d872c89cb1ba447a839b0baa083c2e9857910ae1c740d2439b87362a8a0c5ca97154a1ba447a8b2f0e7e32f454b8aa515021ba447a822b11860c542bc83490a061cfc5a08927140e1f140bb8ba503160c5c44d8308889b226c0c5439b8dd211340d28349073618442bc871c889b0f9c1cdc8f50736174c2ea86e9034a15e410788570e390e6e374839b096a12dc2e08349034a210c2268a7087371ba41cd834913ba2d3442a439b90a61ba42728801165e23d41e284f70af20e6c107822b03be215c46888c30252210438e863310aa1d641df8927140e29e45a48b410d9a0c5460083170f16062a429c1a514e211364bd897d08991e2e44d817a8b8312341e2885285471704151463f8572073a2bcc8f50f15090e31f824280a301440ba4149829220242bc44e5842a13923c5c859041d1d663c58aff0785113647a834902ee1b3435285f5141a113216dc53105b60c22360c3c30f0a1e2c5f588cf07ee1d640bd86c117da0c2c0bb83770c9521764fb89f90c610c2628e8ad1077e0c221b4cbeb119e0da242ac71d0a051dce4678772809b05e4128804d0729214e2b4846f08c1114654f86e908a1212610e807c908f1aac139893d177228e2319c71d14ed0b6e5f58a830366280c31982da8c2725cc30948418e3a140c1158a77169229e4420484393ba1ba438e81a48e7f0d24107822b10b22102288c84104551136288844d0bc2284428e863083d72be457d81ea80af194c02b873e89cb085c272820e908323444618315165e1c74592863116822e343e2450f8a260dfa151c50f054520f647a820a8c23175405d81a90562184241dc6e901c9001644c8005049d20e63d087b9157e2bda41bc51b164513ce279817490672bd46518af081272fb45dc8092827f2bfc09f83c2905b13440bb45218a422fb2415c8f507b520a63d08af2854f25845f68845054d20965fa885b175e11d22d7c6d30b5d10fe21f8f3490430a7431a481d864e0f9a24cc68d093120664798206902f167c3b844858ca21aba103c8c9040d086e10d87c888cb1194242457b97da23cc422857a8eb72a9c3ad452b896e12d429548118d4a1cfa2fcc651070114ae5f787030fe102c605885f8854f2a8c47a8523054e14ac32282ae8f9302ec3e4480f876615d21a7c8f915460d3a406c7291ead1a1e01c81c68af72fb43cb88890af5199625b838704c2199204ac387012905760ae873e80f301e4343480b954a1e0a404cc910635201e0cc816085272eb414987b0900b2e14316480397de06743f88c330e5520061d08b850d691fd610a82fe850f086c14a8286859b05dc32788f303b105be30e817882870c9c0b740f591f22fb416687a301ea2ebc34f81428fc32e14316460987422e1422945a78f46169a11cc2390c111b1610a828f08221b1217fc3b305fd1f761dc8a9f0fe617e42bb851c81df03bc0bd457b863632442bd47db8a5231d43d847d198ea114a3e4c295031e1b123decf6d08711b661e286d88f630eec17f4793807e11bc07e44178436105a3c0c8570f021e4c2434675908a19d236cc5ad09791b560c7872a828f063c0a345a7977225145764237853a08dc31a4255953e1ba453841d18daa0742070ce931d2a0954070449982f609cc24c45978db2028c2d344ad97e611ec2cb41e5815a217c3de41e383c6079221cc4391f2902fe05f84ac89033934240412997762fb206fcbf30306037c0944739863a1f6a34dc69b17dd14b62eb852c8e5f1cbc5fa45e78e3a179a219c43317dd13ee27d8bf48687) (q (ReplayFast.packedGroup 6 0x84020802d09d21f1411f83eb05da0bac02a817901e62b3c020807104f209bc0118003153e01c437581148047152c20483aa80432fcc02f807104f209bc375802304b205f401083b317e6166c18682ed12e60fbc39b819f0fa21df45f6430d86ca13ac28d85fe84b3017c5f9859b00e209e4375825702ea138403583e90e6a0244076856f10ca10242774115820a157c28e88ed0aed03ce28d8b2f03ed03b647c811481d301c4111826f0dd6097c06280c9018203cc07680e90a0a2fcc2cd876900be05d413083e880e309d413786eb04be2fac06280c9018203a41c3807100be09642a7407197d60314060825f0dd609bc06480e902ea01c4035830d139e2fcc047859b0c450c365f580c5018205d403580230192097c375826f01d20e1c228825507ca153c28d803f06c90b665f9808f0b360fa2074ca9f17ea279c12a840107ca058c22b83a1049603a402f817500e20fa215ecb2b11aa2a2c5c1847e84a72d145938b2081eb094c3ca80f5169a12ac58c871d17da215c049425397ea17ec5f640f58f2a03d45a686eb05b223e407a86eb022a033406880f5169a1bac12982bc85b32fac06280c104a623e415e42538e3a1cdc58c838717e904565a687dd0f3e0daa07ac0d50dd603245f588f90162035c06c8b4d0772041407a80d50dd603245f588f9169a1e7c3ee40f581ea028c3538115114a0b641c3844b0cfe130a08ac0ab0146041447c80c917d6035c06c8b4d07721bac45f8427022a2fd41c38b19164225fc28d8b2f1656094c3a8830c81eb035c06c8b4d01ea2d341c3871d163103d607a8bf48cff1d4c54c8744898723143b7867e889724f40bd839104e2112a111c223109a213c261871d11350c363a98391061a24f433f46f995a63274567467f8e322c82330ca6f19a229b2261c6eb044622a4426884f10a22fd425b84b50e0610441c48beb06d72a7c348871d0c920e74537422391f21cec5f580bb153e1bac26189e90cfe1a9c1b5873b17d6032437588bf153e11445388a6b07ca25fc01f822310d621a45668ad105da227a111c56f04461c72261c73b17d6032406280c109861bac13a88a7007e2a7c12f86f90a36096402f8023071201ac4518365139e198237cc73b17d6031406084c3114e2c6c590871d0df21e1c56c83c31145229e4b48b2d1635228e5f98beb018209d412f847b007e153c28d825900be008c1c4806b06c9227e28d836489870e1c261476591f202c239dc20711e62fb2138ca2f145a1d12129c0c904ea1bac12f827104a6070c035873a820b2ecc47e8b490209156e5a5876480df04a42ad402380de008c0ba489d97e60adc1f5489b969a2c621a7c651069d22564a18aee828b051404580fa8a97279c2a5425384e2094a16ac96105a91c863a68a410e4112fe0948bb1097d223e37589cf17d62a0c54f897314ed22364b98854836f25f40db47cb8d4e2fb447a8bb910b204e2077c7cb01dd200e47c86e9090900f6289831f007919a60bc84df007219a2338c3810e8604440bd462f8ce207122c7cbef0baa200a21ec1b30c5d0cc62d68330865b05ac2c741a183420cb42de411f8972047c21e486f8dd22a8c1c0431b863621bc253430396ae0c0a351c6a3148228e2445c0c5006a10d2444c6ab153e23d43748744837f08540df4885969a2c820cfc177127e067a441cb4b0d6522060c9882090fb144c43e487f82522ec4195487d863e149243dc08f0f890be62d683b305f1178e199837e847b08f41f6432f88ce1982087c9e7153625d42f18a770bc6043c4ba8615065e0f944a28a9b16962c9428a864f073d18565a58b18873f26b44dc81b7073e18522f1c0a5014e178a43cc3af0bc9043e5a5810e850b1bb445782848fa32fd43e883aa820329ac3418a750dda0f9408047d3825216b43e9834a90ef04a42d68aec87330a3c1cc42bd8ca22d6415e446d97ea12ac2e9846c82032fac133810102f10ea605680a902d6163a138c04304e10b665fa82d90751219e42d82e2824304c409084a68927124c17683648933032c05780b50931212e0bb86490aa518660528866891723d424544f3814a18620f8c1f109e51b160c786c48bd3273c2f4425384a62faa3bac85b0ee910d600884348de71bcc5f747e193b61f822cbc0a70b2d1836428860c87c7028c1f1414990962fca043c21d010d04ee09d81488a1f0c7c28748378a2620da3c9c79317d5202e47e880a8f631ec45fa47db8fb62fd23fac7f517e90bfe17f8bf48db31b645fa452b98ee14aa40cc845103119d647a86748ccf144c333432b97ea0cac25e445797ea11d466984568eff27cc3bf480997da202425c449d893a2fba002c89d000907464ea81d090eb02341f544d7807e135a438cbf305d610a439a46e59696043a33ec3a1170e092c31244e389c61b921facbf5175e0fd2225c67d08950fa61f48bf290df085c0948b71097914c62988bf48fcb2e0c3f2486d8bc205ea38cc71915e9219e3cf861915862bca078d02520b203c23dfc0cb01662d343df485d90a22e1c23a461580860d9a03bcbf305d6185403b873487d30ba41f445b18b622fba1f1cb4b07c52156374885395460692425c08d085a0fb2421c85b17d9210637686dd05ed18de28986368bf7279c2fd458b8ece276c39a452191ea2d5440544c597da162c422852087df27a436143b197e6) (ReplayFast.packedGroup 6 0x2fd40018125078a04a406c806501ae0e1c22a8bed174a2ed409581bb0d4a106c036870303021c7444d412b81922fac06a80d901622fd403280d7070e1ddc3a887530c16153a092c0b112e61bac0948279034a1fd45f9410592f625f436681050e3a2c8455f8486820b2bf457f88f50d4a17840bd81250bea27743fa8bf281eb1c7c5f940f382e21d5c0f540e9856e0bac2dd40b181621e8c5f640b1969a019407480d1019a02c407984e10e362fb44428abb104903ce3f38bec81d32d3437580e900522fac07982bd060623e4075804717d903ce57b8baf17d903a63f38bec81632bdc5d78bec80cb02c403287e717d901960588065169a09e413a826f0dd62fd407a83c507660f245f983b714e22a0c5f5838901d203cc5f640e9805a135a058cb4d04f209bc375802917d604ec082802917d609e413a86eb060602c45c08b83025621f444d82530a9e1c944bd8ac5084e09a446282cb02723002058c105169a09e413a887d0a9e02c443180e917d902c639282cb016104ee36c80f501da0edc5f98a8314e104e653e8a7082572d3400c41158b5a19ea082c9730b7d03de1988bf481eb2fd425e8bed0f4621da079c8f30f46208c17e8aed105e04a45d78ba5176a0cac25e8bf517e60f144ef827681db2fd42d6832a81d714740f5878e81d32ebc41c40b18c5a2fb2038c80f17e901965a9806480d7035c06c80710e0501965f6806b01aa1bac0648beb04de09e403287a30161019636c8bed16960192058cbaf11ea018c57b407185d207c2035c9730dd629ac0d28a6f04ea184c5a58667076e2fcc00e81f707e20e842cd882517d9019647a883300c72bf457f83da8047273c0118bf28007000c5f6405f80c601940e4404181d618c4569851b038100b628d85131641008e4f389eb0ae9006613c827512e6117458c8b250a361492001ca9f00be2fcc001801901762fac54189cf0dd629c200cc05f17e6273c01180190dd623d43558a9f0bc209cc5dc8a39127a00b43e3400380be0064001827904de032406a806b17d601045f98801048d01ae06a826f04f2000c02f8bf313ae1e2c47a80c917d60064375806b00be2fcc13c800304de274c36c406b8f7e1db41c8827080bf16dc0358beb0d8609e400189e704de2fd402f85ad065501ae014805f969a09bc13c800310fe017c3d18af280bf09bc13c800310fe008c00c86eb15fa017c06a80bb17d609bc13c800310fe008c37588f305ce1db45a682e3146628bc23488c50abe29c202fc8f50d5612a4016c6ab11ea00b202ac0f7136d01061c88888805b222454f812b10d9008e0118bf310ae216438e802d0192223a016c9cf0dd62a7c5354023800609e4137885b17ea166c35a401980322fac5f6802d004609bc13c8003005a2fb435588f500322fac375805504de09e4001801917d62fb435588f50a0a010409c885b0db101565f9887f0272216c42c8bf50fb615d438e86b680471e6c0118bed0d5623d45dc879b094e22640be822d0586000c13c826f0dd6097c082805f17e6141402a80d50cfd017e5fa87a90b36059c120405597da1e6c2538891112e182c09f404180322fac1378279000614145f68bb10db100b63c08bec80332fb4001827904de1bac12f80c901762a7c44480191079008e5f68aff0f962ee444a817680332fb43c08bed11ea2a7c324857b0f2e19e434881b504aa02ac42c887f097e2e9c5db8019027619dc4048bf3074205340488899141a2c9c121402191f2036c05a8b5301de144c29340198d9a0b8a001c00317ea17ec5f640038046166c01680210c26097c00c84e10956000c0cd851b07ad006603880190dd601044f480ed0046166c016802101a20e1c2ad404180e20064361402d80e20064282402380e200642828bf28043088c137825f005a000c11d401d803e00740b484df0b090066111827904de097c0108019003e008c2cd829302d209045f6824f11ea1aac3d184a68047097c13a822301ea008405880d701b2138406a838701d201c413786eb17e6017c03580f300aa14740118533151a2fb447a804711262aa402040558162007c00c8185078605ac02a83c30f0a06141d083bf15a62fb41b4892703a21f0202ac241049e01545f6817b17721efa079c01f003a05a426f86948163146c597816480d7233c0b2851b169a2c8202fc0b111ea2fb2010c07100422fcc1b140558d1a1c82020c76f0d8e0c52011cafd15fe14741c886a109310086111826f04be166c1dd80210d12017c381806b08ce0fca010c0d701b2138413c826f05261efc5a6802101ae036427083bb0b360e1c0118aff0fe61e6c5f6402381aa03a403886eb089e008c4bf8b1880470bac2338391031222841eb84710a361fe2010c17904ea03d406b80d9070e2d340798b2080071bac54f80210006035406880cd00460e1c2ad402397ea279c200851080071bac54f800317ea279c01186eb153e000c5fa89e700be01c43818001175a1f5c454886310ca0bbc38e8633073a192a011c4010a21008654f80710dd60d842fb8bf501b2035c1c388a68007000c06c80d7070e156a001c26f17e61bac54f8003065e1ae42cd827900e20f942a587d1075604a44f486610e3a1efc5f9859b0d7209bc13c87d100e21bac3b2807100421d344448bec804305ec5a6878c80072fcc111859b02d603d413a826f04be))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c02b42ef97ea16b41a142e783660ce2021c8f30c9a216436686e70c9e12742a9882700861fac28981fb038d04c6093813107810556374834e8017002c0aa42e3815a186216fcf6f08710b663948f58823b1c9c08e40bf817e39d2084c109074908ce0848232827f04fc5f942d1831e19a20e0c1c117e9040e0568102859b216442b82cc854b02b427941f192760a920e7c49b039d055e3688156830b279c0c241bd866a06f20ccc1f117dd05860cc8160858f21745fa42c3972a196a142c21705090af6190888a8573217c3dc4297814a165a091c3110376048c3a441b7836e2faa08fc479023d019617a8064848b02941f140ef870203ba0f1c5d310390556122815503c5069e4bb829681a700d40d3832901a50a5e3258376811704b4045810684cf099c083427997de0a3c1684277852a1e4a13ac5a50c71021e009808684e323cc2d8424b811e166c1384243849619f4121817484e3086431240398d820a740b4817904ce00e2137c08f0c49073e15c85ab0b9a073a08dc11b024e12a2134cb590599098e5f983af10e1050e176892f028505be175851302dd015602a89ac84bf2fb442288f50a45096635c82538ece2fd2127c7a30e7d054e2cd8152848f273c241415382a60fec25585908337066c5f942438fbe0fa2002ca9f000909065dc87f6847f2e1c3e84097812e107a11dcbef0d9a10ca116c3270ba61422111cbeb011e11ec1488600822b12ac2ea811482c312dc0b0420b97de1b743714115842a04520f8c5d90ebd07065d881bf85ba117a0dec5d90c3d06de2ef838c822b0ecc08a41b588fa119c072419f92e61e420c6cbf3031a01e20cdc47b05b100ce0ba8333006610d2097c12f007300e40834195837e2fba03ec59f00f90636176837c831304b432a415791fe055a0c2c3b713b6108c2168bf282e32fbc177837882b3198c08341578ca22a8c2a4401b803612920aac4450419054e1d58c77058d0546551860e829f0e842cd8824827f0adc43a8178826f13e4592412b80062a8a092c01700222fd42588262823f0a5c2e2851903290476202840b0d7a3d5a086c215042e0de2081caa312821fec4d640f596b21de2074c109060d039e0fd882681ab273c34b40b18dc220440bb406f97e606c431d406b97ea0eec37a4065803e006c074405f842e216c141404788f6017a014c5d9041d009e38385e680332a0c1b6400996a61ab2002c8ff0415000e2ad800517ea000c13c826f0dd6002425584b5096e1044381838917d623e41c980f50032011c5f6401997da14745fa87a3004204a43fa83ab17e604fc03281530f0205ea004c00517ea09e413786eb0012006406480d5078a2fac5f684bd11f21e8c02381290726147401040198dd600645f981a512e500865a68af2803309bc13c80050d6a166c5fa400984de09e400286eb005203b45f54005800a03245f580d50dd623e41c980030ca22d4c3a18381001202c4212810311aa194449d8313004e05ea004c00501aa1bac47c865107022d4c03780c917d60e4c004801907fa1acc3cf879907a50066073800516a60c9c0648beb01aa1bac47c86510e861d4c1c0853d05be01bc001827904ea1d1c01085cf02a605640aa8019170a2e045f9860b00d62c940c08bed12ee16ca00cc0e7000a1d1c5698019161e1ac2073c06f000a035447c80c917d6000c375853905be19445a983d712ee1d0c1c08b2705de109c38486ff0162002409587e50f4e045c0bb8181027a1c0c2e7888302ae12c403540b1964e2cac189406f80062502013c799168e20d441340058006009c431814f004e218c432800517d600a405d88f90dd60bbc324874307021964431886516de16a45ac87fb05f603e41a3405f970a0432013c00517d602ec47c800304ea1bac5a6866d00ea1214364893b0c26223431b811d01de06ec3b38bf303e612b40378772800b19b412f86eb04de09d4001811f0c1a2fb42b588f910b60e4c0588bf3000a05ac433812507061c740738a6a800b1cf428981c30086009c5f6805f000a0adc09b8bed10b6251c0a8876713e6179c5f688f9014a1e743e684b9025217b209bca6b12e5039e0b5885b02a227cc3ff81370e2a29bc07382cb0f3a0ea209bc3831095047e5f686eb0ad6144c479885b019a03440588bf3000609d4137825f175e1e8c5ac811f030a0f6438d8699094210440c4818d026d047e4a0893b0f462ebc479885b023e05c40bd41899282193c4cb836f14d629bc1968767004e0fc20b8c64716b21e8c2b588f310b6219c07189730b3a209c38a836f107e06dc196858482db0ecc3db414f814e053c3bd416581820e24136814d85d2155a09fc3a10b362b4c5f98b0f034904ee5a581ee81db2fd436c80ed0b5a2fcc25e8a83076e29c209cc8c90ee904ae26087e508e904963bf86a5061d04164ee830a81e7177430d40eb90b611d2058c9db0de101960d28a8312fa06cc538400381622fd45f6800300ca03ac06880cd09c21db2075c6eb024a0414476816d01e62fb40b887450d3e03aa092c003169a170457b4105824a000c3758b4d037a04ac5f5855f14de2fb40588bf5024a04ac5f580f50006019413c826f0dd61db43fe87a3066212cc2588411020904ae00180290eda2fb207ac3b7076603d2092c00301622fd403280d901ae13843b68bec80db147441940038162) (ReplayFast.packedGroup 6 0x2fb40018bf5170e1d8a089c4b5096e047a037c9cf0341000e001806f17da168c38e84d08007044c0018bef0baa1a3a089cbed00de044c2d1897b12fa1c7427387870f75047e10d8bee822701bc0018bef1546044c06486ed0349044e0018bef031e09e2037c97317e60ecc0018bef038a0a540c7811f007e044c5c3806f17de2fcc1d98295031e17542b082c30a362c6a037c19f0b061594339828b05860acc28b81b100de12b40e5419f800607145f78bed0dca044c5c38bf308f6063c1b9819f01821bb434781650c6e143c0c080170346075c0fd86570622103c2488aa30c960abc0f8867083970bb4163419f97e60ecc5f78295031e09f42b382250585044e11b8bf300062fbc0e283b3031e0a5408985d50aba0b0c28d8b1a822708dc0018bef022603140608387033d044e0018bf307662fbc0e2818f052a2fb40df847b007e047c1b9828d06e209f415d82b3042e087c11085630ae2148c161851b0a2e072c0d8806f172a0f7c176833f058a1be433781eb0ca62a8c5a58741065a044a0cfcbf30b362fcc1d9800317de07140c782950586146c0cf41138376044a11bcbf30b36000c5f782370baa2fcc0e2818f07660a54161851b163508de0018bef00e22fca112c51b0395086e1c4822483972fcc1d98bef031e0a541618517007e047c1468371056601bc0d882ed095a072a10ccaa30da20f6a103ca9f0f5d078654f89cf108d06865dc81a0838b2cbc5a58973164906fe4818aa5061506de4788903180106be23785fd08c1068e5f781a3043e19ca0d0c94515361a8a0b0c6ef0cee1c7208ecf49081a10fc08e415d8cbe11020a1c23d17e504e61d08b850485048e05482e2822718f416c410d801e1902085c00d0dad042636d8108820706fc5fa40d3865e2fca058c0ab020502161388bee80ff08640b0404b92ee0a5a019c6e911ea083a001c009000600cc2558bf509da06bc02582950066002400184ab17ea21440d482c10a1a1d9c28982370585016e23d87e280972fac46480090dd2000c01984ab17ea21443ff4033806613b45f6823f0006002401985810aca06bc0d4804b052a2fb43f085130585012e5f68beb11921dd4019cbed00b606bc00486e90352000c5fa8c77021a12d425b88f500960e2431b81fb092202140d780090a261f540b581a9052a018401f8003096a12dc1c488f50dd231dc27b831f057a1c14268825f02fe0f2c110807f04361c74168872d169a2a8c0e280331016138a042caa3010a25cc5a582390ce20aba042c04f0435012e5f588f5108a081a019c00300122e645f983b3193a0e840d784b5096e0e240e286e9035231dc086803304be003411081e1050e086c17e80850376048c2038aa502ba07ac31d8b350d95000e00189730a062d4a003caa30161000e0d080090a1e2a8c0d781a90a262d2c001885112e61ba45f6823f062e23d45d7810d17e616e40b682af135a24ec338800717da04e2003c34717d5000e5fa8301034200242878bed0a4223d44228973154606bc0868b4b135a250449d89b10dd2034c00380d307ca06840048973035e06a45fa810d0a1e144c5a58003154626c4153898513160cd2001cbed1546000c12e821f044209b40258674800f03dc25e81290aa21afc33881110226042c3e4874b000e2fac352855f1052057a069cbed11ea21140d080090a1e25cc55181af17ea04345a589ad127626c437481b717da23d40d080090a1e25cc55181af021a2d2c4d689411276251c37484d101ca034c10f822104da0ccc27e858d0161034e5f98b990646050c37d80d3067106de25e81290aa21afc338811102161f240db4347852a1f242b382c2834300240d785d517ea0d1c5f6404f809e068216ac3e508d60b521a3c3fb047d0ce655186e917da23d433882af12e5043619c810c86472fb45f5867486030f141d9888d17e50aa67a4880d05510b663b9842082bb13140ae8748858f0c040e540d3852a063c069852d06460e6a161cbf3007e18ba154c7bd087e0b62086cbed021a2fd45c38824847f2fd45d782c6838b2a1c161410d821a07120a2c14517d507160e2864b09fe2fb42d1882c838b190c5f68845047e2fac01f86e904be23d402d848b05522d2c4b98239106e05ec0e281fb092108fe5f986e917d600fc23d8bed04be211447a851d05520ecc11f804105da0cba003c8c111d2221c003431b8d3e0c6a116c19304590ce640c8bec866b2bfc37c42d99e7a0b6216fc1930c290b6616c82de86670c9c23384dc866309b428441af97de1ba40d7432f811e100a196cb4b0af10a9605482a4865710746368422865305dc3dc4321862223d413d43159282029c05580ad16b20c545f782cb0d5e2fb45d787a30c5a2b0457b4315862a0ca44938320865304545f94321814e02ac05686ae862b25045ac8bed05e72ebc179431388ce1392187c9df13b612f2186c3b50fdd0c2e5a4878284ef09dc5f5423f874208fa077c65101de176a0fbc1930a2607da116c51304590b7e3de82df0d7a3d4a183c6e90e6d0af615e8174821325f43b540e9821219ac24087b301d10c0e07e81070d9e1d541a942fd87422e1c1d541bf975e06fa030c63700c218d217ac037038e137c218843703f10816326820507ca10f419c8beb0a26208401f81c502d210ec044802a8087010c1d64153876616b4315815280af)) (q (ReplayFast.packedGroup 6 0x134131804880a70b5c07286c90e5a2a2c53e87670b1601240bc81b7027e0bb41828173099a025c1d087e90081013e0218bed0f6a2fca025cbed01e901165fa8baf17d62d2c4b98243034e0fd4165804508be150c3cd88730431012628f81f7003a2d2c0bc81830aa9002e0e2800a808b2fd45d7810303960f72013cbf509fe11da005c51f03a6010c04681f7003a2fb4013807b00c602c404c8e691b2a38740748e7d0afe400c5f687a300862fd45d7808d03a6009c031834b1602007404f824d0342251c80982b10a3e06a403d8f8903d63f140298233017e11140fb82b7051e0d147ce8beb1d56083400582db046a011402f82850ba2172402484430c4e157c17583190fb20e8c025404597da1e8c0218bf5175e02340e9802700c60d2c58081a1128e147c0d4807b009e00740fb82b7051e144c15683a1008a08442cf830d0c420ba444e813f044e0c641ab81c2808b400c28f808d004e07ac7e283451f3a010c04c81d3035201ec7c48e691b2a08cc05f8e1d01d21114755800b05b608d41068e7d0afe2fb43d18bf5175e018c1a58b01003a027c12681a1128e404c0fb82b7051e1cc42e885c900920114313804b05d6026a058c04317ea06844a38baf056e2d645f586dd0c52216c02284a10846048c1f889751009026e1d1831880c70f8428f8699050d009e5f687a300862fd45d7808d03a62d645f5853f0ca21b4455188ff0d4a02c40eb806315ee24ec10c809b0a3e05cc34c8beb0a7e06ec47f804317ea02940be8175077a009a04dc17700862fd416e813c8093147c04681eb1f8a0d145ac8f4900863e747558209055209e41188049030e3e9426785b51e6a2cb426a4099808609c45f6408d80862fcc03dc72317d901b604c818480a7240415a4049845e400c1ba80f080872fac2b9805317e6147c02485d503a60fec63b82ef068604a45f6824f1282010a029c51f009217545f58bed0416074c28f80490baa064c5f685d317de23d428f851317d61b743d18b4d021a14ec4ec86cd0c92042407381c680932fac2b980490c25012e5f9862701c211cc43840498a3e01ec0e98bed00922fcc0e8859b0f462d6402582ff0d6a21dc25a84b712821b14021c51f03262d643d1851f17d6010c34d404b8a3e163c47987a317d61b7428981f717e60ecc2cd885b0c52151c1c583f1044a0adc17c873f128e0cac4b98804809303cc5f680ed062e2fac36e81d3150601ec28f897316961a2c07b82390092166c0e886b5013e12d425b8501011a05ec18980e3070a037454a8a0513fa127459288c50ede1134305404983a6147c076861317da0c5c5f5868b0dba25cc03d8a83100a2d2c079804b09e20234024815717d9012628f81930a2603dc2aa806d0252251c26383ab0c7e012404d859905ea0e1a025c1d301da147c5a58bed062e2fac34580f701e6200425e812900a6012c0ab855480a72d2c4b98beb0dba13fc28f86cd00a60414116811f0f721f4c55f8b24819f1b3410d8176811b147c2788501096e12d40c98513062e2fac34584fb01ee1b7427f8a8300961b34029810503220a7c0e784d9019e0e1c231866502fe07e4048810b011a077208fcbeb150605dc0d9818c820b2d2c4b98beb0dba2a0c07180dd05ce2a543d0813681e701ec0e980ed17d61b74541814701c903b603d858f0a3d03764b98aa1034901ee03d8b4b12e6047a03dcbed02a201ec0df80ed0a3e12ac5f586d1154625cc5a58239031e04a45d282ff17e62a0c27f819712e62a8c368810510561e0417d8b2502ee03745938b2b01e5065e2958a6e81db25cc0cb407b82a22fb40cf8beb0d6a166c5f98a8316962a8c36880ed031e04a4187807a831f08fc0f7855511ea063a0cfc973032f147c28981f717d61b441bd81f506aa2fcc1c5819682a32fb40cf410d8dbe0e12013c6d112e61b24072807502a227c4013408d82d60722040c08d00ba0fa4315405397de23a4462849e809b14d41828bf308ce0ebc0298263091a0134024808d085a020426684db076204320f0cb4d0eb907460948baf05fd065e2cd81b510e204fa066cbef0442033413d40e781ce206a03bc07702f104760d4811c821b04340ba411997de07442f480a5015a08ea021c0a517de029c02140db8baa04645f740b38166036c0f04081878e084c040411d847a2fba086c017032e0432068c60501a1044e63b811282171b34194403380662fba007c00f0215002e106800b023905060a08bf281a3124c24a404f81a2013a143c28702e712bc0b98211100d0a1e208804f02e909f63cd8bb915fe2d2c2e3415782ae2faa13ccf9d068a1622091c2ad08be048c165427197ea2e1c3b1425f8da60c8212ecb4b0eb5027e57f809e84871e1415c41b795f22bec0db8062846f0a245f7418f97de063c11b8279062216ba11fc74f0945014e0c7831d00a603642de423d90b610ca11bc6d517dd08961d9813e83930a8446781c8843f08543ed4141828205ea10dc1b307a90636342818c83f71e642c341f197da03d208cc5d311e6116c54d86dd0dce215c53786830cf2046438a849c83d70ebc2ec833283af2d6447f8baf03dd074e5f680f48397132c4a08ac115ed07165a9897303632cbc59241a397de0a3c0e941a196b20bca0cfc7a316b2194447f881a82bb279c361411f965e2c92078d027200e40540ae80f08007) (ReplayFast.packedGroup 6 0x3845f640278016010c5fa89e717da2a7c4a2810f0482009c5f98467075e10bc39a85590381010e0078076806b2e145d78042805f2fb4109821117e6023c0d4829108f609b41f4859f071202e40178223006a194c55186d1020e1d5430d405b80b62fca03ec651033a132413f821717da172c5d783cc80f72fcc12b819a80e72fb43d188ff0d3e129a037c21517ea085c22f8baf17d901ae4f38bf480b32fd442d80cb02da1d82020cbf30b360ecc1f6402381820062006c00d002a205a00ec6ed0dd20d3200cc0090baa010401c81d317da006425a84b70d8900664b985d51696003c005802317d61b444a28a9b003229cc5f983e50b3601c408a83b300f60072022c97316a6140a01cc1c500060a4410a804101760024022859b011e092c19b803f0a2611ec1368073031200e2022c009008218445f6858f033a0a440078bf3104202d40b5826d09fe2d6416682a504d2028c4ee8204808301043288009008a0a4410a85d5033a25cc035807d0be1010602c8041001e002403780a5014e04545f989db0fd901be00485d5001e2a8c022821517da010402c806f10c2216c42f87fb0ef60a02037cbed175e04545f989db170a2dfa02cc045052208540208aa30012175418a806f03522fb45d7808100b201f432582dd012d01665f68041175e01645a58554812f17bc08d877e81030c4447a867280df002402282150baa19445ac806f00d6071404081fb0c6d020600485d5008a0854148865100de01ac03e805902f62d6411c8bec80fb2a8c43783810dda0d32037c19d0011016602c80f517d901ae18888f90ce501660228215001217545f680550c8a2a8c30d8111154625cc15740558dda1ba414040458082003c5f5815d00150106004804517e6015402c85d5042a01ac0078041050101ae0078beb0a0a002a02cc00f008a22345f9405581ea2fb2022c1d30162166c10a80090352003c55185d512e6015404782910f8a01142ea800f018a1bb435d8716808b0a0413f824910aa1ba45f6825908f601141d580d3025204ec0124055801e25cc55185d517d6002c1d98683048a011433c877d17d900961f6802500b2180a021c85b16fd003e0078b5312e62c6201bc1310085003e00780f517d9003e1e283270c26175c02a80c908ca2fb414882150f120acc15581a9032a00dc23782a3007e003c03e8097070e09d2031c03f077e099428a81b880ab074c03580af042a002c2eb80810a3e06a45f585d7042a1b4403580af00c60f4406b8973001600dc02a84ab17da2a9c5dc8321013e01bc05985ce81032fcc149821f065a2054100406b80162a7c5f585d70da2018c00a801312e6035439c8bf280c70f1400580e30a3e06a42eb8215015e0c9c4b9806b0a3e14bc07380630bae0854057851f0a5212d425b873880c702042eb82150a3e06a45f586d101c6002c01b818b165e1d6407280d9070e182418483f70542018a035c055096a12dc1c38703001e03a42cd846700d6104c23040e98a3e06a45f585d70da20d04072405597d6002c4a289cf15062a7c29484bd0c122d2c040812900aa056c28e879915ed039e28f81a9001e0e1c116406380c60a0a072c00b139e2fac54182d307ee2fb4059814081c702bc28f8215064e175c5f983bb0b36119c035871701b21184209800a815f02bc5f989db006e002c5f686ab175a147c0d4821517d6175c4a28aa71472038c13982e104be08fa071c27d001502be05780370a3e2fb40058beb022a1124409825c815f1b445f54037828e074a007c0d90ba60a3c0078037073207541d34081815e0202070cbf5175e14c2065c0cb17e903765a6871d0361032e5d780ea817f2fd442d8baf13b6117a05ac51309ad02c60018064813b0a84148849e813702ec0c4407d802a23d403e409980060844137409185ae25845f982490dd21d9c16a814280630cf40d5803080570a7401f851309ae187401581c680fb0a44006807d0106024204bcbff03f2145c0e3409183760c0a046c3fb099102165f9846b01a501de03b8beb010a2fb203bc51f08da01da040cbf30016273c5f58a83016a032c0a0407783a62fac03b800b02322fb203dc00b13ce2eb45f98beb059e1aa40488a39085e0fb203bc07b17de2fcc03683bb08ce147c1938beb17da082c0c8807680f72fbc036800b17d62fb447a825c80ef01945f9859b0102147c28981f705321b941c5807680db1b745f540658dee002a031c311040e2fb202fc03f02dd014e3d28358809f273c12a404d813a207c0f681e680971b4403a870d01c901064b98040805709b4015400380062fb407a4049954617e2022cbf50b3608543e8404397da23fc18d40418dda214a00ec00b0a3e0c5408782bf0405002e5f5800b17de010c5fa8bed10b61bca005c1c500862fd45f68baf0082011428f81eb001607c403181f7003a1e8c1a58b0100ca01240bc8497128e26644d1806d020101265a58aec808b010c5f9872317d901060218bed008a2fac5f680430016013c02587b50a3e07dc00e828f0092176417882b70a3e144c5518beb0da2010c5fa831f12e606d407286c90e5a2a2c53e87670b1606dc09f82ed074201041ee864b0ed50126025801d009e147c0fb82b7051e144c5f58bed00161b44551823f00861ed45fa8baf063e143c4b981b50a16014c00e804317ea2ebc28f800b063e))) (q (q (ReplayFast.packedGroup 6 0x22245f64029953e0a743748089007e2fcc23d8bed111223d43558145012e04ac014402b8f461682014c22b0e161d12004c51f000e2d2c19b8973106e0024005805900522a8c44684bb1076012412980350012002c4b98613169620dc0148007111a12ec1298bf310760a7401f831f0a0e00ac30e81f707e2053c5f64035806a0b7c042803d00f2194449d839e806b184c01f8b4b12e620dc4388bf3011e0a7430e802d007100a6004800b066e184c02f8b4b12e620dc01f8059005202fc5f6402997e600d4047825310e2017414e803f064a141c30e80b5005101760a6805c80bf0a740b3865c80bb023c14e802902d2017c30387ad17d900d60708bec801325cc01a8007001100b62c9870d01f500ae4b98b5302a9006e0168b4b12e6140c5f9802f0dca2c642cd808f08f601ec5f683b30036052402e821d005500b60e98bed12e62d2c58c8503000e2fcc420800b0cc207dc5f5868b005a166c14c838b07e100ae2a2802a80bb2fcc14e808f0c2e01740bc81f701e9024600f800a811b2a14237804e810f00fc14e8bf300f6023c23d824b02b1012605380ab015a0122021c01f0e220a6c37e8458803f010c5f58a83048d006e00f801a80f7004400b807a801b004c0068bee80bb01745f94085833a0022038c29101350186148806080a308540284025804a01c2032c215004a1c4a001c00300c90006012800081072ebc5fa407d82ba2fd203cc17117e9011e0238bf480ef0094092406d804a03da031c10f17e9017e4218bf480b31f3c5fa405583ca2fd2028c0250e5d013601286b480930fe45fa404185ba2fd201ac1ff17e900ce4f98bf48063276c5fa400f804a114a000cbf5001e00045f74025804a19b2014c66304cd0096014802517e62fb44ed8034804b00c45f6802910b600945f5800b008601b4049830713ce2a7c4448a710e020582012c1d30162023c019859b17da00a447a885b0082047404e847b076605242238049082e083c1c7861702560092024c1f700bd0106374802880672e144ed8bed0052216c5d78b7e805300a40208aa28053074c5f782150066002c1fd80290b3606a402480990ee10126019800b00520ecc0cd402997de2fcc4ed803300162fb45d78029170a090c5bf886101b901064ed83fb03a62fbc10a80330016003c02a8bed175e29ac3998b8516fd00ce5f7800f13ce08541fd81a30dda1b22018c0410162163c019803117da02dc028824b062e2fca020cbeb0016010c0ae40338062074c1fd84b50a1d00c60188bef17da216c019403183a61844158803100320f845f9403d91f203ba01cc8f900e900c600783fb17d6074c34e801903520332017c00300c900a610a83fb082a0a44014831107f60854046819d0b86144c01f80c5018202d431b8061066200e41c485e3169a0f2403d813913b6018c03c82ed05d2037c026402980520ac40e94029801e00bc018800300522fcc047825b10f6003c2cd826b01220ecc01e889c805f00a4135802e80632fac0ae800a805f2fcc40181bb010e0062014c9db006a2fb2013c6ed0dd21b441118bee800f00045f78027033a066410882130676003c5fa8bed0bb203240ed842b0be6096452f8a6513b60e845f9846b037a1504017807c8003001c00080ff17d9001e003802911f21ba402c800f008201240188b530ca22a8c47c86e9079e1c3c3fd8133041d010603b804110b62fb2020c083096e01dc10b85d300b2001c36c8b4d0081020e03b80270106030c063856900b2001c2e98387042e210c0928b4d0081020e01385d300b206ec1e2848d109206ba03bc00f06f1010647c83c503be2fb409486930f461682018c6a517d900a6013802903c62fd2014c031005202fc5f6403183c6009a014c027064e2fcc23580290ba60eec2a0402980022fb45d78530800300a4000885b17d900065fa802703c60002014c0010062009c0008a6704b20c9c4ed8bf308d6150401488f317d900c60188bf4800329945338a5f000e009c47c80010082276c1bc8bf3037a2d4c0a5404180022fd400783788003000442b8bec8003009c02c811710862fd400185d3042e0c9c000800711f219245f68b4d03b100060bb81b300022fcc235824b0f62023c020856907fe21e202cc803091e009c05e805917ea0c9c5f688f310b62ebc22f80bf14ce2fcc014887880b3009c19385d307ce200a018c0270ba60c9c1f34007864e01645fa8077004e0a7400380830186212405b8bed037623d4237803f0605001e013846f000e23d45f6400797da0164236803109fe2fd42e9802700ee150455186e9000e009c1a480a9014a00c427f829d032602140854007800e0164236803109fe1ba45fa85d300ee009c32986450c9613d4067838703be2d2c0948554800f186c003886f014605f41c381df169604a42aa80f902bd025e083875501f902160b5863480632fcc0588027011e01645fa846b008210a403b859b02922fb412580850ba61ba447a809702d205e4018813507fe101c04f845d010e0cea04fc02717ea02c412585d30bca0ba42b4409797ea009c0588bf30b361b0420b4031818e00c202ccbed00b2003c42d803280b3027c013809717e611ac03b851304c62fcc047885b175e128402c814903e60a740c9838b0d0d027e013809717e6023c42d803301920e3c13b409793b600d203bc259078a) (ReplayFast.packedGroup 4 0x440068a9f17da1e8c35588ff000a2ee425380130a3e2fbc2ea82150dda068a009c2070a6e147401040058a3e175410a8011001a01b403b83cb0ca206b400e80048023011428f858f003602440e9851f001a02e405b805f002205d2007c00d003e2fcc2cd8beb0a3e2fb42b685a701b60ecc10b84ab001d003600a8bef0a3e175410a800b033a1fc4395800d004603141888113004a01341d08017002a147c5f785d5033a1cac00587f1018a098403f81e9022608545a68013002a2fbc28f85d5033a002c3f880c504c2059c1488634802f01b4028812917da0c7c289803f0a1e2d3400b8bed03c21e8c5f981b30302168404a82ed006d005e0158bed0f4601cc090812701a10056000888d00350006000851e8027005c009829d0a2600fc2a281cd100e20c4029401180220c9400387c3048d004625a8325002e004400a82a300ce01a400c852f005208545f68217086500a6014818b17de0a442ea8051035201945f68331046e19cc2ca80810d5600741ae835f06a20d6c050822900ae12241ca4029803214bc17284b5064a07dc440851306fe00fc11681690baa05e45f789cf0dd200b42a68029011a0d9a00cc01500322fbc00386e903f900b63748089025a002401780870a0a02343404029853a09440448397007e00a4046804f005a)) (q (ReplayFast.packedGroup 3 0x140058bf30a3e023c148847b00be00fc0b280fd012e1b4403a400d801e2fb400b80dc8013001405d8bf308f6023c28f8291033a00fc09780610116016a000cbef001221040004009801200645f94009801a2fb2000c0010011007600080828037000402340198002058a00bc00100a9005600087b480270004129401180021162007c0010065003600082c880170004018400597da00040058a9f00d6010c4a28bf3048210bc000800b00c62514021806b05362fac22f845900fa01041d085eb0831000628f800117e62fb4008800d001e15f42d3807b004e054a000c001111a000400680050a0a2faa002cbef0522) (q (ReplayFast.packedGroup 2 0x1c28f4003800a002c004800100060a440068bf3011e003c0378616801f00245f6801d07420042006c01517d9002e005801517d9002e0028bf308f6000404780bb00120a445f6801d001600ec175801b0021002e002800117e611ec01f80708013003c005800100260034004400f800200345f688ff0f56) (ReplayFast.packedGroup 0 0xa001c5f6801517e6000c47f80090002134c02582f6800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a408008000000084008000000000000010008020000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a408008000000084008000000000000010008020000060200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a408008000000084008000000000000010008020000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 87, 100, 159, 170, 175, 207, 219, 226, 229, 231, 235, 250] 0x40008a408008000000084008000000000000010008020000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
