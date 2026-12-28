import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2784b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2bc5588f)) (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b3)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1622bc568a9)) (.fork (leaf 0xaa14c22815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822e45b839)) (.fork (leaf 0x1c619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762d459833)) (.fork (leaf 0xf21642a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x15626c45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de2fc5782f)) (.fork (leaf 0xba1642a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc5388f)) (.fork (leaf 0xe214427811) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee19c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ba1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5602c)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15e29c4782f)) (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744a88d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2bb)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe214427849) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x10e1d9)) (.fork (leaf 0xf21dc39837) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x16a2cc52835)) (.fork (leaf 0xba1542681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1622bc56831)) (.fork (leaf 0xba1642a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x2022043c871) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f22e45b839)) (.fork (leaf 0xe619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1578fe)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762dc59893)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de2fc588af)) (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfe17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b454831)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846e8d1)) (.fork (leaf 0x18624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac3184b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6b056)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xde13c2580f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1a214426811) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x130830))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642a819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x107131) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10315d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822c4568a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xea1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xde17c2780f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762d459893)) (.fork (leaf 0xf21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19e3346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de2fc5788f)) (.fork (leaf 0x103153) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10e1d1)) (.fork (leaf 0xee1d439853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xc214427811) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce18c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x87)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18c7112ae)) (leaf 0x17a2b44682d)) (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762dc59833)) (.fork (leaf 0x109159) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39462865)) (.fork (leaf 0x13a2344580d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1da1c43684d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de2c45788f)) (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0x10aa13) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c456831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10d1c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x19e17c2784b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639471863)) (.fork (leaf 0x15226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b5)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa15429845) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb215429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1a21c42884f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219431825) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x19e17c27847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de2bc5382f)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2bd)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21dc33837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1622bc54831)) (.fork (leaf 0xba1642a815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18bf102ae)) (leaf 0x15a2944682d)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x108159) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba15429815) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2c45782f)) (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x13e26c4781f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c434851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2b9)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc214427849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa15429815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x1da2c45688d)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762dc598a3)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215429815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x19631461883)) (.fork (leaf 0xf21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2c45788f)) (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea2d452835)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x14624c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x17a2b45582d)) (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4782f)) (.fork (leaf 0x108153) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x63e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a21842884f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18ff1862e)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e62dc598a3)) (.fork (leaf 0x10c159) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2744681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc6b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbae5b888251862208a174cb3916822e1a172c51517da145a170c2ff16e906160c28b7685bf0bec5ba42db91421c6c36842d994c628ea169cadd0fd22bbc4c58ac485a310645f78414859f264c56242cd96e61bec5bc42cb96ea0d1c18242c9860a2dd2056cb7316f21bec05642b796e21a9456e8824856b0ec41d681988567144428c80a30a8a0672150c3b5054105f6500817d140d0ac65b98b43118d0abe0d288930f6a1eba156c87510f60a8a155cb750622091418042a9860a2f7c17f42a794ba29945c342a596922dca151ca11054506160c289e9054728540cf42a18766066214fc133026a067214ecb7316862de20c2cb7713ca06144f4429b8892111c0cc4299897628da14bc41d0846067214ad01f205d08c61188e78852708c473b4291846239d2147c2311ce50a361188e7083bb07746c7428b83ba3632144c1dd1b150a1e0ee8d88850b07746c341f583ea3602141c1f51afd0a060fa8d7c84ff07d46bd427183ea35e20fbc1f71ac509be0fb8d6084d307dc6af426583ee3572130c1f71ab509760058d5284af084467e4255842233ea129c21119f109461088cf6849f07bc66d41f983f2332a126c1f9199107fe0ff8cbc843307fc65d41e9995a08640f48c9e847f086464d423d96da25ea0c8cb6b032102b65b580ac813b2d9c04e423b9466313c51b423994c628c211bc85f182e217211ac8610f7a20aa119c12916dd08c673680011cdd08be046808284532a24545819a84472dc4416882b13661a9c1ef403387c200cc1f4421596e220ac60788288403334c66a809b8dca026c5bb41f79aae06946ac41f59aea35dc0f6c7cf16e5079e6b28bc11acd078e6c88d93037706ec3f58b7083bb360c0d48d8481b7036c5ba410f9a8635045dc8d16820f34ac0838d2c8017002c69e8d2b1a5a076c005820b042234f40878ced19fa343c005821103de34f40878d3f1a46349468b8d0b19f6088c67541db9a022edc681410f9a5a34ac6718bad19c9002e114810f042233fc1058cf1040233840fc8cd103c607740f381ed03ea076c005902d20563182005c00b18dd076e0ed8c7c83eb07d464341ed83da32520f3c1e7194907760ee8cb483c707dc661410f8422082c0f781f903fe344c68a8d011a0633f46768cef19c6339466e8ccb197a043c0f481e3193a327c64c8c8d022a322a087ccad194e32a408782148453084410581ef1a4e34a468b82211a1e33f4677822399b6334c5d38cd48443345c6808bb31a05086610c8c890342322a10cc1e3191908563bb8b6e842333cc0d38cf4841707bc1008cde83df082c10881ef03d2078c6578cb11952327464f8c99191a044c645421183fe32fa105c1f91999080610081ff03ee3302100c1f9199d07fe65b8003197107e666281a3198d07de0ee81ef196507760f381dd1945079e0f681e7192507b60fa81ed190907d60fa81f7205640a462f41f7801631b20fac1db18f507be0ee81e9194107760f381dd1921079e0f681e7190507b60f681ef2052409c62e41ef801631aa0f6c1db18f107a60ee81e3191d07760f381dd1901079e0f381e9204e409462d41e9801631a20f3c1db18ed078e0ee8c7f03c6079c811902118ad079e0058c6483c7076c63941dd83ba078c812902318b1078e0058c6683bb31d40edcb6b18e1002e5b38c6280130024606800a83b30024605800a83930024604800a83630024603800a835f00245fd800a800f00245f3800a800b00145cb8006835300145ca8006834f00145c98006800700145c88006800300045c78002834b00045c68002834700045c58002834300045c48002833f2db45b48b82833b2dac5b38b8083372da45b68b7e83332d9c5b58b7c832f2d5c005419596a2002a0c7cb4f0015063657a800a83172bc4005418794f2002a0c2c985000d06064c1800682fb2604003416192b2000a0afc7df000d05763ee800682b71f6c00341598fb2001a0abc7d7000d05563ea8006827b1f4c003413b8f56000a098c709000d048e383800682431bfc003411f8dfa001a08ec6c3000d045e35e8006822b1a2c00141138d12000a088c0070d0e0012084c0070d0a0012082c0070d06001207bc0070d02001207ac0070cfe0012078c0070cfa0012076c0030cf60002075c0030cf20002074c0030cee0002073c0030cea0002072c0030ce60002071c0030ce20002070c0090cde002a06fc65d001103763208008818b18fc00440c38c7a0022060c3a9000902fe1d38004817b0e9400240bb8742001205cc375000102de1b98000816b0dbc00040b386d60002054c35d0011029e0d38004814b068c00240a383420012042c19f000902060ce800480ff066c002407d832a001203dc15b000101e6062800480ef030c002407381820012038c0bf000901be05e800480db02ec002406b81720012034c0b70009019e05a800480cb02cc002406380fa0002030c07b0001015e03c8000809f01dc000403f80e2001201cc06f000900ce0368004806301ac002402f80d20012016c067000900ae0328004805300cc000402780620002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12ac7aa44bb94962dda199c33309762dba29fc30f02ee09e2296cb7503720882041c1a30116020a295c5bd158d10165b8886508090dde5b88ad70f8a20aa172c54705c90d56000837d09a60dda0b1c1a5037e06240b1400980122d72197c1a306450b6e0d182da846b0cbc5b7412f846a2dc201cc24f06a900ae5b78039005604ba294ca33185228ea180cb7506ce2f3c18045278bfa2f7c2fb417d82fa2de2063c1a7018d14764678b728a0b232c5b94503919a2dca280c8c916e513fe003895489ef20b45b8447b88f62dda27ac00112bd06c60d88af683b3076432c44f3834e1c32277c9eb16ed139e5018b7889c3282c5bc44db93ce2dda0c8c1ed032102ae1668b6b015513660008376899b27a45bb44cb834a058a23cc47916ed11f623e8b7688ff11fc5bb448389062dda0d7c1af099913260d487e0898f068c04144c5834200d21d5c0050755130e0d885c8840b08145b84075800601d20fdc1fb16e1080e1018b70898306943d74369800e0da225fc82916e112d64158b70896720945b844b183b22d6224eca0716f1125e5008b78890300245ae4127824e2dba092c12516dd11d61808b7486070c0c5ba42a985522dd2239c78716dd11c60d186d088df1e2c5b7445f8f022dba134c0090cc5094e2a5854f170907fe5b887e915ba20a2067c269019e352c0878d411a8635343cb8b6f1a5a34c468d81ff1a02036c68141db9a021ccc68140cf88be094c6968d2b03b6094c695845f019e07fc68e8d0504a2102c100824d043210dc11f8c97173632620edcd171a36076c0ff40cf9a02033c681446d9e5e0de479841fd83fa2dc2235c3b707720662234ca31189628da04ec09b013911966e288691b8d04ae0958b6e88c7288c5128b86886f10dc655425384a634d2213c4271fe511862138ff088bf094c69b42018402335a205c40b19cd11767e685bd1f9d09ee13b8bc304f511662dc85ad17090f2e0ba8458878b0f2c14b83c502ea143c22cc0a704f1115676e84251dbd113e70a88dd1c2d11367978a171e61112e70a88e11c2d1116438822d033e110e002819c887f394c1278e50887b231c5b9443b87d22e641f24439870e11ea21ac3870c4214421a6ca13141e2e1a17ec3830a8a1452158c3870c1a144212ecb730dee0ac212ac7ef0fee066a127cb75069a2dcc4a68b6e84432dd418b836684232dd418b82fd0417096c12c819883ef1bdc3c041f583720d9a0f7c48f142e2dda0f3c4d70b1a14420eec1a10d29041e40187fb0335040e76e84351dbd002e0f3843903ba07d40fc8d7303ee0954127800b03de082c1088d531a82355468082210206340c6a1873919a9040e66d8cef020e340c6808d431a82338c67281030ede2dba083ccfd19d633ec6888d23020e34e2127c24f1a1609740878d1e84ab097408782551a4634ec0058d548873078c6ce41e79b6236bc21c8d9f03ce368221cc1f91ade0a0c145826f83c6366a0fcc26f0872094c69d81f904aa349221ccd5104a634d46958d2d1a9e350c5dd8d4084a707e46908d1f044207fe0f48d0683f307a41278d0c83d3094c21c843b03f207fc21b81e88877080466c4439881633a221bc43716de32a435c8ca6886f329c02f8ca88867397c0038e60885f3a640028e9a885b3a9c4d38ea887173d841c58f5e88533f0c2d18fc4884f3fbc3088fec881f403c0ec901084af405c004901884ab093c68882570816082c676424f84aa103c100824e881f102c67541e383c62dd2206ce8d072a3a2a163ce15058e385a205cce3059a3392203cd411a861e8c3d0819e880b1a844164403958e3144561440193d62dda1fdc445087606721fccac318722b221fac297033a014c16843f394fe2a040cd43f1904e2dc20ddc1bb16e904865b78785024202fe3c8819e80670fa401985190a2202fc051819c87df0a7c0ce804102010f6e2c784d90a210f662a2854703390f5e06880d303310f5627884ef03310f4e20b841b173e0ccc5b743c9938e27240cf43c7800a037406283aa87872ddc4f48c4713d504865b7878502421e021d9c9e516ed0ea630684d70bfd0e9e56a899115850e9613a8ba304f10b960b982e48747151c0b9851687432dd41a381ad05510e7e29e8bc70a6d0e763d287a7170d0e6e4c7819a8733263c51943978e2a28f21c9c71b14650e3647188df170d0e2e5348b7886f3288450e819e86eb188423d4373940a2de21b8cdcb1bc104b60968b6e86df27b45bb436d9416307c504436b8da60b6a1b3c2fd16e90d965b78347025d0d8e2498b8486c32dc441e8843104d0d7e7eb81b11fb10d760978b6e86b7067c4b689ec86a3251c4a58232869f3bfc78a43459ed606bc7b643399ff20ce2094cb6f068e04a21a1cbf90bf50d064688b72867f135c2fa433b8b6e1052182c30520050ce6182900086430c845bb433394ea2de2198c3310f0d0bfe5ba82ff17b20b7a197c73f0e960cbc198cc150f11055e5b8882702ae2092197c73f0e961e1a195c5b1082d0c8e38786d0864311fc5f68480863f2dc443087b110590c764318867170d0c567d185491f490c167fe81c91ffd0bde17b8b6e85f72dbc3a287510f0d0ba65bc886710c20ba40be819e85f32dcc5bc82b1168605f4466813d033d0bde3c08c210f050bd6450889f03350bc638d876485df1fa456542ed848a0bf2098c131033d)) (q (ReplayFast.packedGroup 6 0x218c42c46c396f22d0c37b84968d830c547d646bf92c613d235ec0970d11186e7cb8fa8843338544728e1683d3167c30d81d8821f07a408782188d77141c29d46a99dce1a7e75e8ed08d3b371443c8dc6842f371410b8dc68d3719ac1f846978cbe146229bc53717de14ea34aca150dda1272349cf871f2d1a46473819e8d0b2b742d1868516e11a3e137828a8d1b37144388dc68d1737ac6f9468982ee09ca33dc2550cf51a1e70a88e71c2d1a160bb8516827b140c09e843c8d070cdc1a5865e8d03090412181988cff37144358dc68cfb3e4c18a85cf1f363eb4331466d8cda2de232fc5430cbd19ee3d884c08cf32d0c37b825d027a140a33bc4c1033519d633a8b6e843f087c2614675868e0492339cf271e7519c679d8f4a8cdf39ec1c48e7c8cdb19b4151849c8cdb2de460f86ef0ca50476259811d096919ae5688adb170d19a60ff8c2b07e1199e7c586659f363eb20f7c1ef0339198e2f18569060a15c413783390515197632e8b748cc32bb4240465f8a822e1232ec3170741196e46c819e8cb31f8c3f3819a8caf37cc704413196f22dbc37b849d02fa04c423946558a8216bc29d464f96de29c4327465396f20a8c0cf897509c1193e5b786f70d6e117a325c6d908e119265ba82df179a11d2321cb730f96235c28e435b96ee061415186e106b51906151819f12da13ba31fcb6f0f1e1bb4239463d848a18ee30985f4861b1bcc238418d94aa1a9437189250ec9062e5ba830d066a0aa20c3c187170e062c0c68ac48c731a6c0ee41b5836a066231bc69f03b918d626a84d3033118ce0b58189099518c65778ac08c5f0f8c5f583e68bcf2ddc4b885e68c5705dc2d08387086a2ff428746298c26092c2fc462396ee184c047847a8c3f13ac2748198841f083c109819c8c3b025c23d4619870e16841f046178c1a17fa308ca85150e066a2f7c9a5146117b652584ab16ed179e5bb8a450765102e7d3840a8b833e147cc457d9f0a3e52147cf7b1eae0a3a2b3cf331e8915967848f248ac73c2478f455f9dc63bda126c24d1d99157675c8ecc88673ae4769442d886610b22adce1b1c61155670d8e36885310a470245539bde38122a7cdef1c150a161428de083c7078c6de454b9b4a36f221fc1e31b6d10be6d28db6881b0a342b38f34851b09fc2b28f2084ff09fc2b18f0a84ff09fc2af8ef884ff09fc21f8ee484ff09342178ece849b1034126827f051a3a0a206c40d1d7509362a5824d0aba39222a5c4bd0ab638ca25ec4450aaa3872222c4290aa6381a214c4290a9e37c2174c86310ca0ba2214c2850a96378a142c271050a3732138c1e304e236e2117c1a300260a6c11741e384c2078c6d34035801e00340d08059056a00d2213c86b044a1112191c6d903462254379832286d7068c373836a881f2d54514435996aa2732058c359016102be25e80ae813f12f404f41d38b82074a0c9c653032507a60f4857c843307a4698821908523522130c1e904c2103c699435f86be109a2b5c56b084d15e61af85788bc715ac2bc45dd9f423eca2e9cf9f1f6517467d08fb08b9f3e7c7d845cd9f023e422e5cf811f1d17267a782928b8f3cb47a045c59e563d022e1cf2d1e7d16fe7958f3e8b6b3bfc78b45ab9db23bba2d4cedb1ddd169e76d8ef08b3b0a2476242319c7a08c22c9ce3f0461162e7088e268b0f384c71445819bd237ea005c00b1bb115fe0058dd68afb34c413041e98afa07a4684457d9a0a347212bd00704ad0a2e80282568507401c805426fa00a402a067c0cf1b8108fe0678dbe8017033c0058dc283f308fc6d440cf8afa09bc1458283019e07e46b8457d847e36b22bdc23f1b55095e8048256860b3fec18244279fd6109a2bccfe9084d11867f384608ae33f94230435f9f820d7a2b5cfbf06bd10de7de84368ad33eec21b440b9f72102a1c5cfb708150a4e7ae829285233d6c14843459eb20d141c58f64868b0d147b845679e3a159678385639dea157e770843f9d9610be2068eb685133a2414442879d0e0a1a140ce85050110b6740827e881b0a34216842f1cfe1034747442f885e3a72216c42d1d5508c6727823084cb393413242519c960942219ce4704990a362ae828d0866391421f8e54886710cc731455d9c5e156e70c85559c06154e6f6854f9bbe152e6e482859b6a09c60f18da284c3351c10c41e38852078c14282711ad2351413041e383c63652214cd2f081f341468c42019932080214acc970401095e14a8257081e405212bc25720390a5614a8429081e404a214c25720350d7e1af8fd508523f2a1afc35f1fbd10de21b8fd308523f2221bc35f1fb9102e2058fd108523f1a205c35f1fb50a4e149838b1ed10a4e1a28f7485230a441c58f6685230d147b9428f851e0e2c7b1428f868a3dba144c289051e103474b428f885e3a92144c42d1d650a1e1438289081a3a52144c42f1d450a1e2168eb085030a04143840d1d250a1e2178ea0850310b4757427f84fe0a042068e90850310bc74f427f885a3ab2118c23104fe10fc72e427f886639aa132c29304ca10fc72d4265886639a2128c29104a210fc72c42518866399a126c28f049a10fc72b424d8866399211fc23f0512033c6b68280847f078c6cc421984320a1c13f82651ad508660f18d96840309442058201049a086411f843689773d547a984bb1ea6) (q (ReplayFast.packedGroup 6 0x1eec26047118d661c42418c86510b520b659984b08d2f076434b482b8452209a414c5130a3205e42d184b2904b09144124827964e208a412c31104ed208e444879889bb137426f81988fab2d245a1852709a11b7636e87d49043292451b481f81ae03640cc481d87e60fe240dc4bb0b952066138828506e2085c6d9480190022de42268b76902b05ac14d4813949228da095cb6f02562e7c1ae481180ca01a413b480f9e6e20363b98f470689202e5b7805d02511dae038807904ed01ce036807304ed1da63b48c0f0ed51b1e43286c69013269c39583e8900f17b45248b77070e11e2400cf2f092a3cc20a0cd431a82050439b8b6e8fff28c45338b788ffb26745368a308ff32cc425846719e4e19c414847f5933a1f7a3f9c3f312d613d23f8cedd17ee3b7a2b3c567051d0e6e4ca839a8fdf292451e420596e208145ce82028a0b140c61785048fdb066c4d18a308c97221c37a864a8e4b1c94681810f1a5a34ac39b80cd1a2e09823f5c71b0db2221c3ea4153836606dc0cc414f8cbe053c0a983d8817b02f40ce47e587b21f86139806f04f11cd65b98dff089e382470f470796e21a9439a46678b3a38e42d58265069e0a1c2df8ec109763b542e58eeb0b9e3bf42f18f11060a3c9c3838f3b06723d2c2b882910ad21dc433347819f5a15a2109c7250f01081e10982068fbf28ec6128a308dd32c9c37447dd8dd22dda004c94f00111f6e43087cb10b91f665b98117027a04c23ebc9a314651f5637a84708897385470b844b11d22e1a3e9c4470f730dec1d684d8876b073400683b500761ee23e8c03b07c11f3e09b813904a60a7a3e3ce250f8b37fc70447c186062ec416f433186622dba3dcc19907ae131235ac6b50f671f9c0eec69903b91ec610c8687033d1ebe5248a3287c70f945f483e2887317b4524843916ed08ae113822b17091eb606480cb03311eae2528b848f5317b451b47a79e763eb47a58f9b05221e7e3b88f8a81ff03fc07d827288ff2fa423f479d8dbe067a3c5cb77070a1e2a3cdc2cd092d1e665a18b148f1f1b6c4b5819a8f172ddc2418ba508f91e2614b83e4847728dc11d83d28f0f05bc139478580ba2dba3c1c32504e51e065278a328eff05bc28846c5890e2e12177c99305dd05ce5a18b72824b05cc2a3851a80cf08cc0338124845b24dc36242259b8a371c112822d033902fe3c780be8efb0e1c2c683e08ef7293c51a477984e6021413b4777826e04e45c2416782ce05fc26540c181820672384cb710f862b5c259433f8c1a0cfa372c58d086919f61c1850e8cc72dc40bb8629807a06dc0fe45fd8f6e1ee430781e689e317f4278862907a917f630985fb0bfa092414d4629853618a226dcb770dca136a22ec45d0cf9172622e86628ad711742b544bb89761722147c70909760a3a205c45d08150e2e22e838a868b12ec1a2457b852a15ea216c66f08590a063378280897b0a5410084bd1c6d0a1e33782868b3b19bc2ce423f852a08fa0fcc29503f1078e100829503c5033e14a80ce84ff0804337829504fe3c7a126c201052a19bc1264429852a08042144445852a0804222428d840219bc14a828c887f080414a843e8eeb080414a84bd1c610a1614a8201050909c614a820104e1098614a820104c1043e14a8201021d160600585808bc711742f1435f88ba0d7a2bcc45d0af110de22e84368ad311742b445cd8e1217322e5c7090b950a4625d8290852712ec7a882928ee71c247be47718e123dfa3b7c729146100c60fe803104051d9e0df81c303311d960ce83d90706144a388c711100607723b0c1cb039a06623a8cacd15a62e1a090cb6f01ee1ab4090440596e2101435088650ea11d7639581af17091d665b884f70ea330b41f846e994921ba23a7c03b0c5d1d2e70a82c51c2d13861ca84e08e8b108c02083e68e7f2ddc04b862108f11cee5ba831106011ce65ba81b304411cde6a187971a811cd649284b28e63080414a827108ca0dc2397ca490e3e28ca395c41f08422e12393c297071e106a391c38908ee026c1d94099812e02641d94721948a28ca34ac69516f11af631086bc8e3b1154775471988aa3b9a389c45d1f3a1b042ee85790ad21c3e182857106721c1a386c60f048a0e92382c501187610f22bfcad51591002e14a857f0e1a36cc385870500151c3611f800a8e17085c6cf47099eee13b47bc42959aca05e46b342018e12080435382948e132dc414a804904011c1e80682568e0b07e406746418c822dda378c7290de211c2381c1b90e0316c42c246378e5a1acc31b46ff88ca3682256c5b10a65128e25184ad17091bf60e281c7158519765ba80cd0cb91bee0cd81070e5a1acc0ee40d581aa28ca37cc7290e5a066a334cb7110ca1fa433446f394fa2c5222fcb43169217f208ecb71033609543da811c822b1ed42594113822a044c22f411788e6045c22f46ed8f261e545c346eb96ee0e24374c6e307651b9660c836e8daf2dbc3c786eb08e5013601b804d098916ce2d985848d0b2b54342432f8de20cba177cadd05dd1b4e5ba81c5068e0bfa368c37f09b11b3e5b887e90d910b865ba892b124a0b840d68b7089b30e4426c44ab895629645bb46cd818212540ce42f796de1bdc17b46cb90c21f2c42f423790c21f2c11b442b88560672364cb7110c21ef40978c1309ed1b1e430819e8d8b) (ReplayFast.packedGroup 6 0x2f20bfc97106dd05960bf8165099522f62d083de917705dc32748b98fe23b22459cff50fce3fda457ce0f0f8d0b0616282c1033922965bb8a490999228e6ed8ddd048f091c5ba45158a322f0c28a43e38086108c1f1489d8f3e3e6a3e8c04907c106f625487d0836b06f40da4899949227ba2adc55b08591a9e1c3889880931a9c0248b709133183428c46b58e3e267c35a466181b611945b882250282206227aca6f0cc1098627a819a83b7098406dcd011a06076c06d8b6e912f1dcc76a48959322265c0cd42bb852e0aec395426184c2043c39b8d2c86df2ddc522836e8c6f265431b478f96ee136c3c783c2912700f45b886a70eb1058e30f816283eb2dd41878b75048a07d2374c389070e1ba2448c38305fa2f0c28c48518e5e2142447c19d070a0aca31cc71f0c710fee76e83fb1dbd1a161288e1f1c6906be12284d10c1e1f841ec8684827f04fc0d7487f89a20ac242aca4910a919f65b8830f02ee14fc01882030fc202941ec867d03391ba63748b7690e705b4288407188f601c424148558dc627ba1a2c771068a0a543378201081a3d22128c77104a110b63b8842c84cb1dc413245938ee2164a118c771046109363b8824c8a1f18840bb850f17fa144241ac60d09a2146204eca4f07260274519483196ea0914188883a8c1318240ec46678ee237e42c38e0d0462194c33347bb8d4a2dc233acb6f00ba19d23cec177061e1a0404782728d2f03b407486b710a91a5654087ba8d1705d42a385168ca7388c3e3844f0d15193e310827289db168c54784ed0a21184635888308c17371443f8dc68bfb193c4a38b6e8857182c0ec411f96f2285408f849c82073b7476f8103085517c60bc85108bc303dc08486408baf1a5432944fb8d62219442c43c987922dda20fc86310ce0a9a20dc005033d1046048810080ff01fc29e41e783ce16341e7c0a30a310f263ce818485df2ddc508887285b3039407487e30f6e1f34308402d805a2dca0eac9a5111d074640287e916ea20ec1878b708327106c5cf841683232b3c5748aca813f224c44a819a805b111c5bb8b79005a2d0c04f89a510da2c5442e8228813f111c5bb809f0f5d031676e83c91dbd02e63de88d710c2132205bc5bb00ba104205ac24f0555027e38f800116f22d0c016844716ee0bd458a885d0451027638f8228805b00b438a8b6f005a1ccc2eb844716ee2c8c57f800116f217a42f88891112e2dc42f080b3016a02dc05c8b75013a0aac188809f06960cdc4c98a4515ba0bbc51d82d9158616f41e9858d079e107c34b409f96ea22441888b23164e2c0457f8b7910ba20d438f819b113605e428880ff0e8a13ea04ecb75005a1ccc2eb844716ee2c8c57f8b2700022de42f485f11602224444b8b710bc202cc05a80b70172292442e87150e3e0b6441a819b113605e42fe85110b46167c446809d0612027c1a3805d0822105c25c872b018a156413a829700da226204fcb75016a02dc05c8017002214cc2a185470322064c0e881cf05fe0d2c341872b096e106a04ec0170022005441d830104e61f840e7809d013e075244cc065025520d628c88990a2508ee25787aa805b111c5bb8b7910ba111c5bb8b79106a2dbc11c85d716462bfc59380010bd217c458088910bc202cc05a80b7017229245198a37053226940cd889b02f2144428985a30b3e22345ba83d3082208ec016841d0fc20f2c0ce483596f2299c37b8a3713a220d244dc7cd098122662d184fd111a14f2390c9930e4108ee1848a49053208ec20f865f0d0609a244bc0b3017205dc2d0851091232de442e810685b3267416c488f8e5a21ba446c5bd0ac22b1a11cc99d04711dc672183271c81033e3b880cf0cee36ea067c0cf1ba519de6e28dc717aa36ca308c6110ced18ee14d863a91172b2461a8ac09107082c26e84ca842f36842a58b711b9e374410b8db3085d22065ba830f0d020d9a42ac10710a9140e127850290fb2dd418883d706cd21ee5b888610f7e12d235cc2790fc2029414b405f8d72017c5b74879812e09ca439c96f09b50bde5b78a7105ed21be5338a3090db268c4d282f490772dd41b38bb5060520e604784388b0f161c7068dfe860f0c4412283068b9b05bc0b145cb96de34ac0ed810e897712ec2e6429385261732140c2930b9509461288280847f08fc6e94771819e37522e6c7710b990a263b88f8c850f0a1c33782891d8d1fce1438ec28ee70a1c7604345868a1dca148cf4d05211c5e06d871716dd1f9e5bc8b4916e51cce06d873316dd0c9e193892f16e11f961f9883a8fa7005441c47c181d61fca27dc4fb09fa1f9233ccb7506221a0423a461d96ee188430e400995da002231bc7e70c6d048607a81208c6719e45b944d389a61b420d5c1ab0c6508be006822e89d313a43e946e78f822dd236ac8870daa1b9c23841e9894e07a22a5c57b0a95217636d82db8dea0b6a42dca490e2a28da42bc96b13dd20de2d188369013264c42788088dbb221c36e47058e0a2dca096c9a51346066a093cb6f025a2ed40934851872608a2427c59f0b2e2e12426c0d7098d212e32885f486db0db45bc48499e960a42423c6b710a9211602d84c4908716940ec484186260c245c2483b8336041c3e688850f75208606d88209073187c26c45998b3220de2a08518906b2de45a1849c90672dc434c87088f77)))) (q (q (ReplayFast.packedGroup 6 0x3c6478185e91e4e3c347f18f3b1e46212479b84bb101a17761448f9b062a3eb42ee870e913321b43cc48838d5a21623e0c81f0cc22dba3cec7df0dc627c444c42f5833e0a8c2794259802e004c44140eb81d6038c17a416384b2004c0b145cd802a00343ce459381ce1f0216cc0ed113e0b6226ac4d5048217321dac011001e0ed2143c593050d08c611882868b3b164c2ce430584621672141c305050509be182826e8b6b232c2da48cd91963c4a442c8cb1e2108fe11f88ce819f033c46742659c760992414cdd111990d1600583448f0b146441446fb825a1bea25fc4bf16e1178608885e0882b298c1998a670f0a10523e9c0e70f811a5600887d28857221434a40cb819610aa27ac94f09e918e64ca8638911b168c446423d872a08f201ec1b7007926e6309829b0a4d26ce12589ab811609ca3fccf3b1e323c9a043c0a1010d1dd64d5880c8ab3295c3fc442d8eea10b22abc5590aae06724d6ce1f0aa9136e54e8a9909b526ae79b89a19e323c8a2e4cf190b9112f60bc827282432dbc07b812084a312f4128499f948a266e5338a36932f13742fa49918e361c7c0cd47f594c61fd24c7cb75061e091418148b392d222ca4c6c1b30c751a26307868893172854277498786e2153a108c1530421215659a88548c97192c3f2498594c626743ef4983948a264c51d43979326299c1cb498194ce1be451b485b8ad20e2c42d497f9f5215a419c4919852e0f9a10bc2171199180632f860082db2dc418b81b302d91aa679186a912311a3e182868e8d2f251c34b46018c021462230cd43028e350219cc35f07160c1423082830672095a4bdc9a513461f921f6c045095e16941f645198a322efc289403d81b200f2482cd41029224124bcc44f1c0125be0a9836692db010c45e494d85123e6a206cd171b4225341b88005081925a675a8ec908aa15722e5c5cb03b6197468b49679da223424b1c953158a168c4a549618bd61754139495f948a264c51946978f9a1a5a1b7cb71008a0dba0a8c151029d257619b82c891fb264c167895311f9256e2bf88fd1591256679d8f0d10923c8c149880f0529255e71c8264898b13441ec84c492ab373c46643ed87da0f824a9cac518a62b024a8c3f3020e2b1a4a6cd171b422dc41b880db0cfe101a4a5c4d1119125162d0867c884f109c6e349438b421312468cee711a1250604882968e431ccc39043ed87da0f7a49fc42f06e124f6124824b03311eae39587aa92771c6c3d749399e1a3c8a3d5c7ab07d10eae20e83aa8b93173c79385c8926f09d45de827692670dc46fa44ed89da2b12498c3710aa524be3d38e1f06e21d2c112468f8d1e24ae1c5892988c20ce2490cebf1da124762a9855a92373b9c48cc8d11e191c6638c88d0922f0b0400287b0918b198c26e47a79bea23122e4c7a70b9124561228b748cc72dc418786629227001420349078f3e3f8c48346298c522dc2462cdff0e6a382446249119e46203a487cb231629243671a825092170dc46fa8e08810f021c26349098086108c1f249079f363eb4387c5690e1d24160a58b8492071aa446843e987d22e741f349018c1e05dc2d084dd0a2123fe2d088c88ccb173c3cf86650b9123f62d188c8897f21843df84be885700ec01a4329865212bc215477f8c1e1dfa2afcb33165e2e1a126c24d08aa157a47dc64118360d6a302c6050bf515762ae855e8ffb033439987fd16dd23e6442888703350cbe18e84f685eb0bd4197469b96e20c7434d48f782de132a47ac12d0f5d23ce0bc84b491e3227c477c7cd0981055e5b886a515ba055a476cb710fd22b5c43d45d796f229c42eb48eb96e221843de84f691cf093c3734577926a25243354575883e1d622b7cb7110ca1a841f845618aee15cc2b785750ac21c0246fc1a50259236e6d988da8d533b2475a84550d511a563fd87cd0d29236e21f88da90b70d7c230885a91b70dc437f80da8e333b2475f8ed10e3121c60b5819890d70bbc1e443b392d60eca237c86b10e2067a160ce150582385a090c0bf02421ab460e846e91ab05ac265445d82ee1172025c0370095192e38d864a91673c3c79147dd92d61f72451ca631471216e18283390d1d15c62b883389033292433746018c02181c5c247718c4a2cd4288466f8e2a199e5338a388cc3299c42d445d8c4a2c8c288440d914619821a2cef31166199a14ac8b30512117206dc8a301b62062147cef31146036c1a242019de6036c4518771051e19bc1008295081a3d12389c8b30e251cc645180db0e61172645985c88abf3bcc2af44bd81b6228c25e45b59de616d21a7cef3069d078e06d81e284ff3bcc06d88a30ee209fa126c0db11460932214c0db114610a2222c0db11461112146cef31146036c3b8828c887f036c21f477581b6228c3ba428581b6228c142427181b609c2087c0db021d0dc645183708b03228c2c0400b9146002c6f48dfc860b22cc182433991660ce2468cef31df5233e4518de6919b228c6f248cb9de63bf2262c1770c1e146a025c04b0989196e46b865a807b00f401a48c982ee183c288470f916615e4387420596e205c410280a504f1231e0038b84918b38846f58552918729b44ce8a3491830af45c248bf8d6e2bbc42c45558aaa09420b6cb71008a05b2327cbf107bd05b65b8816d06df16840fe40bd82de193a01fc077007e) (q (ReplayFast.packedGroup 6 0x1f4c0cd49c18d461d624dec3d90a7b0e3c29e476394aa1a943b1499582ea151c289478382ee1e0a4c7c6a507e114465b7829f033a028409543cf879e14424c6c199127a1eb4043494182fa196a3b4c17512810a961528b7880b7016c0cc46db869e16fa2accae10ab1191636d87688653191419442b9883a108c15c498b927a18ea1e6c79f1e6e3e6c4068fad1f0e0f3215fc11702610826104836885730afc15c4985872a0f4a1cdca67073525fe14d84670179186e5968a1302fd15fe2b782a284b30e3c0ce417b81660662079c0f30ef105a60b4817b04b10b0e7c983150c350afe16182bf03390f561ea85848493138c2bf41ab849206aa10dc21b098508360c1820c92f3092c041415f91ca14020aac15502be14021cdca45073628e2194c5910651259e2a5846512a90c1e32880cd060d07060e08249031223da4adc395092d25660c185470a6d0c1e0e28347060d155e70f82648aab350c6a081470282155c2aa48fd83b623f24a7ceeb0b6925262ad844f057524be6968429857610a4227855a920b25c446448fd8a962552276c4ed158123564b889b4919f2dd412d80d70c91232e4bd895291831a1c081c74b01bd031608181a70189223630782450be9220637b849c8dbf3b2422a896685eb1b7c17a448194ca2d1c4a48480852b2dc414a84d111fd1c3e42e8a490e1d214678c8f268faf1a0443e47c796ea0c3c340883a83fb2dbc69681fc8f8b163c0bb86210a351eae2ad879d8f620a0e00182c084af0a0c12b4789893a31241b947358e6603342fe4643858e156a2aac9051a8504862aa897904a103d607a812085233cdc14842198432101a28ec7f31da90a562b0829486832dcc3e588d7068110363e5851c85171b7c4c541fd9bfe2dcc6f58db31b42345c0ed842f081a154c0fe41f596ea06e40fa8bb5131d09be137828a86830d0460f86428dc31cd448644f38dc21bbc2794725980617d236ec03d09d2082a0fec55b04321d2c0fe8d431a82101c0a3800505811b16087842e8c973bac44246059e32158a2d6c10f0a43198469643ed9daa3bac2da85bf0a410a562de80dd052a0fb4522899312a614a4402883116dd15ce309809704ed0fb61f68b2314fa15ca1f6cb75048a0a542de8b7901ba2dc41f685b90b5a13442bf86050cc22dba302cb75062e20ec06688050c92254c19b89a70f5515fe3138604852b0a542de895f13261c6c38f83f30afd0a5614a8a7d164615ce5b88b75061e09142de8b7901ba19845b7883b100a2b0444c8b7285ef2dbc35b894705ed0ef60d6898e852b3c645bc8a49052a28cc4d289a70fae0ef43258b72877b2dc45ba8915061e0ef2290ced1110a23447938958852b2de43fa84551d923ad46d081f9019e002c68b81db0a9616ec6d9842f105237e42c386611a5a10346fa8e0f0f8e16742d58b6f1e863f8c2268fb501ba2dc43998b751c5a00f44ab87a70ee6243476a8ebd0e3a3b442da88d10b7e23347938f3b109212ec14a880d1e6e3c8c7868f0309d21a042688b75131a220206ec57301b9136e7c48f971f5e15a41af828304ae24a41c583151f51012e02581988133026413944d980a601d2213cf291e750f367cb897e86733ea419c42bb9bd637fc21642b985760ae439543c9820a03c41e442c79c2a385c16388c0877b168448483bc8473134447f41fd9b422dc42ad842d0d0e037e2138dc481bb03742de899309a22dc447e88ff12b6200c49d83f281bb2de43308eb51c5a36840fc80cf00161b746f58df70b0e0c145b88b7517be134447f8f9308aa16ec6d98dbb1e862de42268fb516de34b401e810f085e20a46f98e0f0f8e255c3b985a90a4226147648ed51dd616d40fe80dd134a268c06f823916e20c3c0d1810707e6223448483bc8473066478c84e90b7e3c0c44284d911a23b4475e890d0b4210ec20e87c5125d037e75a8e2d1b4207e4067800b1bd637dc2c3830508aa16ec6d98dbb021e10bc4148df31c1e1f1c4ab87730b523b5477585b516ea2dc401e830f11fe3d0c5ef840d0f4e243475e8ed111a223342e184d90346041c1f9888d12120ef206ec1fd16ea2dbc2908b79130a2dc401e86dd061e2f7c26888ff047216b432385bd01be1cbc3ef895312760ccc4028107103a168415480010fa6242419b819909b60a6c30986c50536023c06e84c7079a046416846c5810e08143c444db8fbe27c426d43bd82ee183c3f084c483fb2dd45b7852116f22dc401e86dd061e2f7c26888ff047216b432385bd01be269c15a872f0fbe254c49d8805020e207415487d3066e27c40fe83bd0086037426d41fd96e22dd426888ff134e16842de8953061e20140bb81fc81bb0a6c309808f010e08142428277033a0374362452196e22dd45ef84d10366235429089428de72d0c379446f9b8a11bc6e346dd96e213445bc8b730dba23fa26cc4d903311c3e413882b134a214236ec7eb166a25ec397864b12d61e743e9423996ea13447c98da103f216ec6d98dbb16f211347da84551d6a38b4067800b16e20bcc3928733085e08e44148ec91bf2161c18285ab0e1e2dcc2688b790e661b745b88a49146625ec47f470f9bd637cc70787c712ae1dcc76a8eeb0b6a1c3c3308b788e1f2dbc69680cd081a29243d38a33121a269c75e8ed111a223342e1870f11aa14844a1470f9e86207c26cc4e909b2) (ReplayFast.packedGroup 6 0xd147c188bb0ea2085441e895081032dbc330871714ce01b43098b75048a2dcc37b83310f2e1ee42fa82e705ae0ad40cc80250f522dd43098527048a17d43238b730c4e18b44fc80950c5e0a5c39582b906d227cc04086b894b71fac21587ec94b32dbc37b8b75048a29645ba86470c9a0ae43174a59867e057e5b78947022e057c0984a5796ea2de4066871716e62dbc53386f706621d5451b415f8f96057a516cb6f128e1f9c5168b7893e72dbc5bc86f713e5029656a80a481731f2c05c491d91b624724f9c7e716de251c4f98704945b1bdc38289f38f960a92327ca630cd90cae2d8832b07a6064c02f81f796de251c0fb42a596de251c15244198832104c2de864e908f2bbc42346f18db21bc24f1ca49146d1c765218a368c9f269c1d7895284073ad41c540a593e6168c3274085810a0294101438b9d921fcc76a85a70e3a0d3c4428f270b8e206c2e78f3b10921e7c7cd8fad0ad20d7c137892907163ea47cb8f87101a3cdc5168f22918f3cbc798848b118e278a05bc391016d295637b8a6702f928fe0968a328c9f193c51f4a539e5e122c7984a4d8d8e20ba520c8951585031e5bb876b012a01bc0634a3f8b4627cc1f0414f96ee025c309814e947b2ba45668ac692333cbc400846d08a606a448c479596de1e545308472945b3af45164a398f8620ba51ac5a307c128b636f8f0c9457278c798403182ee00c2462cb710b4230042e688c486df2dc40bb836e945308a45604a2582f20852511c58d0e01084e4c982129227050434e89130449286e3fa8b7891bf0a6c46f8a329427168c2c68ac682e71f9c0b985fa8c330c3411446158952011430c45b78b1a16dc2c2449196ee18542488478914b22ec3108177012a00c44fb47cf942622923bbc7e7168617ea103c043040d15467918f3b1e6e2124406829306e115363e7854d0aa21dda477c38712d9196632c88ee941b05bc00b893d0c1e1f820facb750ca207d24c0c02100460ebc14b838f0b62064a3b1c4d10cbe145a0c6c18d124a1b8c610876291cf239c382465b948a2602279c65b054613cc0cf45cb819e08fc0fc857b1b66172c6cf447f81a600ec23f4a0b841617fa18dcac30ede08a20ecc31b03b11e263c48b78941311b400181ee940f298c4c1497596f20a8c4ba89d6867f1f9c5a1834282bb025c0ae40a184160cfa044c0890142131a4fbc2e50709278610585f8921f07b438247278e4e0672110cb7502a60882264c38d0991181640686051e71044e37b81128e4b2d0c48745f98e4a17e2487ca7d121d24162688385833a0f641c248f78712241231ac63511ed1af619286bc809b01340cc48db83b6236a398c62113ed036e39880db16e1272e3458beb1329222e2de85b1111514fe3438b7285eb183c122853e81e30424078810505e90cc65b7871514ce0cc23e8c3af0fa108fe11f8dc5019e07e46d08d9f17a6371a4e4c425139512665bb8b79142e12620e7c1bb039d048609082508cf703a433d4285850a272223fc01108fd276614289d88c3b03b430e45f393c22dc21cfc24b073d05a60078168838313ac0e0428b85162dda1e4c109079105fe0bf8b7686870d0c2f945058a0a2dca1aac3ad06a9186e30d8b768ab324b42ac4163801e058a0f7c1ef1e5d259e4b38216940b007400c8224803f008c00f822494072b743f48ac4886b05dc2d08434940311347828562829f053c5bb49ff835211b24fecb2d16622e1a4fdc5bd158d236e46d893e897b0c9c25e44b1925a12c24fccb77070e0dd23e4c32708e90f6e310837f07b51f16797880e8c3b2dc412a8add0f910e161c2851886f7133c0ce83d9070a1f120f7cf31100207ba0a8cb77070e18720a7c37b08f505360a78151029a0f62384cb71124a1c223e4c7b50e0d19ee3e4867a93ef025413a49f395ae01145b848458b76017442280b686ab0e441aa4937852e0ae404a893693df3ca42e3881b0b9e178c12b85710ad23eb47cd879f109227b64d08f3c93d70ccc3ef49e995aa0fe24f3c95508ca085a49fcdb316e2367c232893e80ff01fc299435d86ba08cc5bc82cd06662d0c24b48798622184c122887893cb3cc4797891f124e278a0aec2450c261de20acc15d02b208524c2c49d130a0dca4f1ca19143e2e1a4b6c42312d9278649288ea843310a410c855a8de32284378453d853e1f3c29e49df8ca22dd24dec9bd033927760ce83830565276e4948567081715f420549d9939224324ebcb7914c60db24eac74b04491e6e3cd835c93a73ce440649d18666125a0f3c38703cd01e60ce8297071e064a037c06f00f100ce038803287b705dc1ed484597e2104a3bdc199056a11fe3b3884488fb2ddc23f847c80f32ddc03c847f13a101de6f98b731c1e194a036c9930ef50196032812700ee01b423e406580ca01ac23e49d180f201bc23e499b8e2a266a4e7c6e314aa27ba4e6c387090927260ed857b1b7625543d3488195ae2b0a3c1c60f09a217d2090c445024110b6700842c8987022c3c144318862130a1cfc00d0536023c263439796f2299c4404225844a11945b8433d949e0e5a136c635073d097e136825f107501465b783d90cbe014419e814304651776328863c86e33e4c2ee425183b615ec6dd8955085e0dc43d38deb04a237fa4e3c5950e050a965bc8b6f14ce2dbc5bc82a516e61bdc15f49c3912a))) (q (ReplayFast.packedGroup 6 0x2dda297c55b140a182c48b403f807e1d3a0a8cb7709520542292c35f04dd146e01b819889f72dcc4a387cd04b907de5b78a6703ed13c600a837d120113b652e871c86eb2ddc047837489cf0de45bc44c9875e07142db446789f630bc308445d852e064a157c7cd055d116e4728b7288a72dc456b8214887b299c036442f9d9211542d5441187060672207c4a9029d020e340808288032ddc20084cd071211721f6c1ad05950fa609984108703082c328852c86e336cc232826084f301dc4ab4171861e25ba042cb7102e2021413c436991b6154a1acc9ff03dd0d165158f2e86330c6432385a50c110cae5bb84490c4506ae27581aa863f183c26885fa8607169c2d488b91da90b9e0ed842e854b0a9427742d78dee29c43c642d5871213ba152c3890ee109de1228b7484c336ec4aa425394921c6c322423d821e1c5469640238042008c00e860d1209084e577899d1589060609681a509d206620b2ca6312ee125a0afc3af1445044e4f8885481cf039c5b789470df6299c089415b92e62594130415594a228ca09fc9470dee1c1209dce0d1c4502fe56e898e80af118448b402580ae3b245ba80250c26003c78c8b7909d606947a18a571a2e076c12287170b96002c7f18e2d04263ad422a80bf16e2367c3f489671bf2161c18285ab027606fc0e5807b05aa0bcc49f8fb50bf20d0c6fa87a70fce2dcc457890d12ae1fcc75e816504fa09cc3f58a2d124a237409688df146217b45248a4314a20ccc5328f0507da3cbc7988453143e27d418e8505027e22a45f8823c827f3cc4797848f10022dc4492818107ea10144e5413b8e2e295c68b8b75004a015c309800f16f2084c05f8b710fd213ac0d2824502ce04ec4d3812d02aa3ed43288249156613c42d885850c5a16242c88b730fd61bd409f8b730c5a2dc42758b75048a057c265817904c6085441d8861054904fe09f821502f2132c13c853106121cac1954155804a06945ba8b79027604b44d3824509d6015c1098a571a2e1c5c05f8b730fd61bd4129805716ea00940098613001e2de410984551d923ad471685cb0016295c68b81db0e2e02fc6cf89671bf2161c18285ab034a04ec0968b730fd637ac03b89570ee63b5477585b50dea269c12284eb02ce3c647a18fe305ae05bc31a84d5017a283413c893f052e1e9c4868903119a21442e381550a4e25fc22b8f051e5e056a129c3430c5a13ac0b3800f0026184c0b78635070e149429785310a26146c2cf815f04f21cc4193829711da064c152423d842a168c111418188da246402488ea82cb115c2338f2f1e0a0fb209fc62d0fce16c45ba865116f209144328861054a260441d830910821cac25084b7130a0fd41bc813e82bf0ae40aa415b9e1a15420aac7e70a5e14c41e9819302bd05264ad81928277009409d84d516e904ee5b98a571a2e076c38b802500ae084c05f8d9f12ce38b449f813b120624343d3413b80ae2dd40128b79042611547648eb51c5a172c0058a571a2e076c38b80bf1b3e259c6fc8587060a16ac5198a491e0a0d3c49f8df5115e255c3b98ed51dd629445218f430ffe28c45b78a65176a05bc5ba824509d6059c309800f1e322de47f184cb03da04ec328824909e20ebc2d88585060618b429883d30b22052209dc8851e4e171c78689ed10920a4c7918b710fd23e4c7da8371062a0e1c276880d13de2ba479b8f8314122b5c0ac813a82970fcc440414986121caa09dc7bf10c2132205fcb750c263c645bc84eb034a0914187816b035606cc0b28b731bfe132c21a813b0c262dd41878f43048a172c7f18e2d0666299c5b78d2d03ea20ec7da86470c9a02fc51989a7025a1fac3f0893704e60fd400e83810e4e0fa4297845b0a4d04ee5188a370bda269c4d28a5b0fc20a5c1c383e8822f1d343c640bf8016076c2bd8db31b76279c6fc85871c1a194c4ab82871d9211542d58eb50ee63b5477585b50bda292478280bf120624343d388db1a8635040a08461029605240ce838104a6250a05fc8851e4e171c7868f2313da23bc42481ef0526203c1b84081932628ca02bc7f516f100960128b78804f264c4f4402596ea0094274881e804b134402b829b0342009c0128b731bfe2dbc4cd86f706621d344a38a6705f61c5c08b806d143611543ff89a31d923c643d48eb50cc23c147a18a571a2e076c2bd8d2b0e6e078c4f38f930b963f8c71680810fd625ec3f681071f0610d418a877d063e3ed4236834481031c5c52b8d1703b615ec6958b6f0e6e078c4f38a671e861984782806d0f52286c7648a591c2a172c0058df90b0e38b475a830508aa16ac1a78e0d0ca6255c3b98ed51dd6221478c8f270b8e184c5ba82451fc637ac6f98e091c3e24344818f0d1e4627b4424829301020cfc32882d71f6a09dc1b884570f89020638b8b6f14ce198403687a91436251c36b86f7022e266c5288a430ffe268c27a813114aa125c1cb823d12fa0d6420789c90f96055428088e302b60e345138ae90362114c51a40578e2e2dbc533806d1d6a19847828f4314ae345c0ed857b1a561cdc0f189e70c262dd41228f930b963f8c7168527109617d43f38b731bfe3ed416b84f51e32251c2fe86f703ee045c3ca8ec906621acc22a87930102068c02b87ed08fa03b43fd87cd0e0a140421e827702762394474846d017e0de427381811f4a) (q (ReplayFast.packedGroup 6 0x43c38581e28a73173c4248906830714e40c1878a91bb10dc23845d19f0e1742190cb7701261254190478b833a123c3c546658b7e19cc40d86648f2315c47d6879104dd1e063c084708f3f178c48347918ad211c22e8cf830b8a1b042b4847104de0a3e1af83150bc50a361468f39051d15f62be8faa85130a242e8465985123e722f1c79f0ba117163cf8f9c8b173ca479e45879e4e17122bccf271e79153e2a785868017002c2c345719fc6178a29bcfe30af111c67f185708223026c238407d8a8e1d4403e8536818f04442c54073902201cc06340ed93321e42073c10f11b9039644488fc81c7038c07280e681d303a4076865882bf133c0af40db8a96036a0b2c16516f111fe07b847e876300341d8454b83b6152a05fc0bf16e124a600189dc8d1f3eb4347490181160fba347c5691f0e0d7c161868e84fb05d413e48758b7624021adc8b706b517c6122878287e317c41f8454d87f628220f1c1e312a914f62a685bb0a7a060c29b480d869e170a1f5c5a107d50d16236887506891e465318977137d0d4e316835304d1124614b872b01261242357c6f5092d0b5e357879105ad1cc65b98dff089e1cc2389cf831fc63c3c7948f3b10921e7c3898f87101a24a479b460b8aa626b220dc69d0c16106a1d3ca7f074d1ee675e86f18dae1ee437849499a861e8c6a0493f90921b5c33949378c1e24dc4ee46bb89a20e1c2d0860d024913e627c86ba8b233afc7688590927b183c4e549378c1e1a2a1fdce1708b638521abc01900360fea057c0af06ad106e20d822492533c64791466590923f8c332491989d2172a45ec04509520e1c30a8bf1117917267f185c88be313dc2d185f08dab1b540cd47979b761e5a489cb73089e155a486c8d10de124160a1807489a70edc269490192b226f21a2c34508d923f659286f291d7172c474cb770952023446648e58a3a22a2471cf2f09263cc246fcebd0e09237649989130a9521de4998986868b21dc1a247058d721c12439cae715a22b1226fc4df10e5236e5bb83870c1a120a466cb77070e183423d4857921221444b6427b9646215a07ec0f901fa09ea45cc3d90a2919de6d98727087e19da454c4550c9522966f5879a8cd31a8c33448858c5a189c5c243eb870e0faa42acb7115c621ec36389c1033d21464d385ed1465210e2ff8deb00ed194e75e865290532dc456e856e8f931f2412782368fe7096c3b045b3838a16ca105c20b0dcd1fc63068a0a8a6b14d460185388487154c498814101bd021e06b8243010d1f8e5ba82c917a211d23e2c94f0f7216d23dec1db06e236823ddc4650d8a24c2393cdb30e4d1c1632587050f7322e4768459393e2164a2e5c3b1033100c65b8830f0061107620e85ca873b2c641ce466f949e19ba33bc9330dfe152a28ac4cf0a29076e0ed8955105219dc17343a3874627723d3c0410c5d1e6e4c386450ee10c960fc86090af6367c6958d17064a0fb23cbc9550e16043a272c4e5072212b2231c4630d8d1e365bc82a306e51e2639581928efb0b9c498477394c628c23b8cdff12611d4628b8beb0a25030635383cf01811cc67048556821f043c4aa88290cee1b12393c6091b7620a41b88da10d8916065b88d9f08ca23f213cc58104f111162a785c70b0e17fc222471d914a2dc20f1c60903c51c1677688848de33bb446645b59dda16d236bceeb11990c0e3f983028d731fcc76b467b8ee60c0a329c7731dad099671082648c8b3884486463d9c1a389211fc23f1bed18de11f8df8801708fc00540cf819e37da2e3c0cf1bf1153e067800a81b7036c2a7455381b6154a2a5c0db1be9076e0ed854a8af7076c2bd410f821e152a2c5c1050b8d162604f858a82b7056c0cd428591f216220b8c17116e9048614281208c6b1e244c245a58b4a2de2157c7e3055d0fb61f68b748c4729545bc447f822225d21d8c3b108fd1876076867a89e300442784319894e0c62258cadb14a212c2308c0e90c3905a60df81688b8f1b1c3de882e8b5b26bc1fc4217887a3ad410b8b6f1326293c29442798b0e09e210bc43d1d6a264c04e8216888b255c118427984f208c21ccc7e9047b2b742e34217842e10f475a823d16e637fc71682170af6033c222823112ae16b44b383711b3e197211ec10f1a5a2dcc444823d0c2218dc52783990b11171e4c98ac2842f10f475a85c7042e043c696833d16f1171e7168da103f2033c2e38df90462255c2ff4611821e1bc46964609821e15ea2ffcb731bfe113c09d45fd8266024c08045cb870610ea21ec43d03f2033c7168305088910f621e89a71c5a0c1422280cf0af6043c11e8d2d10de2de22e3c00b1bf2161a2d6cdf91c1a194a21ec43d0af6033c7168305088910f66cf810f047a34b45bc85ad087a18545bb458b84521622222cdff16e6002c2c58587089e37ac6fb42ed96ea0c3c17640f3888a03ca1cfc013073d16e628c87bb0f0906d62c781b50b09047e08f84ee846708cc199879a885b137c3bf40f3929210b2077c29f01de03ca0dec387037916de00a800d127a130a221c14108c2110c20343a580ea0672053c0a70749102e20589288b530a6c31e44ff924613fa2d3c047008a12ca2d2c6f714ce125a09fc13f16e5164636f87f111a116260cd87b50cb11546309853193be138c2ff432d895e0cb44214269897216e4134440f881e) (ReplayFast.packedGroup 6 0x2524081412196ea0914278830f02e2018434441059bd636845b88db31a2e0b9c09084691be638244d6874b020914ce49886ff024109966f58d1708d237cc6ff8e091b6614ca02bcdeb1a2e11a46f98e090af6033c03b855704ca015c1b445918ee209922bccb711b3e11943be453d9272086a29ac1530a69143e2878477117514ee57787e908cd1496363852487ff26741ff44a39036128a299c53309190ffe531885d07fe08a229ac6290d0219f2299c43f0d0a015e4a48056892316340a08461082222e210cc14108c224da07bc21901ee12421bdc44708921d82121c7c902ad048668b837b126104262ab874b0a6504166f58d1708d237cc7048121020a042429f8534824337ac2348df31c1236cc17380df0486048229ac4070c1504860908057135914ce2ab82650d0e037c498437b8cfe154c1218109080d040e6f58db3135a040c090408583720c3c310858f010a0dea1a2c46d068a14963df845286f706e4187817700621f841bd4511903e0bfa284c46112920d6216bcdb31a2e367c1738b7108ca37ac4988b79096a03dc10c8d2d0e2a251c16b45039e323c145bb86730af23cbc7988f23091e3c342c882838ab60a0c25a44fd95ae1fa456344f9880e154a26dc2d909b513ae462843489c321242e244db86d6066a25ac55b09221ec43118d2c8947174c26d44919bd6156c02b80f2891b37fc7048b730d0a23043cd42ed848a188417685cd036e06cc26e863a88d315ec3de445f94fa2202210cb71124a02fa205c71b0fdd0ffe38f87ee80132d0400443b1833a165c243435f95ba22541fc43498546138219ccb7916861aba19ac6f910dd0c867da879085130d7c2b189db04dd076630381d8837f14340df421b913a3eb42b485c3101e206c7c382891f2e0ce20d8c437081614920c5c3151f063e4c29c8f1b089a170c213895483132a8c0d841839f6a15a20b4ceb511be23720a6c60d132d01b638a806c81a71cb42f7405196e601445bc866116f2014453380d300a22ddc38a806d1179034e10d8d9f03f22dd4716814d019a34ac08785c7088a17fc4ab8b7501a2034c3998f0516ee2de402886f709a2060c7a186511f6a2f7c53385bb1e321ff451b846914623b2421785ed1d6a269c4d189a50302225c1a7845509d20e1c19a874511f2044432581690312132c0f7870b0b0e19cc2f485d90691053610d8b7709a22dd40c186470c9a2f7c0288b7914ce16ec0c583210fce25640a68b7900a2299c4c987de829b12a41c383350922062426585330a76195427e83950a86053432f843b06da0ffc245875c8693212427c82930f3d0cd65bb84e911d50c865ba81830436062c02883970b4a0e545bb84d10c8e19342dd84e9095223ac0c485330a6a176432f848b11b5086e2e88b7483072de40c1866100a1060e5b98b7506422ddc0c18449088e1d9c5bc821b067e13ac43e421b864201445ba8b770306112422387670dce2de437b8347049e299c1d8821b06222dd210dc3670e661f6444381811461082e21b842083072dd4190820b0dce0cd41a48b7900a21bdc5bb8a670b7613443068617067e17d431388e711121b0c0f6821b072a000c29a81830a82128a105cb75179e082a190c24516e9083e424820e83072ddc5bc84d10c1a117c2d28397072a0c841ec8182884314dc3c5427d9f26174c2b8848d04dd083e44e8f0d1f5a3c8c29b880f04de3e1c107426d8c3a067a119cf931e322394339884905263c34791895a84372504281420983aa08a20e3c7290ee506fe284843a821b291c493882c80a311544b28b6f16ea03345bc844d1e320d1c18882a9037e0aac323864d060e3ed47a18d2d0c1219746cf810f0b8e38b4268860f16e617fc222895704fa2dd45b78347019a0c4415481c3037e2dcc30784d112ca2de40e382ab0c8e193412283070b761e0402e865d01ca12d4028821b134e043409582330bee018c2e5839104da105c299865f0572082213ecf830fea3b2421780510666086c0868983134e269409582331d6a225c4a785bf103609f40d180631056149a13ec9190b963c0c1aa864b0bd219c2119c60f038606fc323864d048a0c442dd8b6f00ba0d1c06687e70bb208cc1aa8395131a1d9c20b808b057209f414b410d89a2191c32680cd021a14f42ec835512f21d9a10dc3330fbd014626885bb0f022dbc02e8347019a202c422806700a204d409b853d07220e3c44287670a2210842cb821a896b2dc456b87c316f2298c4ce8a3b12a621cc5238aeb1376275c1a6891f055a12d24adc80f129a0c544ad478196de033425b81391015123618a8780890f121c2468b8489232ddc1c384a90921259e56b8add0b4600ca4b2cb7716de2dd41a380cd02a2111c224876706220aa2105cb7716ea0ec427485d10415256e2e78790851f3e0c14746718ce21e7a4aac81b10921e7e7c18f93062a1e7a47ec60d13990e8e2d083a291bb240c47e420f85862372106c20f041a0672475c3b116ee0a6c47545d1837e0ec45bb84e9053623a43b343cd8b863c3440d84270aca173c42483cc8b8b3e0c2c385631036274c2e8428f8b8a1b042b48471051e095a483c47104ad23f67868538897719cc1a788490b86227425d85e30f211e2e238826e8da30edc36845398b0e3c8c40d858b0a711c2e5bb84a9119905a60b485ca87bf010421183de83c7))))) (q (q (q (ReplayFast.packedGroup 6 0x754533899b10de1bdc11284ed0fda2944559836b05d208520dac06102422dd45b7815f16f216341c385150c42133c4e587f5039a072c1d785b1048a13a414d87610aa2021c291845c810b133c2d8862116e202142e683db036a090423541b19f263e0c7878f230b16212444e8fad10b60b0c7c3880f1402274a0bdcdeb1a2e11a46f98dff1c1205ec5b941959a2e203c4e9850904fd04865bb81210cc22de2090cf031a2e15ec6f580cf08d201dc090806116e638b44ab82791be611946d98b6f03ea367c173879b06060d3c5bb8b79089a34b430784cf062a3e0c1d789cb09220aec75f87050b863d0c3fa881b1d921b7c4c08f0d084e21242f18dff1e3206547918993101e3e4c4f58f87113a0fd41618fad0e9610dc1268288832b3c647818eb51f26345c2bd8deb019e11a403b854f1b660b9c6f989870b220a1c33d834f0b7e206c2e78ec9112e1e6c45480f7029a06543398f0d0aca158c424880f0ace22747c385c10afa3eb40d841ff81ee06520dbcabb12761cbc114419588aa15720bdc64504ca15e20a6cebd027b3b2476885ec824304845b78b7716f229244cd412180c22dc42c784cf16ea06e4187870310760ee41db8680817f2814230824c80c33e0c6f58d1708d237cc2bd80cf00ee36cc7da8b79027a183c5b98b751c5a091413c895702420c5426887831e321ddc6ff8e0900c23d0c527899b16de34b40e8814d16e2367c2bc84650d4a03dc3228ebf06061ae43e28f93004a02fc75f8b711e3211340db81950cc902fe78287050cca3cbc79884571442287436380bf097a07fa030cb7900c22ddc3308b6e80c304f45ba824516f213445bb844d1e0637ac68b84691be637fc704860f16e61ddc78c8783062a15ec06780771c5a255c13c8fb51f06074414080611b3e15e43228303069e05ec7c98f430cc906de5778a6308ce090c336417b9bd6345c2348df31c121914232857b019e01dc4ab8db311ca1c147648ebf15de119c2eb406196ea0914187883b0d1206cc0db81e500c205ec4a5428196ea09143c18b71061e20ec34481b3036e01842788198832b1c64378414d96ea091430782ed0b9a0c3c06c883b029a111c0a9412196ea09145b9860f16f204845b789470dee13443bb828109d617443f4871514ce13d4198839709da28dc15f879314a20bec3a687cb0d360654280428196f204845b7866116ed048668b857b1bd6033c2348e2d04f201dc4ab8eb50cf604f45ba824516e6183c5bc8fb51f0637cc6d981d1024213ac2328f431e320c5426885d10eee367c6ff82e712621e6c75e86b90a66286c76489030de2161c40d82831bd611a46f984651b660b9c3cd857b019e01dc4ab8eb51d7a1ae448186f11bfe24c44328861096a11b41404283852215141418f9312d21724787844d1e463c1428184e085231a9c3a885a314490a064b48712824304f45ba82451c5a2dcc3078b791f6a3e0c5bb8f03089a0c5426887830eee37fc7c9828109e20c3c090883b0366207a140cdeb1a2e11a46f98e090af6033c13c807712ae3ad433d834f1e3216fc22a85790c8a3af446f86730502173c2b8826f08e215a47d6889d05223c8c78688d112060b5c21943ff86261caa09ecb7916e604f45b782250dee251c5a180e314ce1c543ec88a10fd9089644f84fa827b08944c9813d16ee02741cc83f916e20ffc2d1837f12950ffe2688b75048a183c5b8830f0b9a054c2d0871c827b08944c98a4f16f213445b98b75048a2d0c3908983013a0e641fc8b710b4605dc18786890c92252c47b81af0136093c23b87230516000c3208401160227d409e436396321f3a112cb7909a22dcc5ba82450c1e0c546f58d1708d237cc6ff8e0916863ed47c1857b019e01dc2a78db31d6a272c2ce822508ca38b44ab867b06c62de43308d2d1e86115468b857b1bd6033c23480770a9e3ad42ce8b73044a38b44ab867b08163b2444b894f089a11946f98dff1c123ed46d983ff1a2e15ec6f580cf08d201dc4ab854f0b3a0c547c185d104ca3c0c78c85f487ff367c2bc80f70c8a3afc4b487191e1e1bc41ff436396ee3c1427485d1069e3c646cf85790c8a237c2c38f430fea206c76489030a063c344248f230bc6182c0bc816f103e0d8c1318e150ab625a42b189d31f0e196436082c310b50d8e1c387e9062a2dd47da8f8303d211d419b834b1f26086c7978f311412122c4308215106e0d8a305c5d11b3e3c64268860f062a3ed47c18db30ea2151414189691f26158c44e89d30d1d0ffe2138849062a3ed47c18f191e463e4c10d410589a209143078177061e0412112cd170af637ac067846900ee153c75a859d16f213445b98b75048a183c18a8df31bfe38247da8f831b662dc46d084eb02ee0c3c34485a105ce2ddc78187e101360bf433e8109089a29241d18401044a20140018a1112620ffc3d88f19135a3d0c2fa45d781ee156c69683fb0bad14d65b88177061e168429a43ff95de26741ff8ac08c0f1fa44918863017d15e66d985788beb3e4c1c545ef80860faa205c7e915de267453186b5081628a22f6c45511a113ae2758b708ba3188431545c59bd611a46f98db316e23684173848c8b4b1154468453388aa253a07bcdeb1a2e0b9c49880f6820b1f841d141039bd634b45b88dff1b66345c6d082e70a662dbc2348df31c122dcc4d681050d0e) (q (ReplayFast.packedGroup 6 0x7042688b7500e20364100881e83032dd426a8347030216a2100c29b0da107fe58f84b0836b37ac6cf81db1be62dc406d8271036907a618981e8836b1a143a58deb0f361a140cac53f0835062e533806c818737ac696810f1be638245b78d1701861a143228005058211842a9418181b2070c17f414d861e0fb2084c3bd16e900ce32880328187043c6f98d171c121a1432283fb09f101c65ba86510da5015e02b841080c32ddc1c3860f146e1ea421c88db101209ac061875080af05d41e58750809f204c51b883916ed00ce26b84c880572dcc01587f516f100ae027802b0ba22ddc3308b788057015c030802b0066345c6f584691be615ec06780771f6a013c6d985a109a22dbc10c8d2d087e3ad42bd8deb027a167422a8ec90b561744781834f16ee38b44ab848d1e86240c46f8f0d0315013e030802b00ae00cc75a8d170af637ac09e80cf08d201dc2ce84551d9216ac6f98db316e2367c23282e7130e164444b894f009e01c43cd8e2c80e33b2475a889712061b5c5bc8f431f6a0c547c186611e0a3c3478c8f930a71013e6ff805708aa3b2475a8deb1a2e15ec067846900ee2dc42328db31b3e0b9c6f989870b22225c716879b12061b5c01580611e8604f42ce85ab129e00cc7da860f09a2272c0908f0f16f23b2478c8d2d16de3e0c2c38f231036162c424828f1f0e203c2a68194806719445ba402b80561fd45bc402b805600cc3308b7880672dd45bc8b77009e38b402b84551e0a3b2475a8d170af637ac067846900ee255c44b864b00561c540308a67146e29445bb886f027a16742d5834f1e8637cc6d984650ba2367c173879b12063c343288fb5062a1fa4533800916ee1ea44d38621070e3e0c2f285e90c9a191c46688db0656265403889670066026c14b859707ce3e4c78c8f230b16212410d8f3103de124c01b88c703022ba41868b09158d013e2e88b7080572de40a6802b035e21745b9402b80c22dd4027802b08ca013c7c9814d089a015c22a8eb51a2e15ec6f5813d019e11a403b859d1c5a255c33d81090fea3b2444b894f1e86018418a8fb51a5a2dbc6f98db31f0617940da805700c22dd4323864d021211940278f93029a113422a8eb51a2e15ec6f5813d019e11a403b859d1c5a255c33d87f51d92225c4a78f43062a3ed46968b6f1b663e0c1c385d1106a367c2a0855504a20aec48189690dae3c3c213884904363c6479141b59e06192c10c843f0f36240c78684271092086c78c8f228057091401541af951608a438f88f4809f3e4c0a6844d00ae115475a8d170af637ac09e80cf08d201dc2ce8e2d12ae19ec08487f51d92225c4a78f43062a3ed46968df31b663e0c2d085a316e2367c1fc84650fd21b143cd8a1312062ba457686d7009e25a478784271092086c78c8f22809f345c5b982bb1132350c6a08b1f073900ae5b8830f02ee175427881050d1219f429a804305e60b8c027802b03f50536782805702121fd46f58d1708d237cc5bb85d116e211947168d2d1b66367c362879b12063c3422a857b019e01dc4ab8eb51d92225c3258387027a167433d894f1e8601845ba83151f6a3e0c7c9864d0c8e06bc0308f8316ee015c22a8d170af637ac067846900ee255c75a8ec9112e3c14325813d0b3a19ec4a78df316e211946968db31b3e1b143cd89031e1a3e4c323864d0b2e05320d7c8350a8205366968b6f1bd6345c5b98dff024215942c58849113a086c2848a531e320b1c2c38201051a128a09ec0cf0a9d042603089de80af015c5ba4103884617ba02bc05700da299c5bc40bf9bd615ec067846900ee37fc6f98e0916e62dc46d98da105ce042476488970b8a3af476885a50de1015e5bc81af100a05344c9860f036a2dc402b8aef140e258c5bb837f03fd015e05f814d036a2dc478c8b731a5a2dbc6ff80570206345c2bd8deb019e11a403b854f050e0c0c71681fd1d7e1ae43e28f431f6a04f43788243089a09fa121cf19062a3e0c7828f0d1f2614e20ffc5cd02a506be0da82450c1e06ba05fc0bf16f106be4a28b70817f05344c98fb5036a3d0c3fa8b71013a16840ff8f93089a0fe45678ad91a2e15ec6f580cf08d238b413c807712ae10bc7648df31b663684173848d0a3a14cc3ef8a6514ba34b45b78b731bfe07f42258ebf0e321bc41878177062a3e0c6f58245035e143c05f8f03079907fe5b885d116ed06d65bc81ff048638b40a68f43036a0b4c7da844d1e3209fe68b857b1bd6033c234827900ee255c2178ec91a5a2dbc7c1817b0a3a14cc2df881b0f3e212433988e50ba23c0a042cb731a5a2dbc6ff80571d92225c0bd808483ff05340ff4243836a053416984651f6a37ac68b84691be615ec06780770a9e36cc6cf82e7130e1644143842f04862de46ff8b731e86345c1738ec91a5a2dbc7c18deb089a38b43cd80f70a3a14cc75f87190de2170c40d879f0ff22122121c14d03ff264c04e8398836b2ddc2e88f05029a0b4c76484651a5a2dbc7da83151f0637ac68b84691be615ec06780770a9e36cc6cf82e7130e1644143842f069e06d45bc8f191e8638b47c9879b0a3a22a42c3853910363c343cf871910920aec2848672836b05344c9809d073105360308650824334b40ff8b6e810b05343dc406180c204845ba84cf010a06d40af85d10dca072c0e681790b522de45b987150fd2) (ReplayFast.packedGroup 6 0xa763fb8832818f1a9456e80c6803f007c34e844281cf0b9c07342918d4a249456e87e9018d0a3e75e8ed111a208ca146c42b07e6056a144c717074109f646f81811e1a087a0e0c195030221241498f930382253413e40f79a5a03da141c9930fd2280c06288530c71031652789250d4a0e6406282288503037c370427f868e1d9c16f425584aa2dd2135cb730dde236428242598c06189c2984255903e0d1c32440df9a2e11a433b89331a8635040a087a101bd031636c82f0813b264c04e402b94120314339802a84872dc43088add1481089638f871b07e5070e5278993038628ca10fc6731e462124106c293040f203c4a685d30ae2095c2388569062a3eb20e1c71b103907062b28604832b26842c541819e32161a0a6c45b0d2101b65b78a670c7d01861068b7880af1d2c0ca40559bd6367c6ff855316e62dc429782ba809b0c9c41d403382ee183c3f0805711fd008e01187f516f100be156834c80572124468853c8047008c015866116f100ae5ba802b005e05dc2d0830f035a081c082402f9bfe3e0c7a1802300562de42268f1908aa3b2468b857b1bd604f4026860f09a2272c0178e2d0666260c75a83050b56033c6cf81db00ee255c44b894f0b7e206c0198fb50186240c75e86f10ce621243cf402f96de0d1c26a8b7909a2183c2dd884507221f0433a880b038200bc0a28143084605243bd80630be2149c3238884809b2dd4015804d02ee06b42d0830f040e0412026cb7516f20132027c30907fd0136716802b00462dc4330860f09a2272c0278eb5006613545b7805d1a5a345c2bd8deb019e367c0ed80770b760c547648f8312ae225c02a8461084606d41288ebd1206207c378804d0846000c5b88661009e2dbc02e844d1e8616ec68b81a316e606bc5a1806d066627ac4d3812d10da105c30e834880ab00ac0118b710cc2183c26889cb16de0d1c26a85bb00aa1c7c399871b0452070425b84b913d6269c4d1812d00f209545b9806102f223c2026c767009901b65b78f190ce62124230800308aa3b242bd80cf1b3e076c13c85ab00ee255c75a8897129e3ed469688450cea0e541668dff0f1a154c1fd855b12d23c3c7918f930435018612284d10c1e1d443f085410a86210202ac66116de0d1c52487af0532269c0e080b70f81013e5b783470e42260c03083330381008e5ba806d1e8600ac2dd80230846052402784d100aa094468b857b1bd6033c5bb85d11b3e076c03b8df3070e0d5c7828ec909aa07140e187671e323ed42d489b90656191c32684a1058e38b46ff827912ae38242d58685069e0c547c1814d070e0c547c18f930a4605a41ee8834829b105c1df8f9302d105262a08597043d01b65ba802b009e00cc7da8b771e322de47a185bb0046015421182511a2e15ec6f580cf0ba2367c0ed807706ae006c7828ec91f0638b413c89570b560d3c03684d509a2108c5bb83870b7606041a3881f0c8e1934154804b0612003419589b90942189c442865f109e087a036cb6f1a561cdc533806d036a240c4728f0d0b0e3c8c40d858b10920a3c7c3880f13a628242b183fb12d2156c2a98dfe809b0ad4026404f96ea00ac01184d5009e2de45bb85bb00aa108c12883870449013e0118243005616ec02a842304a21d9c5bc84d516de207c0d181c316ee0e1c31084d1073e112419582cd053a013c25084a70e3e08a40a689a7145e05220a6c9eb0dfa202c41b8143110a053432687f0848700ac011824284a30e441d68416809f2ddc310804f06ea214420a4061884601544c9806113d60ebc19d424396ea13542118b77070e13a41218b75048a2ddc27484d5084616ec1a3881f05fe0b242f486470c9a0c24025829d0299090e5b78b79044b1c5419e899b10de12ac4d3832b0a3618ba025c2b5009505361228b77070e1884047884d06ea11f416684a10cbe20d442783bb092618d2030c993013a0e6202dc14d16e9008e02d8b7700c23c645bc874b1002008c7a18d170af637ac06785d11b3e076c03b8df308aa3c14764802b1f062dd4716803304f2255c7da85ab069e16fc40d818b1d6a225c325867310920a3c7c3880f1e463c3448186851c1237fa030c0230e2a2ddc31084d1139600ac2dd876502de01845bc805f00ba07dc5b9405b8046016c5bc8b77012a18844cd8807092a08345b9405b96f200ac0118b7509aa266c255805a841b2d0c1cb405b96ee0e1c2dd806109d20cac02d4201844a2dca06cc8e109fd01862688b770c42272c1c38937052e06741c78417056a0eec195402380c203647da8b7709a200ac5b7805d0c423c142dd8ec91f06345c2bd8deb019e2dd471684d5068e008c5bc8f191b3e3d0c0ed807704f2255c217834f08aa13a44e5881f03de07042df8333103608044c987de84033ad444b864b0ce621241478f87101e3c8c7868903018637fa030c02b00c1008e1a3802280c313445b7805d16ee18842dd8b7509aa09141a3802316e213a44e5881f0402176c2f486470c9a070419989eb096e08344d189a516ee1344310830900c2197c38d822904aa066c3a8817916e621b444d420d80e621d2100cb7509aa2ddc274881f09a218844e58347048a0d4c0f4830105fe0c240e187670536023c043847d076224da0e0cb6f00ba2114033825880470914310817700460c3c0d687e1041903665bb8b6f0056))) (q (ReplayFast.packedGroup 6 0x37cc03b8957112e253c00f84551d923ad468b857b1bd604f471683050b56033c234807712ae225c4a78d2d00e23e4c78c8dff02f602142df89030ce6212414982071e463c3c4b4814102ae006c00e846107c60fd41b4859b096e190a00fcd9f05ce229448186d703023c6400f41419bd605043a5891c82af0e1c2d084c482431fa456b819b12a21edc41f8452817f2dd47a186511f6a191c02a84551d922de468b857b1bd6033c03880231f262dc46d0830f03b601dc78c8121100a200c716802504f2255c1d082a90b56171405f851d1e0a253c08e8eb5120609f4529838709a21a0c4a1412180e22dd402a8b711e32345c2bd8deb019e36840ed8077061e3d0c3288fb509d211547648b7900463e4c716802504f2255c1d085ab0b8a14744a780bf1e0a03cc75a890304fa2004018411d95aa070a079c3a7004e0204540899080632dc430983870b9a16842628153006102065278080817f11547648d171b42076c2bd8deb019e09e42d5807712ae171428e894f1e863ed4011844d0cc216fc11281fd1d6a240c4b480bf1e1e087a02ac7f516f1007e7a1844d0ce6212414982071e463c3c3308d2d1bfe3b246cf8b711a2e3ad44b480f3003e0152084c71f03b903ce7a1844d0cc219cc09088491e1e3c8c106407196f22dcc5bb80710e1e3e4c5b98b7900e2042406183151e863e0c5bb844d1e323c0c1848d170af6367c0ed85c716e2198469680f31b66039c457854f1c5a255c143842f069e16fc40d85cf08ca1fa4268892502ae3b2430789cb1bfe1b8416488e5085219cc38c820e81e704245b8830916f23c640ab807116e6367c7a18b770cc234b471680c31f062dd426884c91f6a1fa418a8d170af6076c2e38925089a3b247818f93067622bc39886e1088a10bc07940c38fd62ddc5248b71124a1b8c59a829d15ae030c17783f3079223e40cd811d04d906360c6892e821301c45bc8b7316ee1c3c5bb807102ae2de45b98b751c5a0c8c7da8f430cc234b40c8815716ea0d1c084419183222de43f5830c8323168426883151f06345c2bd84690b8e01c40ab8b7716f2113478c830908aa3b247818f93043217fc222867712ae16ac37080f391ca12ea061cb77166a0eca038c02316f22ddc1328b710fd21564038861b1326181c4c1893b0e5e0a9c1f9819080e32dcc5bc80230512055c48a83091d9211541328b770cc22dc4716828b04920ebc2d884e3089a3c647818d170b0215ec6f580cf04f216ac1a785bf00ee255c7a184651b3e2dd47c98eb5112e192c3398849052603cc31285fb0c5a37fc06189031e1a3c8c407894d0ba6082c2b38563024236cc03881c5104220ec027841481e72ddc5bc844d1e323c0c18484551a2e15ec6f580cf04ca160403b8b7300462dc45248e2d12ae3b2475a88970c9619cc13c85ab069e16fc7a188490526055c3308289051634b423287e91b3e2dd448a8f9305de0f2436384530f7e21ac2038405036a013448181c51e1a36cc79180f3101e25a44a6828e84173e4c105428f8ac6174c2b3820b9f123e5c7d782c304150a2e5bb8b79089a3c647818d170b0215ec6f580cf04f216ac1a785bf00ee255c7a18d9f00463ed41128eb5051e030c6ff426596ea345c2bd8deb019e008c0ab8b7716f2113478c830908aa3b245b98f03051611a403b8f430cc20a2469683231f6a08947168eb504f2255c44b85ab129e16fc14782648517091405b41579a2e15ec14585810b8e153c1a68b71124a1fa45b98b7516ee2de43f5830d1f0638b41a486611a5a29247a186511f6a113478c830908aa3b24781833b115e255c143842f069e16fc40d879f109219cc32588971d6a20a40ab835b056d0a2e68b857b06a611a42e3854f1b662dcc5ba8b7716f20d343f5830d0b4213447c18e2d06921b8c3308d2d14923d0c3288fb5089a3c6418484551d923c0c11c821907121bac33b828b09de22d445b88af1422255c2378287085e0d3c2df881b0f3e2124339864b11ca225c4ec8eb51b422b7435287e914990d4e5ba8b7717be0c2405b430d96ee0c344bd872f0fc90d365bc8b7716ea19847a186511f6a113478c830908aa3b245b98f031f26345c2bd8deb0046033c09e82251d6a0a241a68b7316f22dd4011828916ee19441128eb51a2e15ec6f5813d019e19846968f431f6a2f7c2268f19061211547648f031f2638b418285ab069e16fc05b846900ee255c44b864b0ce6212414982071e463c344818264869b367c2c080770b3a16ac1a785bf1c5a255c44b864b0ce6212414982071e463c3448180c31bfd0a265bb8a4914fa2c8c42e86f31132227c3ef872f0336164c3c740b7861e29240d5828900b60a64519881f134e02da1a4cb27035e208a1a2c93b0e5e207219dcd9f09a2183c4e580231a2e0b242a540e79a2e039a191c4e305750c365bb8b350fb90c263fa8b7885e716bc0a4c44102910a862c682a10b6508964af8225004d0b2626882c904310bc627189c685db0a5c1f542e98ec2057a172c34516e10b8e335812e853b2dc4492829c822b2dc4492871514ce0754191886f0f521fb455987d102290b5e1c8878885a71a9449280c514060d8431c42c98886168c097413188ce02e40cf406d96e21fa45b7871514ce2d0c4a3862301ea01b42928130858f218c433846283c7078c23442bb875e271a156c5a105c9) (q (ReplayFast.packedGroup 6 0x2fe437787090092037c3b0805a81bf0bfc12f8035049e0a6c30f84cb02e6243a05bc6130bf1007e02a8b7108ca2dd4038804309d2184c2fc84491c5a009413f8dff016e010c038802501be2dd417f834b10760c4c0af805516e22de45ba8a1b003d02de78280b705d23ed206fc0551c5a2dc4232804316ea01c427486130bf21124012827f0ec23ed406f8b7500e2010c27486130bf211243b084d100e2010c5bc8a1b00aa2dc45ba83430c5a07a400f40df9e0a37fc05bca1b1a2e01546cf81db1bd637cc6d982e7114a1154764857b0b8e09e42d5807712ae1474299807111ca06045bc80431e8615e405b82331e1a3cbc79885090382123c50e879d049a34b42ad899b149e25a205bcd1703b637ac6f982e7114a240c38c89930cde03da03ac61302e211242fc405596ea01c436e804309d2184c18785f90892054c41d404b860a38b2021cd170af601c45ba80b701be01d404285810b8e367c30684d10bb201f422a8ec9008611943f48f1916f23e0c02589251e8619447da8b731bfe38b40128843088a255c2d5805516e61fac68b8071010a16046cf844909d211943f4892512660cec1738d2d1b661c543ff8113133613543bd84ed025a2d1c59e8a510092048202ac6e10a3a253c02a8add0d9e062c21082cf1412110c696883f0b7e36cc40d84290f3e1c6449f41218f6a0cba042c3870c1a168426f803d053501d606f84551d92010c3f4807116ea02dc78c8b7909a20e1c306804b124a3d0c3288fb50c9a191c5ef8d170af617dc5b987e70fd638b4012812109d213441c3860d0b42166415684df007a21fc0cc81e103e607ac044808507460a5c3008053028a01d2090c5810b8e210c22289570b56044c696833b0dc214744a78055149e264c30886a515ba02041af87070b7226440b081790a46147c4da82b10fbe10941e083d282272dcc3f5813f0f9a04b408b40df8fea2de202acec91d6a225c18a8f831f26240c0b486d71e0a060402a40bf924a20041ac83d90d421e1205bc04b00862dd43288b7916e6016e3f48ad7124a10ac3f588cb025a207438f86990f6620f451c404396ea19343238bdf00e22dc405b84e9007a016c306838709a2168409285990a32137c2a1829b103e066429380890a3e148c1d182970086014c20984b704562414442405b96ea2dc405b803d00e2037c14d81a51e3219445bc8bdf017e3ad422a8ec91a2e15ec6d081db0b8e153c7a18fb500963e4c5b985ff0fd625ec089859d1c5a009408b8f050b56255c696834f00b615ec0ed85c70bfe255c75a84610a961b84481827d1e5e1144477405b80b604846d982e7050104f621587eb12f6045a089c42b01e71fac08940df96ea19445bc807117be2dc405b80bf1d6a11547648d170af636840ed85c71e863ed40258f9316e617fc21587eb1c5a0094096844512ae16ac44b894f1e32044c78280f300b636cc17381210dc2037c696811794ce251c38a86f714661fb435981170e21048675a890304fa1aec0f740f380962dd45bc807117be191c3268b71016e2dcc21587eb02263c1478c84551d92345c2bd8da103b638b422285ab0b8e17fc4ab8651017e3ad444b894f004a3d0c7da8f93140a048405b842300a62dc40218461140a3c6422a8ec90096345c2bd8da103b601c45ba8bdf0c8e19345b98e2d088a16ac2e385ff12ae19445bc80bf1d6a225c4a787eb085604b46ff8f431f6a3e4c40281ad179a254c6d985bd05ce24cc37089030dae06040798f0504fa294c471822b0c1a13442d0807503f617dc0a1850708622212090c08500b636cc17389330dc2240c13e8a5311c6168432f822b08b210c45c24113825a1f7c397819b12d6044c3e940f39e86345c22686610ce634b44248429052622cc10340bf81021c7c08e40b78fea2de2042c30b12b9015640d844d0ce1012e5b9805516f2008c5ba86510c8e19347a180bf0fd203cc00f8f0500962de402a8b750ca2191c32680bf003e3c1401187e901e63ad403884e908aa3b2448a8d170af637ac09e80cf0c260c3c01e8f19010a11a46f980770b3a16ac1a78e2d12ae37fc7048121134e02dc03988150fc104863f480f31d6a3d0c7da8f931102254c53f8a8115da2ba44c88a3302aa12ac521844b0d0a240c13e880111de055a025cf191d92115475a8d170af637ac09e80cf0b0201dc2ce85ab069e008c7168957112e192c0c08df31b3e11943f48fb51f26050403880251c5a1fa456b8fb509d224547c9814b134a268c09081a30ece0b2c193840510f611b433988490526081c7918f0d120605ec3b38e15122e098c0b1804a82f71a147048dfe82971fa403884e91102254c53f8a81107e214c4c884530f6605e40a5816303461dec3b3819905960c9c44941419b660b9c452890304fa3cbc7988a1d1442286450f86c708a62a4454f87bf09fa28f4258846d15da2e1c491840482531a641b087b2816f0e1c2d089090989021648a81ab103e016a00fc0230fd203cc75a846515ae3d0c7da84551d92345c2bd8deb027a033c0388f93089a19841a289a71c5a009400f802315ae0d144d189a5134e1984524855900e213a448a83470b7601740428915016d021609081a304a61c6c4f1876709da0a645328415059604a40338425009e0a5c3d187a50f4207240d48b87083e067c5748188803f0c146d984690b56) (ReplayFast.packedGroup 6 0x37ac02d8da0822f1c5432988df121a3c1434f8a4911863b22088c2930eea044207bc81b109203da089cb77003e2dbc3308b78822325342e9808f04ae04362388315018d039e339808f1092039c12b40f7913a178c06b80c7120d039e44e80c708e1037e39386090f2d03667d7843681af3eb429b40c79f5a060a062cebf0d7102de7da892a811f3ed42b840899f6a15aa03ec94f0b0d01c62da858680ab0d3c2c3404f929e16fa026c54b115d010e49988ae806f1944191403586c62dda018c60716e10026539800880572b6c086401f96e600c403884e916ea00ac27183af0b622de4044801f16f203940158b7500e20914309801f00620c8c5b882d9075e138c2d88ad716f22d0c27487f50fd229f40248981006a00ac00f807100622dd45bc87f513020c8c5b887e9048a184c16c83af0b622b5c5a181a30892035c047839f025a154412c8087059a27ac31683f503521de4193804f0ade18d41518036806b1d842c2804d11da15bc01a8167008621b44d289a3113204b402a899109b62c7437a811109da067c18e817d06ee0ccc13a807d07e9010e5b887e90ade23b453e87f505b227ac3ef8acb07ea069c0cf804302b61c6c450839305b6055402a87570ae900d640f819900b200d41e882d1082e0ccc4f58395067204b2044c60d02be163417481e70fea1fcc353844901ae0ea4291808908b901f6162850480872dc438f8128806f139c23e402b9a2e15ec03884e916ea00c4021801f16f203943068387005601942c085c716e211946cf807d1b660b9c49988af0a9e38b44ab82870fd2249426883150fd60d247828f830fea3ed47a18f9313960b2478c8037034a1dfc09681170b4634b409782d30ade27642368202806f00c40388043003e2de40728b751e3213a43068387005601945b889250fd213444e582c91a2e15ec2c085c708ca367c03e8db305ce24cc457854f1c5a255c14383150fd60d247828f830fea3ed47a18f93056a06640d08037018a08a41428eb5055e268c1c581171a5a276203ec07109d22dd4018802b0ece0d1c26a851080cb00f42d084df033100ae7c980710062010c00f8b7901ca0c545ba8f431f061fac1a48f050fea3b2422a8e2d1a2e15ec4448b430c1a019423484450b560d3c2e3884312ae01f46cf8db3022634b45b880e70dc223940c0881b0b9e11943f489251bfe3c6406b84d11f6a272c1cf82c9059a10a428287191d7e235c0d88ed1005625a204ac09d073101f622484e909a200343f8825b01ae02241c38319119e0e8c28c842300a6148c341851f096e104a032c01f00e200c45ba8b791686010c30680e50892044c69684e9001a3c6426887f10c4e18b406b825b00260c541c387eb06923c147c187f51c5a3ed47a18f931a2e15ec2dd834704aa0c0416f82e116e216040dd833b0506171c42184450e621b8475a838b14a602fc0a488408087007c038803116ea13a40118613048a29f45bc87f50092074451e806511020b6443689a3113204b402a8991163a068c37a82db022213b418e8b87126a248c021875906ee1d2406c827480cb091430984e916e202dc01e830f0f8e06cc0a9881f0536233c043808f073e0464085829704e6046c20c81df03ae0e3c1d24043807a054c3e3403196e6031c18a801f0baa010c2ed85e500fa3e0c68b857b012a367c0ed85c70a9e00c45b8892500e2277c1c38b751e8611547648fb50bd23e4c5bc8b430fd60d2478287e908ca38b406f8a89151602741048229132204b475a8d2d0f661a6451989eb00960cec02f86ab0be61e1425584390b5622bc03284431412120c04d834f12ae0f641bc876d112e051c3258127059a0dcc78c83950ce621144248db30436276435440df812a2dc400f89df0fd22dd40188b790fd62224063892500e20e1c32686470bca1e641578b21163604b43ef83f914ba299420f85a30cd621fc353800702f2150c32f872b0942088a063c031003e2de40728b72812b2dcc038801f16f200c407285d080df020442b403180622dca02acb1716722c52018c01f13be008c53e85eb0bb617942f485d500e201bc00f89df004629f45ba807109d200f41878b7900621fa416c888110da268c096899100a900c600f85d50bd217ac03884e916ea00f4063807109d200c45ba406f96e21fa416c8ad709fa28f4440852b15da269c43689a3025a26440378b7105b2268c4c8812d10da1fa453e81a900fe2de41ca8b4311321c9437a849706e62c7458b8111054e11f4491840506f101be5bc80df11321c94276809500de2c7458b807304ea0c74193837681bf010c00f829700f22de40c9801d16861bd41ca89d107e9031e187808710e21f8205bc30f040a1de4047815280ab068c37a8199022205ac4b0404995da1202021c7f516f100de01189250fd23cbc79880bf144228740018423006e067c063812f0b460f9200fc01f048a2dd200fc455003e010c03884d100462dcc7168d170af62dd430685f9088e1124012827f08d2171c4218957088a02145b884651b66367c17389330dc20c0c50d8ec90a3a253c49287e905d23ed47a18dff1e322de418a8f831f26272c16480490cca11345048f05018e05a2024cd170dae192c4818719031a3c1200fcb7316ea09140218b7500e213a400f802500aa2dc43e187e908a60a745bc87eb12f60a3436380b70892)))) (q (q (ReplayFast.packedGroup 6 0x1446d9806d1b3e07e45b8846504c2038c31b806716f2044c0218957046201240038f83089e3d0c22a8f93062a3c640388ec9085e1fac0118b7100561fa44c184210062184408c824314ba219c017855f02c2273a011ceb5112e008c34f868501ee37fa038c4d10fd218341c384a915de046c109847f0b460f7c35382b30a92069c098406d96f201b45bc85a1008a0c5c003860d070e12a406685fd00e212a40228317019a17f42d0860d10fe13441568129070a07ac03f4071810a22f401e8983140e0ccc2688835055a01f41d18527052e03740298523082501b63308b6e800f2dcc5bb8b79000e10ac07940559e8616ac4728054800f001c5bb866116f1015602a867300e1001e0038b710b4236842278b771c5a01446d98d2d0e4e1b145bc80a10d0a035433f868d09a22924371817700d903564858dfe8143001c5bc80511b6634b406f87271b4207e40338e2d088a17fc4ab83031f260282003c00716ee2dbc3308b78800f001c5bc806700b501be09a807e800f2ddc5bc805108ca113c0338e2d1b6637fc0038d9f03f2044c1b88445121618dc342863d12260c0c7c980a0800f01bc3268b7716f20124066802b0fd20c5c02285a109a2249452486e30c1e05dc11c851707121bac2a485410a8613bc59788b70172283c1518a11058e000c3508937105e0fa43358007047502865bb87f51d920c547c1844d1e063d0c472880d1036173c047825708e2031c44e88491e3219ca037cdff1f062ddc5bc806700a211942278e2d1b663c6418a8f9301aa13440668317008a168413b864900de0cdc1a582fd09e2183c345829f01420cb40458763094a040206acd9f03f2044c1b88445121618dc342863d12262ddc3718a49089a3c0c7a183030db6206c2e7808f04de11c4063889d109219cc46f88e51d6a3b244c982910bc214ec09288a281871fac5248991147d0286066803d042101c640d807080cf138c0338025021901fe020842309b1019e32883af00ce2dc42ca81b90ac21612033cb7316ee2de402880a11d6a10f422a80671d9216ac2278465089a3c0c3288e2d1e8636cc7c982bb062a367c78c81f902261b6c1b886370086255c44b864b0ce6212414985cf1bfe242c342869f12363c8c407894d01ae09bc23880c50d26030c7c1406780a214ec3f48b790e6a298c5bb80a10ca2019c30782ab0eee093c11b866c80cf0ebc2c6841d00a21fa439a865104b616c40af82e905ba0e441be83550876177c21183f707fa139403f819d00ce07b44a388468143264c1d780d516ee163405040d58b1a03541d780a189ae1944050870081ab291406a86510a522dbc0a087e90286091c2968b7915ba044445588a7115a1b240c24143948a03542948b6f02820ebc3288b7309ae29145bc8add05e20444122860f05561ddc127826b068223ea0a0c3af09ae16343288b71037205042c2837d0529050601e8380827f1a8c46a412f8d8a0362094c135026627da092c73d09e5046e5318989148a28ea03ac245022e111c03a410d8ca20c442ee8245021904664c88080822f184c12285f8822b2dcc5b781f704021be2089c5210d89041e0838726822319a45b8410d86f60d9a083c66f1a5902860e681cb0536134c05040f78e4e36cc5b88d9f08ca1b1448540f5819a1ccc3338b6e81d726c44d48a3a81cf151c2a480b91411002e11f800a81c718dc00540df81be18da06cc8770ee21912025c849129a012a03ec4e913c101c62e78849113a023c063847104ad008e486807d0046206c78285cf089a039a036c06d16ed01be0f081f1107501b60c282a3054900260048b7280970a4c0374023921a246c038819501ed007e1c783c680132de4025800913be138c06c801f16de0ebc011801f009600244ef84e316ea0aec036402380460e1c2c6815f16ea1c0c0dd833d0229002600f8b6f0e2a012c5bc86f713362d0c0ea8a6710de294443689a3128e0cc400482350e9a03ac30c86fb020e1e643e684c111a622c40c78023147a1bb206ccb77003e2dbc3308b78818b3ea406c404b81c62dd45bc80c509d2012c00f8b6f0e2a299c07a824515ae2dbc37b83310f261c544a3879500921fa4533899b14a20bec3a6802500ea21ec34d8b3d057d03d601184d104ee2dbc4a386f7067e04fc3e582be80e33c6403840e396e22dd406284e900960094122807481b721dc2c840c596ee007c5b7866116f101be2e98320809b0314325867310920a4c490891b1e46203c4a685d3011e0434137404b809619445ba404b8226115468b857b003e2dbc39b8d2b03c6171c2a78f931e861c544a3806f1f06008c18a84d116f23c6471686f70cc20204533833101ea0bdc07180490f2a1fac7828eb50f263b243f6804b0b561fec21a8b711b3e24940268957112e192c03e881b0b9e023c12b8471018e227442486731e5e3cc42368a1f05c501be00f8b6f128e1c547a184551a2e15ec39b8d2b03c6171c2a78b790fea198404080f500923b247828eb5023216742d5813d1bd6036c00f8b6f16ea2de409e811317be01ba06dcb711b3e11943f4827101b638b42c881b50d3e045c48d81951092044423682e511da065c258406f861e184c00f8b6f0e2a0e1c2688177128616841c387e100de0f62088c69f12363d0c7c98117032a203408841199a2e15ec5b787371a56078c2e38077009a) (q (ReplayFast.packedGroup 6 0x1ca043c66116f101f63188073801220143f4836e8073035c5b8400f96ea003c4ef84d70991003e5bc8b7500122dcc4ef803900e60aac03e834b001d01f65ba89df00122dcc01c8073016a2dbc37b8a670e2a11cc3aa8a3680e703343998b6f10da21ba01ccb7500122dcc04f8039019a1ccc5b789470dee18cc53382be80732dd400489df055600e45b7834b001d00e60048b7313be02d426b809f04ba1bdc53381ed092e003c1ca862d0959003e5ba824513be00241888367039607341558007001e2ddc2b98b770536184c04b8779095200b423e807308f6066405d84c707de00e2032c065001100d64d38395136e064a015c86d0e49003e00789a70012183c188800700fa2aec55f802b034626cc096817911e22dca018c4e30b1a24da007cb790fea039430780090622001c4ef815f075e01f43b089b302f2038c5b78b790b62163400784e3127a0914066803716e2031401889810f5e1d0c3a087470fbe27ac0ff84f707ea107c043829b006903965bc8b730f5e00dc5b882d913be2b5c0048311048a038c5b780cd018a29244c887430e821d1c25f857f04f5038e40c8b78805b00b40a7408f96e2367c04787151a59030e34f80c281bf2de4151811f033d0376188850b0a1a0df434089ab0331036e31286130bce048c0bf409196ee0a6c207408d80120914003846516e20c3c502868900d602342d0809106fa131206bc06b16e213c404640d58b462242069cb730f960e3428040c583760d9a057c00d002a1f5a055ca63147501a614b874e807302a403480ab015e00e2061c455123502fe00384c302a502f65088b73029a1034151405790ee015a05cc7e716860c7a033c06702ea1d42053ca7d1132117a051cb7915de08dc233864e81431ccc3f1400f8396003c009865107a9027e5a18b78812b3ad422a843d0b55024e34087870331023e0878db308ca04ba046c31116e2054c1b74085819e01dc09d89d504c101fe12080bc80f72b8c4e2813e80af37ac2ab80570b2101c66f58609019e1c9c03b8db316e2367c23286c501b501ae30785b680cf028c053405b913a016a032c00716e9013e22a804e805f36cc017405b81ae1a4c062805a80c301ec14d405b88e2095a028c92108aa246a015c65105d1001e5bc802b09522ddc0038b73104e2a2454580c280572de401585a3000e0144022805b134e264c37483e080b70144033800700b6001c0728b7280b72dcc02d806d104d016e5bb84e90c1a0192028c02b00ce001c5b8805100b62abc4138b7280b700ac5b8800700ce01445b9806d104d014656b84d100462b742d180cd16ee01843068387106a0f7c1e7854507b20a7c049847900d61224341812a80572de45b9800700a2269401587eb10550146003807107f201b4015c00716ee00ac4d38993134a268c5bc8b730c2a2dc43f585888057001c5bb84e900ce01c4716805107f229f4306806516e21fa41098ac51d922ba45bc8b7316ee2a2c544844f1bfe3c1422a8f93042e36cc19a8d2d01be17fc4ab80f70d0a0c0c78c804914fa0c547c18a8b1512113c7a18db316e2367c07b84650056016c342864b101a206c2e7867310922274063808904ae02dc7d48693101e3c8c48d869f012a3ad2032cb77070e019404288e880cf2de403f800700e22dbc3308b7116ee22f40338b7880ff2de45b7866100fe001c3f48b6f00e2019c0ea8a6700c20c6c4d1809f16de299c5b981150402251c37b86ad0df21b5417c406196ee0e1c30684a909a2168c1ef86a7079e223c04984790d9a01845b9407f800e03945b9407196f2001c03881b7000e01c44138b7280fb00b41be869480e32ddc274865105d21124474406d835e29241c940679326299c3b789930a5208242d6405b83f2098431b86c50086255c44b81191d6901663a182ea807b12dc115403180b20ed2017cb711b3e1eea011c4af0b3e191c0ec400796e6008c003813d16f1001e003802300622dc45b78b7909d210ac079803d005e06cc0a9829b11d100be003803116e22dbc36e84e9007a12a40668045062e0aa4017816d033100c6011806700b62de2017c08d045e042c0804023800e00bc0118b71117a062c5bc402380a2001c033802f16f2008c18a8db300da367c0fc83710c6e00c478c804908aa3c147c18e2d00e22ba4015807d12ae17fa03ec0e31d9208c42178f931e861b6c40d85cf011e095c23880c7113a2124339864b112e062c75a4071870e12a44a387e900e21f6c533804901a61cfc27387eb0e2a2494276899b072e1fb4528875f167a0482015c4d10fd218341c380e700562794353851310ca168c479407190ca220a036c007070e168426888c8806301440338b79005e1fa44a38aef0d2e1adc45f822d0d6e2bbc4ce86f700921fa410981c715b6205c37d816501da14a459e8186805f008c003860d070e12a45b780cd005e2dc40b68317008a16842fe803d010a23a446d82b509ba040c060402f96f20144696872716de008c7828007089e019c7168db308ca3c6450d802f1b3e1b140188685121637fa018c4d1062a3e4c6d98d2d0e4e038c23280df1b3e1b14021895704623b2422a87e90c1a0e1c7c180550056000c05f402f819a18341c384a9062e01142d084df010a17f426888e9079e0ad4176402b89a21fa4073846d0d4e02e42d1815880472de43308d2d1c5a) (ReplayFast.packedGroup 6 0x134011880b06ca12dc442802d00c61fd4022401d801203341888007102229244cd8364800b00740108005002f01942688043127a183c3b2816f00122dd404f808b056a0c44019817900e600fc02680fd01f618bc15b8747010100160038b79070615141c783ab142e007403284d1008624f430780210eca05e4448859700122dd41888033007202ec0028011009e01cc066803f009a099c1e38a49042a005c5bc800700122dd4188804f019a007403284d1008624f430780210eca29244cd838f070600fc02683c70a8a0eac50b816f0066004407080a9093204ac5b9849b093e0b340e980b1015a003403187d50fea12741998845039e0aa200bc23b0202169c3a3875b0ea624b451b84cd083e1b1c0c780f10dde2dca008cb7500ca013c0398009019a1344307803f009a010c01c8023062224f45bc8007012e12a41c385d109d201f403f857302f2007c0088047008200ec14d8059006a121401585a30b2e005c2438005042a12cc16682bd0ea603c4363401f811204dc09c829f0b2e007c5c2404f96f2001c3308b6e807f0914326862d007d010e0338b75048a002418880431326269c032860f009601340df804f04e5019e0038b790cc22dba027c0fb01f218ba026c0230c1e0ae40478769013d012e1a5864d0c5a09a2022c5bb04a20112021cb75000e2924021404589aa172a021c24500120c4405980650c1e0304021864d00e62b0c44085a315320264067404388aa00240598eb5087a010c0558b7880873b242d580c1048a001c5bc80f51c5a0c44046844d1e3201943078deb1e860d9c39d8b731bfe36cc02185a307f1010e021837d07060e1c28680bf1e0609cc5b88d9f0db6026c0fc811307863e4c130808500ae03644988a110f560132021c00900ca091439d8db309a2183c01f862d014e115475a843d0b5601e4716808d000e2de42268f191bd63d0c18a80cf1f26010c011824500d6021c39c80448087367c0fc811304c2010c02b80d9112e1a7c027890d0ce6012c014891b1e06025c274844900fe034403340cf80462dc40b6806b010e011602282b505720f92060ca7f1502264451940b395aa2dd40398ac3074e2a0408c406996ea0c441228367014e01ac11081e50166232202cc3870952025c309842d0536263406088fc8023025c2548100800f00245bb8065012e188402c84a9070e1cfc008832b000e2dd4122831100fe1dac01a82b500d1001e0048b77000e2dd202cc0cf00122ddc5b88add010201645ba817900f901fe188807e80b31d1c02c40d1856a06f2013c027074e2a0408c40cf80ca00245bb8b75048a1af2036cb75004a01b2063c685135a38ac04689308123212402d408389aa133c150401781a2005404140118022005c04840af802602bc5ba40078622001c0ae402b8f5a00aa05ec0df16ed0226044800881772b5c06a4093800e037201ac0070125003e5ba800f0219006e00d8034816f001c082407f800e01fa053c00f111902960078116813f001c412409d848a003c425408f800e1c32043c00705e901f6003887880f32dd40038deb019e08fc1928db280af37ac02b407584f210ba003c0070011016e007805a80ab003c02a406d801e01d2025c00f00950136007804c80cf003c4c54025801e0092029c00f049100fe00785fa805b003c2fb402980522de2015c199131a2402014cf19089a2442007c065001200ac5bb809716ea0c440ae807f00520274032802b001e00245ba831116ee057404b807f0052091435e839916e100a60048b75062209145bb809702a212a41c3802d0bd20a6c39f83d710fa00ec014803f020100ae0158b74806b006400e83f4805701e4036800f00120194307808716de2de401580350b4601e401c84d1048a019c039808915a22b6c0668311158201f44458aed011e000c211805313d6049c20982cd072a2dcc5bc809f06a20dcc3c68a0f01a5023e268800900ca0c441228033126e069c3f08b7302f224ec39787af0e861d1c478819b09ee1b1c4b986be811304cc09a89dc80f30194307824500122de40158039006a2abc03c85a315ba269c20e8311011205e45b98aaf16f221b4074885d0259022643c870d04e6026c5b9809f113221b458c808916e6168c3078a0f0aee02f426889cb12510226044819d09a2019a044c041084618bc21d8a4b05a901e600483110fc22dcc0bc886d10ba03a4096403596f2003c032824500e60024188860f014a2b0c01a87e116e605e442e88f1025900d60078065010e2dbc03980a51586269c4fd840300122de40158039047a029c716800f001201940438b6f048a01cc5bc802b0072029411e84031d92025456189a71d6a27ec22a8f83089a3c640118f43062237ac6968609019e183c52584a9094a0f14781803503261b6c40d80790c1e0024268806680f33e4c18a838f07ea01e42e780ef081212e414c806f011200245b780cd068e0d745b9408986e201dc4ab88970c9619cc424889d018e022412b80b71f521a4c4078f2312361a7c04781770b42089c3b140a78c1e13444e582970f4e01e2052cb79035e21745b9402b801e01cc5918009005605b40538b728057003c53e8073014a168c561802b16e5029600480a509520a245b940a5801e019403980a500562dca052ca7d0012117c561866301ba029204cc3890a1a0262039c0090622))) (q (ReplayFast.packedGroup 5 0x270a00bc00316ee25c4522898914c611fc03d8011833e02f406d8776801f00045b78b75019a0aac1a58337048a20c40dd8b7300a60ca40058b77148a2de400183af0b621cac0c982d1072a0ccc1b68a11142a21543a38a3680032dcc5bc800b16ee2dd41888b71048a003c008873b06ce031400c8a11142a1b1c0008b7916e2284450a86c70346005c42f87cd0e2a0e6a000c7610002005c5bc885f0f9a196a00bcb7914ce000c5b88ae30d5a0a8c07584be80232de4399899e801f2dd4188824516f2093c050899e80172dd41888b7100fa002c5ba8245004a029403083668017000c5ba86510fd2009a001c00300ca002401c8b748007000c002800916ea19440e280af0105000e00280030ca22dd2001cb73000a138c3078b7916ea09143bb800f16ee00243f480030e6a02d405140039c5a2dd40018eb500ca37fc6f58db3047e119418a80051f26003c5bb8b79089a3c6478180091f063d0c7648037012a367c00886db022601dc32b881b01b2164400e85cf11ca00a40ca809080072dd41228b73001200144c98b79001e2ddc52280f5016a007c06284e30c1e1ddc0838e2d00420d9c6cf80651bd636cc11f807712ae003c5bb8a451bfe2dcc2328315000a3e4c5bc844d1e323c0c0048f831e86044c051858301b224c4764807511ca1b6c005881b1092173c02d802900a2156c1fd853f0e9600c400180170c821d0451b4021801e2ddc522800900ca2dd4034899301e9003e0028009012e2dd403f860f09ae0274007844707ad007e004831116e9002e0058b78803b37ac06c80c280370094007401981720e5a00bc33314ce006c5b740119b3e07e4130808d16e9002e22687f8800b24542688043127a183c0048b75004600fc026804f000a04cc09a808917d6007c00b4005800e2de433080651bd600746d9823f1a5a1c9c03b800b000a00447818b750012010c18884d11f0611540038b79089a3c6418a8dff0cae00bc021800900ca2dd401c804f00de21a400c8021000a004403984d1127a001c3078a49005600b451b833307ea269c519402f80660b04038802f135a0a1c0158ec91f260152016c0090e861d1c3a084ef071208e41f84021803a36cc00280111e062dd4032804f00121344307803f008600e40118f8308aa3c645bc8007062a285c50880211a5a00ac764802d0d8a367c0bb80b70ea203fc03785410a86089c01e875c805b01946f58db3047e34b439380770016023402b828710ee001c2268b731bfe1e740638f9300a900ae3fa8b7880431984003401d96f2001c330806509a2010c49e80050c1e2de45ba804f00ba00740ce800900de087417980cd007e) (q (ReplayFast.packedGroup 3 0x43288225000d0006005800116de07d4002400b96f2299c005806d0001002e4c18b7680032dd4001800100122de400581cd03420472005c0cb16de299c4c18006800300245ba800300162ddc0008651044900060028b7900162ddc5b88b75048a000c19484e300a62dcc0008b6f060e20c406681bb03960aac05a83370696005c5ba824509c600045b7883116e6033405a81bb060e000c0058b7712e229145bc8b7100be003c531823708fe1ac400840178d96005c1d7872b009200642d8819310ce218c4328395054605fc1b68a5d13f900661d78b75060e000c42f88590f9a16f40c98395072206640d189930212) (ReplayFast.packedGroup 2 0xb7900022dbc330800916ee0014271801a800300240008a1b16ea001432880cd048a0ebc19485b10096014c41882ab0ec20cdc16b40018192092c00a800d000a2dd432883110cf20d9c19b834b0ada092c002865100020ebc009800d0652000c029872b012610ea000cb750006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080400000400800020000000000800a00440a0000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080400000400800020000000000800a00440a0000060000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080400000400800020000000000800a00440a0000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 77, 79, 86, 90, 101, 103, 115, 157, 175, 186, 210, 219, 230, 235, 250] 0x4000840080400000400800020000000000800a00440a0000060000000000000 hsat ?_ (by rfl)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
