import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x3783f0600bd1742d05603c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b235c64859)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15629451883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11e80c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12681c)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 2 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2c45782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744a88d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8d6a236)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x120810)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xe3dc024e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2944a835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd45a1246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5983b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xdbdb024a)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x121892)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5388)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235464859)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d459835) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1662ac51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10616d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb824c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbbd702de)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd9dac248)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xcad8e240)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x128820)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2fc588af) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1422744681d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6d66234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44680d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x101147) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10a163) (leaf 0xbfd782ee)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe7dc8250)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1722d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15629c51883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x107145) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdf5b724c)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb9d6c236)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd8daa248)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x20230440841)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc658523e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x5602c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xdc5b124a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a899)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac668cb)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10115f) (leaf 0x11a804)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x123816)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc4581300)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b924c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea35469855)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbcd722e2)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12589a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xcbd9031e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a844))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x124818)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63897)) (.fork (leaf 0x15e2444788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x109147) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xc7d8830e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xc0d7a2f2)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdd5b324a)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23646b859)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x122814)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2844e89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x17a2b45282d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0x129822)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1121bd)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646b899)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629451883) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xd159b244)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11e88c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdedb624c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb956b236)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63d479873)) (.fork (leaf 0x1111a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x120890)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe3dc037e)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5388f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb5563234)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11f88e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcd593242)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe6dc6250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb355f2bc)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb836e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2744681d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbc5712e0)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x10a16f) (leaf 0x12581a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e23c4580f) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xcb58f240)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1288a0)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11b806)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c69897)) (.fork (leaf 0x13e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104147) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc758730c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239452865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6704e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xc05792f0)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xdcdb2362)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c23646b899)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))) (.fork (.fork (leaf 0x104177) (leaf 0xe7dc838e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c678af)) (.fork (leaf 0x16629c51883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f23c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b736c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba35469855)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba56d236)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1d239434865)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd95ab248)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xca58d240)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xe45c1380)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc59837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbf57723a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a859)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1de3ac678cb)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb4561234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x123896)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xc4d82302)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x121812)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5250)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa25449815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x124898)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2444788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc8589310)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b3364)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x122894)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1298a2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x254a20cc8190419105e51b86a515c61a7220ac6ff03a5104e2988ac70a5d104645d88a905cd103e0878212881728d43028ad70c05101e4f289e91495101645d829f05c9100e0c78212880321ac57f886487ff071c10943fd94761f4457987ce876f1bbc1db43fb8e96273447243f9829e08321fbca370cf627b434d43f5903e0832143c28714750f5633d8a3e8797088420343c5860a28ea1deca350dde17841da43bb878a28fa1dcc73f0f5d0ede45484e70a610ed651a845312ca18121d9c86302de21a21d7ca3713de1a6a1d6c2190ce6164c2c543ab83ce075a1d3c5b30c690e7e3af8862873321ac5788868872f17441ab43898fc21f6c109438793d628fa1b9ca3908a21f843d9437186520db61f983c086bf22f44618a4a86bb0fd44fd8a3686b321c41ac435b85520aac100435990ea084a1abc5b30b150d5631f8ad30c710d4e3ff8803041906a651b81ad150e06a21a8c7d514750a9e150829d04010a9615382a504010d3e76d8eea849b093468d434d849a34621a4c24d1a2d0d1e1268d14868b09346894315985630d2184cc2b18650bf66158c3085f730ac61742f9985630b211ac235184d0bce11a8c2485c308d461142df846a308216dc235183d08e611c8c0885af08e460342bd8472301215cc23918050abe11c8c00855b002c5fc429384ae2e9a147c25717490a3612b8ba28517095c5d0428381222e12121c24316e90a061218b72848f091c5b34259848e2d9211bcb5704b208dc5a4427d84b22d1211dca2d047503e651680f884cf27ac132c7611205098e2b78571149509863a3891511d1097e3a389150ef1097669687631a5d093668780011a21090651a860b1562182211fcb7d16fe01b211ccbfd04322ffa11acc1b0b723072114cc0b14fe3032113cc37187204be09785d91469031e5f58be914ee2f0204bc0c717a9002e0058be517aa0894005823d04ae2f9404b8b97174e2ee4005825701222f9404b8be7179a2f3c5e08bb5174a09745ca4225975629d45d6409797aa2e345358b8e8017097c04b8257175208f45cd824d1716090c5bd8229044e08d411c823f044a002c7748ee71615002e0058b18844b0894593423f847e2cc211cc239167d08d611a8b4e844f089c5af422984822db204bc257047a02441218247177a2efc5d68ba7172e2e645c78b8716ea2d9c130823704522d1c5a48b43166e025c59a426196ae151c5a9425f84ae08f40488bd117a62f0412d8bb9174e2e6412ecb8516fa29945bf425b97822eac5378bac84b309645998215166909661148b3684af2e7410d8b9e847b02441268b888123095c12c823d046e08a45ac8b5b16a62d1c5a48b43166e024459a4259848e2da212bc24316ed0936126824704822daa126c24316f1091e5b0800316c5090e5b7821716e10906113823d16b9089e11a8227169908d611c8235167908e611f8239165d08fe11f82411dce3b94584424180162c5a11fc225164908f611382371695089e11a8227167508d611c8235165908e611c823d1dca3b8c583423d80162c5211cc225164508de11382291671089e11a8227165508d611a82371dc63b84582423780162c4a11ac225164108a61138b29045208d476f8edd160108d60058b0e8453089458e4227844e08a47708edf160508a60058b10844f2c7c112ca311635002e5168b0c80130024557800a84470024556800a84430024555800a843f0024554800a843b0024550800a800f002454a800a800b001452d80068437001452b80068007001452a8006800300045298002843300045288002842f00045278002842b00045268002842728cc5178a46842328c45168a44841b28bc5198a42840328b45188a4083e7289c00541f19402002a0f7c9950015078e4c8800a838f1ddc00341c58eea001a0e1c773000d069e3b88006831f1dbc003418d8eda001a0c0c76b000d05be3b4800682db1d9c003415b8eca001a0a7c7370005051e399800282771cc400141358e5e000a08dc72700150466392800a822f161400141158b06000a089c57f000504462688006821f133c0034105899a001a081c4cb000d0406264800681ff131c00340fd898a001a074c4c3000d0396260800681c712fc00340e1891a000a06fc48b00050376243800281b3121400340d38906001a064c481000d030e23f8006818311ec00340bf88f2001a05ec477000d02ee23a8006817311cc00340b7887e000a051c43d0005027e21c8002812f10dc0014091886a000a047c00708620012046c007085a0012045c00708520012044c003084e0002043c003084a0002042c00308460002041c00308420002040c003083e000203fc003083a000203ec419001101ee208800880ef1014004407584ce0012039c265000901c6114800080df089c000406b844a0002032c11b0009018608c800480b70394000405981c6000202bc0e100010156048800480a7023c0024051811a0012025c08b0009011e04480048087021c002403f810a0012018c05b000900be02c8004805b015c002402b80aa0012014c0310001009e0168000804b00ac000402380520002010c0270001007e0028025000d00760028023000d006e0028021000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x298c0c441d5841604840ea413b90420fd206ac785041900e626d889e806f221c4408212806b1c4c25440278f0e2522012c3890f65008e20c89b6804300dc01a8039000600940138023042a035401084cd118a04ea071c7870f5d008651c8037146a259401380d5005e008401a8039004628e42088025006e28d421b84130006038a239cc71190910ee65c81b7197510862e883a681c7100c4f584a508762b0c071842110d910ee4f5845910ce232c3b18286885b27ac40c875f084721b4561886681ab00dc01a8039000600940138023042a0354467813a8843120c109413b947228d451f8965080a11cc2018415081610842118403147204ec1cc80e304261cec3c387ae884716541064421896e03841cc43fd81be0454106414f8ec2261c1fe413b947204ec0a787ae882f28dc38c84b50cfe10ca06ac037146a28e44b280d5146e12ec38c89ef119e0854216886900060ecc1098111082e15840118025007200dc51a842114760c14215855909b2108c243442d946e27bc40c8419084a16c434d4421919e28dc38c84bb0841108e37f81d2884328dc210843b0845108651b89ef076621a443182130eb6044421286a08803176c1dbc5950b15035601b8a351472259406a42558b66240a06ac421076e233c06a8a3b060a0c0c17f897b006e00940118021006a00e40178003004e085412a872103a1095651c8a35085a10dc205806d1476095451a84370816140445788b908ea11ec28882a301ba084c2eb86070c8a1924203842f149621fc43687510b2a083212ac4030bae181c322864904aa10dc51c84830802111423e89e913ca292c1118a051392289223ec86d0832044c0e8820308fa18d212ac21301c61284200825503a2167c14281fb03a60e3c0f48a4907c613da281ca350c3a189c30344f7836a061223ec53f0a8e14ca222c7ed09ed10b651a84370816140c10980e308b2165420c4421919e035451d8305060600dc0128023004200d401c8a39146a009c0178003042a259451a8437082611d415188b9115e108425885d70c0e1914324840710d2220c525871f085618742174421946a10dc2098475054622e445782130842175c30386450c92101c2224421842628d421b840b082611d415188b9115e11f42eb86070c8a192421684b7084214342a485068a1b101c51d842f149621fc43682550ea20a1410683a3022618d2283c5410a71108629f85470a710ede06a8a3b0046009401a80370072000c0138215076e233c1828303146a28e44b2871309b214441098a350ba610dc51c86070c8a192428384850806120c2b384210a1a101a210c86d103212a21dbc0d51476008c0128035006e28d421b80391472000c0138215060e0c0c20983b709b222bc45c881d0a7215942b089650841144607180ff0ab114361118a07144a266c3714507946a10dc2e986070c8a22bc45c847505461082281c47d13d61d6420c81131205087e749821f1d2911f64f58759076621b41ff890c88431c4c51a85d30c0e084c3248407084211164c287590a1a292a210c4070842292c43f886d0ea212a2210ca11145103560118025006e28d421b8039004e108400180d5146a28e44b28a350ba6181c3228649147211bc467871309b2140c10987550a0e263423e88af117211d42038a4b103a143206ac0d51306233c51c846f0889108651c80030842081410484790962260c467846f0889108601280230842074221bc6ef0dfe074a06ac8cf01c610dc06a81d08a1b21fc436450788de233c38984d9088a140e07180ff0abd111610983890eaa1dfc3ec4421806e28d451c80350072000c01380230dde174c4678421076e1c4c26c88af117214e42b285610546259430382130c921d54203886d10fe292c0048a1108890ffe07e83fe89ff080c0e844f98ebe240a27bc56711a911ae3b089eb08d51056377841489a323141cc44cf93762b944e044cd85ce2a7417144cb8bae2532264cda71b79131e2eb89830efe2532262ce19043a386a261c98312a5127e75a849e89832a7c1e444bf8d4a28da255c31f078512a637784d91436178421a86e2894b204c40e82e2890313fc287848108fd10f621e8ebe893f10f475e44979226244452543ad8ba216cc1d6449185fe2922247c7890f5d1236389872103a1122e2408558891328e40d381c50f59121e51a86130c46181a242c6ef09b214ca241ca3902b605b43d64437886e11e439081d088f71404288847b09032adc2ad447f89fe143c2ac447d94720e243bf87b08807040c201447b8a0214442ac44038806084a211ca37084619f41d7447991a211bc2154433886628da23bc4d5092511d645d88a905c90ede1db842111760b92239c40508421054209446b8832218a201ca390806070c3d6445f8cda162a22ec3df078d11664f583990766040c10944038206100a22ac6450c92292a1b3ce5d06ce397a222c98d1451110e51c87af15e61eb221fc883149510f675c82211d75108e51b841913de108a21dc5b1083110e630e8619085510de2378428886b1a0c340820c886727b42db869a8833206c20c44318a0e146c2ac442f941e28a2216c649080e0ecc109442b8aa62b1c2aa44298e2613642a944278222084a212c67f0cfa0832211c69b10c619fc33e875b0419108637784d90a61107e2708530880b22a4202441d8bae)) (q (ReplayFast.packedGroup 6 0x15f474685871d0515f610f8e96869b0d342c48e16869b131471243498692162470a4349898a388a1a3c3470b1238421a3c4c51c3d0bf617e834704ba34e21a3c58f1a8d0bf62c68d5485f70bec17e825d1a6d0bf62c78d4485f716346a942e185c20bec12e8d3485f7163c6a142e18b1a354216fc2df05c2097469942e18b1e350216fc58d1a9d093612682df0b5e33fa16fc5911a190ae61a682b90b5e33f215cc5911a150a2e1a4828b0b5e33ea145c5911a110a061a382810b5e33e2140c5911a0d09f613e82fd013a304c170427d844e30fa12cc25905f60b7c15c8c1084b3089c61e423f851615f411f828104b209f42cc46738b2e19cc2c54573860e0d9410684690ae50f163c4878f0efe0f14171405d842e01e402e46b783ca03d40c4460b825a0ab2111c223140a28922cfc21700be0172073c219063a03b40734579946a191c2bc4095842e025403c805c8a3f28d44af859f0c15146e0d880f10a3e146a290c2150ae50ede10c83b6890f085c02e447d8a4228fa217c9111226121c23e4109843204cc08480e680130024217414f829e28ea359c21708ed1ac60f381da84bf001412f435784320d5a1cbc219072d0dc61b88a3e8d572fac2b48be88d4b14cc55f853882ab074c54581d682a728d40a98a7b02a9024e10d809287930f2451f43c1878228fa351c6a3146d1a7e34f8a368d431a8451b469d8d3a28da34dc0070e5518363068a348d33000439c46958442280a349c0050ef11a463e78a3a881b088c20644d38436134a115c00104551a3e10e88d48d131edc51c466b8f6a28e2330c7d71475197e3e88a3a8cbb1f4c51d465b8432039a32cc21700b900ce10a803282b3056451a415782ae28d22c5c2190b1506ae0d58a368c13182451a46558f5a28e2302c6051469194e3d78a388ca3088c512464f8f6628e2144c289147509fe13f8a3a8c9b26ec51f4643937e28fa31fc0091451172e4db8a3e8927270451f43c3937228fa15ec3c3147d0a3610b8492848f28d42eb89650c11089651a864912d2182204ec2bd013a2fcc5f4856917d502762e5828d17aa08941468bd50b9602741238bc7175e0a2c2be823f050209642cc827d1682297c5a1422597822f141128246813b2eac04e8bac8c7308140ee46379baa00dc6eb415182a228d2313c26b04e60802056ca3f13da19ec29d40ab815a02ac10046078dd6129c29a448588a61212301cc6b0c9631b2191c3230401106e004841a888308543c0846d088117fe1aa8647042517664bd85cf929e2bd44a345998b322d52146c28d17b916162c28eae8b9b161475645cb851a2f7a11fc23f170115f62be8b908b9325cc4a745c78f6228e22e2c0b10afd0e860c38a8103150e3e1d0838f1491170e744897d1d1515fe10b82a10afd170665c86b1197516fe6ea88771bad16f615382f705d516ee32b81770426001410845af99ea082467945ad998e332465c8cbb195e2a4465345ab9b061f8c6c245a98d3628da2d3c2e314da0bb22d2c35b0799168e05781dc8b4321cc4378a4a86db0db451f459b85e20bfc176453d946e12ec1d744fb873a04941bd43158f1a112c3d743078bba178c106420984121c7451b42ad83d6074a14dc305060e12ec2a9428f8b6e18d2142c12d03a50a0e4bd83a684b711bc2388257850a28ea11ec5f10be6083211cc215088108d62f685e7041903de07b859f146908a651c877f12ba1eda04bc95d0a5d02466c1829b1b09002e114859b062a08d41218c1904720a3c141800b012208f412b8bf917d22fec5d5825b012e2eb45f584fb16fd025e5c28b99012e2eb45f5853d171d025e5d38b95174a2eec5e6809717c10a0e1418bb5055a031c5e4428f855a031c1478bcd17c6002c5fd459b844e310a114cc5718aa166c6228229188d166e1218c1505e60c2416bc2271881090e16b859b051a2f8c121828f179d166e5fb828d17ba2f545fa8beb14f22fa2146c24317962f2412d8247846e2ec2121c23705062eda11bc28d0b36168412182470b3208da2d0c23f1705166e2be8b928b332d4c2388b508b2334040038d028b1f34ec0028d3c8b1b352451c858d1a9209c46a5458d94761e0c6a545899c16233c706458794723a044b88e7e8b0b3aac1f08ea88b073b2c1118ecc85273b4c0048ed4851f0a0c5dd82930afa08f45cb4283851e160c11f82828b0715f45ca41a5834a28da2becb8d097a2e3a2bbcbe917d615f42bb82128b0335f46c88d931b0636146bb8a9b1ad90fde51b85b70e1e0fda2bfc06300b915ee51c84531152110a2bcc44d0c1915d64a78af7129115ce26b8447088115c6280856f89aa135c10645518efe153e4ae894c8a9b1f8c51c454b874e08322a2c6390a830364109453f91d22bac475453b947e26dc57e89be835b06b451b452f92922b644a843c7878e28fa295ca3f13d626da294c6071469149e3bf8a3887c327441f08a3e8a03155c28085238ac6084a290c9cd1381147e53381888a3706c4078818a8a3304f410281d08a2f0f8c0da818686cb1e4c3cb820c86c70d8c1b282108a270cd419982008a230dfc1c28a488a1b28ec46782888a0f1fc43fd82128a03155c072855289ef0f6c18f83cc87ff21b41ff8862895306cc10844878af215ec525447d9226244448a82130ae615d4525447b9cba246472f441192ba1e1c4a443f5830a) (q (ReplayFast.packedGroup 6 0x224e0c881868247080c091486393de0d9e25d886284b339a473583671c92394211bce511cc9031e11b80c704b120261c48808912335846bb416b98d605ac6364835906a14a242ac855146d197651d87e10cb9223e3478a4a911b0d6421183990eb212c4109488b896e0832444c6bd042522064d18948906720cc304487385ae0c22424c28f0b6e2122438cc6b0cae31b2437c8bf149521b66488c9890d703d40c1486187ba0f3242fccb90d7a32ea42ec9651291216e13782690401131e4b284c690af34743a68d1e90ab12cc43481110d41214643680fd10c521362db897b051e212605e863c8d531aa4424484b8b160832424c6af149521166e68de29087023404580bf0a892106105812382720742026c04d02450946128822a8fe71fcc1ac8868907f08140e8483d94760e2410987550cc11fce56284b30fe520ee17b82e4906f1d1c327483592b2258c525437392de0dca32ec65d147520ce565852890633954734482b860a169a414c2cd0421209e38d8715087a1c7416b849f061107560f581d48d5b1ab4109482585d22a64172481f8ba21754106480b993232ba32ec65d15da28ec232898306a120262e38ae70c9d197651d846513061972403c46f029d103e25d88690766103c2ac422994720e2410987470451201635684b30d411fc646587f08ff7000410647f386b2084c3aa886c8fe312ec237855281a728e422785c70f9a034c55e85368fdb029c17b82e88fd7074454481d68fd315745618556818728e44ae874b0ca6030c34447e7889e158c29b47e592ba1f123f1c561096215623efca3f0faf0f7c15e44fb870613ea3eaca3908a625bc32947d3896e0a321c6c38d06f51f462eb85ef055a28d23e7ca370b6e12ec4fa85a88f831bbc3e047cd81a6030c29947c78ac2128429a47c58f2a1eb23cfc79f146d1f0e05080a504011f062e986e28f7f12bc2b0855e8f7b112411c47bb8bd2179410647b9825208023dbc20303b91ed6348865d02da15122efc5df0bb608323d9c44b04711ec6100811f81d6047c32d47af8946158429a47ad91da1d1c10941a791d6069c47247a98e821a623d0c5e10dc51e7e25786ad097f12fc56a86a08ee3029c3b84795922a084a3c9c3df07c20f0a191c3210645048e01d80a5024600ca3c8c22f04551e3e083865a8ef30cc4197820082c7058c0b382108eef01a41614775864e1dce1ed83cc8ee3080c0f5812103b91d6e275828c8e4b09d413b82008e0f1d6c34c47058fe228e2381ce610af91c0671c8e528de338e472643479c5638041a346e99bb637ba372c2df1b951b6e6d88dca8db336c46e246cf9b12367a365cd5d1ae516466ae8d788b1b16442c646c5997e334a360ccbf19b11ae664a8caa8ceb325465842f985f23212113c22718c516ee6258c628b5f089c62e458f989631722c4c5871cc61c1c72545878b0a1c1c72745858b0e16143828e2c8b0f162471d45858b0a0d1c3818e028b0b0d143808df0868b0d143788ddc868b0b7c3748dc685bf0b7c3728db285bf0a0436d8da0850309742d78d8a84bb09742c78d7484bb097414082df068a349212ec25d1abd0a062c182810db233aa2c1c4770d9e335223bc45f0d96330222fc4450d8a32b2222c4450d82325a222c2f90d72321a17cc2db05f231ca16dc22705b6317a113c2af044e313210ec8af043a1112185c8cf061510260b985ba8803179410c85b30b2e117a1d4c81b0932085c33a84b708ed0c4e10c868108010c461898310848b0ea412242d388120b4a07dc40901f508de11b872484b308dc5ec82590b0e2fc2157c237055e160c5ed421f843e1612390c21f0e411c6e38d87208edf396c737476d9cb239ba3b5ce5b1cd91da672c8e6c8ecf38cc72347659c6639123aecdf706991d4e6e98de88e9f37446f447459ba6379a3a1cdd11bcd1ce66d38dbe8e6f35fc6ca47359b023652399cd811b2d1cc617e8d68849b337c126472f99c20932396ccb719951cae65b8ccc8e533234650400b801631fa393c00b18f91c965ec82ae846f1c9411b8bb28e4b2ebc5e342939d860a4a184cec105250bce7618ec685af3b04763409d813a319a13ec09d18c9002e04e800b18d1090e13e8c4e813b1c9416b830905e602741218c168e4b09f4629472384fa3142149cec5052510f675b843c8b0b3a9c2c247219d4a16122e6cea30b991c7675085cc843f39f410f471b9cf6087a2ccce790b311c5673b85988afb39d42be470b9ce615f2383ce370b131c14714434d9c120d321a4ce070691131670284c50b12384a262c4c51c411c1638187051bfe16247074705898a3872381cded0e033764378cdc30dd336bc372cd9d0db7361c2d7cd710b1f09746ad42fd9a560bf217dcd2905f50b8669382e08b1b348c16f425d868a16342c78d2104ba34c22c7c58f1a7d16362c68d4c849b33c412642b999de0ae2145cced051516466748280868b1b641a2859119ce16bc67b45918b22341236cccd10d9f32f4365cca90d8b324c360cc830d7331bc17ccc5b05b7089c62442af97de0962113c587044e0be416d8c0f17da0aba113c2271875161e5eb8583975e2f0a11fcb43047d0d3e5a0823e85270d3c14985831da10a4e1498ed8869f0d3c2c385831d9d161e1498ed6843f087c74885871d0d087e10f8e9a8b33166474785871d09166610f8e988afb) (ReplayFast.packedGroup 6 0xf9c3bb400993020022278c5d509e122c64d08a3e8fa30c6c45b4231845e08c23adc5eb0fa11c1e40c8706893b19bc24e875a862b0c5451c426b84d622c24dec78d137911062258440953b0f844d183c68b771c8c2dd492f925e28da54dc79b0f32083254bc9eb09252a564b2818c95271d2c4ae8652951702bc4124a8981521962543ca3f0a260af2542c9cd147d2a0e273870f0cf61f024ceca3f100227ac4ce48b1865622c21a4cdf5069107a60f481df14912a0610682350b62199c5364a7f817214da53ec779116129e651c896508a6194a53bc80113de21a253ac0b3040129ce4008a3e94df029c0624a6d8b2e162a4dec467137908e6233823894d706041094a698eb221341094a6584121faa531c325064e080252fc7730eea0c941004a5d860a0bba52dc0b10cb115c61068209040a119c2b8476583ca061a3aec74b0fa90a663ae8764852b0a5414c8a4880870b6c17c847302d6316201fc03f0086061a11dc74d0475274e6ef84c593a637cc2624925924a397a029c05100aa061a023c04700a6061a52cc535156214da52bc6470425295633c867704190b3e6ea82cf1bad0a666c182991b090a566c28d83052a294e51d85ab147115366c18a9b1b090a662a6829914751ba6374834681ab1e2c06a4a51946e12cc35e86a115a21a7a527c5e712f6253a274c4e9175a031c5ea897f01322f04157426592f20992516c4e1093219a45164783824e04ac100427184e228ec3c18a38949b28d422986ff0c09291e03a8210948b060c0258188948728dc65285c1148332bc6614963946a114c4b1471f81621c922c0c5811295002638f8008895306c42544a3d853e0f7c1e6498b814e262a519ca3711e6103a518ca37097219fc1d74a2f902220541064a2d902a12e414645ad999216b46528cae94571e54485447d93d611f24b5c85f042511062ea8440884f1a8421388668ddb274472046518dda25ac3284a298cf627bc4e1474d8e9a28e2513c7110b51241e4868ad3120d28964e68a2094471bbc0758a349443239c56688ec942f03bc0c146998ebe1a62460c9cf1385053e460814e942703ac0fa818294231e143d44a0d92f628263c4841c940f25944a94a03930e099a500c9eb138527fe17b82a3104927f64f685ca93f70df41c6417398d631b40b981770421148e2b0852293f3060c0308186895728fc1ed84aa93e7137429a49e387ba22524efc2a71075276e1ef82c293b322bc45c8a4a904f170c4134587923e389c11f8857069e161a3aec91f0eb90d1e713891f068d1c0e2e187028e17170c3854585869e389c48f823f10ae161472944c5923e1312391c34f0e45163642b858c85c3215c1704477869e08fc23b8cd885f7215c17d473190ae1cc213ec34f04f9090e1a78242844f08fc1a78226813b0d3c04e42df847e215c1a782df1b8909761a78857047e097222fc34f047e117a140c23f069e215c1408d9e8b5f08fc1a785ae8b070d3c11f858293ab08fc1a7847719a50be61a7823f05f10b6e1a7823f05b50abe1a7823f055d031e1a7823f018d11161a7823f088a32c2394c00b0e511b961a78857047e1b9238dc5c30e35087e2e1821e8e43170c39045998b86166238ac5c30e291d9e71387668ecb389c3b24349923e0d221a6c91f1bf20d324e9ce271c5d27467138e30938f042c32d46b1840a1ac24e0c6eb135900b60a8802d02ad26fe0998137040106ae08681aa8473135c2f68238937b135c2f687bc937704f409f8200937310ec663495592aa256c5254999811a11842804579946a15e42268647133126de1bc8e70935b1c4c2f586e2901b2034407820c934327b44cec9cd0c99183651a860d13332b342944997947611bc4c38690932b32e40e08cba932725ec4a74991943605524c7ca3f0cf627bc2e5498d8966219a4c5c1e702a9262609382ac930b28dc4f685b70d4525fe5f5856917d125f65d584dd175925b609c8969840607624b3c7490425258e37c860491ff397447f8e5e92b3081404c81d692af08fc1a782db0c0611ca4a8c8c1113d252e6b78d93126b35dc499cd571ac1247621e871d093e2472497c69d15ba16a20f7c77b0f0208320f1c1e303de242a496c0a703ce0552494c77f1299246e4ae89508e4f233c46084cc80170d3c393892918b2248448d800a925309f4005492182d631121a7cc0b01ee303211fca39047e115c1a7485790ae28e248fcdfd114e37ea48ecec90525246e121809c89db13b425a828c922f04b43d9c39506f513c627884670f6524163018c469203029c41d40418082008401948ff925a084a0eac09903a906060c0890a91f7070c0b68864900b201451b4253845622c41298a3b13061a4247bc03b0065155605e80c90aa923ce2ac80bb0aa523c651c82130f5a1d1c0e2868891df28fc4f7864c91c7158c22787e711ab2af429948d38aca159c52547ef94721fbc4ab868891a31584257855c9193084c2318500918f158425785588d6712d4359441d92ca1072461c139117b082c0e848bb946a25bc2ce840a8447258411148b7845e22c245aca3b130611bc348418d8b8e063432948b1849e08aa455c1c302da219a118c23111ca257451c48a7917628e22b6c4bb085506060c08902879f0f3c1e6456b8ada15ac525483794720e2441b8212914b27ac44648a18522084244ac3f30799)))) (q (q (ReplayFast.packedGroup 6 0x7f6057884083bf07f40ef81d8931b21d44c645738b2a15ca41fc0af107d113651a8647089a14a2570cc5915c10306060853496e719ec0f281d296e3179c2d88a6c96df1d845ae45a38416168a570c5af15c12db61a385990e060d3e10f85cd069d2d0e4ae877f12a52b764008adc95c311cc48280428c7f233431f4ac38fc6084a3dcc49b0d651d263a487b88caf195c109432d81d60cb24e8c713050125f665c81bd1975255e291899908c2247e561855c90e703ac32d47d7947e0a7c3eb48578436084a413c359108d1dbe0e08a3882a3296429b845702a10f3e1f583ce84a7232c129471d83c207ec0ec434f887a127c43943479c92394457043458e3a127a151cb430edd010e640897d008508fe151897d190227441a38857047e0d3c1a28dee8b8732044be89568b132d0c4134587990225f415189d10b0d15f61518c8112fa27442e1834f1c4e247c42b823f0b1215f22c2c2a3190225f44e885848d9f0a8c367447792fa320423b473985461ce2264c2a30991089e4be822685bf0a8c4be8c8113a20b7a22fc97d1902117a2d7c97d0b5d160e4be8c810b0527564be8c8113a90be64be8c8105f10b6e4be82da818f25f40634473990211ca222cc8112fa1112394cc810e51002e640800b191a328a372c2a3190225f44e886e4887b2d0c21e449f9686127a5b5c2a31b452da66408c8a96cf32046444b6585463692261c5eb12ba286c3bf84c296c708f44a94945928a2504371483d9476232c231883c96c31d844864b5f860a02bc17140ed81da196a5aec9f5155122d646588b496b702ac17148c9943e139c371428189b2232c3f188c884bb3204151897d04ba1b3c2a68280923b2d0c390891c96b310ec6524b57822a2392003c00714912d566628c910d712d4e4af85e112911b06360828a96a325c44a44b4f81de2bba5a6c77907992d2e4af8af8969325744a44b4788a2084a5a2c0f515dd15366b6854d1add2d0e75889f71d650a8e6cc82a31b3516b665a85ac968328fc50d8642838314d45598538837b07040de8210937328dc6538cb313712cfe51f83db053e0af259eca3f053e12aa382cd830e0a36123c5ca3f0f160f0259dc6ed1ca9132e4b284ca967317ac2ec47b9922a23b2098c1310f712cde362858c944324545104b3582da07144834a41992210ec64c8a409667081405787ea838f0f740c4416f82de071c4834b318eb2241c597c1c708452cb6182809b05cd0bae182809b05d52cae51d839d04da09fa594c8a9114e0bb2593c0af02452c964be8bd512fe0b6a591c4a903590abe4be82ae95cb326c6578ae4964311bc46587d8963f26846bd4b1d85ee026c1744b1b8f0e1e341064b1980da060a551c95d11d91e2e55183c6855f25fc15744f18f1613c23dbc1390f6d2be64a78af912991e964bd894c8f471e8c3d2853095e32424578890a8aab11841418355041a12dc2aa4b1781ee03d447247cf946e1c643e74b1583ca0a12589c28b1986335a588c05b0349076e0f281da961f16dc4874b0d840a0762028c2c300a20b22073c10b01cd0a2e4e8828a8b1b27442c642b993a20ae2397c9d10e5d09364e8824c84bb274412e428193a20a02585c9ed15512c264e288d2960f136c454889e92e325c451c4b05940a283c469476f9c920bf472a876f104e11ec7344b0384060742580c3d708192bf60f287b68b0335f42c04afb81ea0794031818295ef28fc50e88130b952bce26c86eb0dc521b666385ad0b8221b2577c3e703052bae1f089cf03052b9e23384e28cc731ac3318c6c95cb10ec66147f18e321fc2571c7190b6e1a9a570c47b1cc922866c18d850122228256ec9cd14010d7e322864906bd2b5e002821295a706c40c44ad1831206140fc8acd80da14c2565c20903b10a3e233828e8ba31e543ac890c836b020404285d10b2a16c442541af836a06bc5244ac9802a003c1ad4993872a264a283cd830a0e3612562c5b50b150da64bd8369129d2ac651f881d0b951ebe5128ab10f5d274667281f919c502764e8809d151e318204ec09d18f12a3e6358c6d151e3162271c4e30f792b0614f883a957f0794057812d0c712af61f089cd058d0cb619689c6957712ec479424b849608aa473c78912f625744a944ef947e0a943eb44eb91ce2ba4475416989d613bc106416582d205945244093886a270a023c89b04e20b9201fc2110952019c0238053007e024a55cc13903b905ae62385bb146a31d463b816b18b2163a55ac0a703d6074a557c30510b61332556c1e503a52aae38884d90ab11e8650d871109b21e8243dc4d90dc50e7e40c839e887f21ec21f4aa98b6e25ec4814aa780d2060a290c0830a412a860f380a703a52a7e51c87410fa90a3e38c828e944b128c2b0853692cf1e54512896695230cac19686fe94fb232c2b64a758312299e533818a94e3019c108479b815e230a290c3070a411e6665c81bd19751d9e3cc879b08491cb60e98a7103b11cae396872b197232ec6598ca71522329207fc53301fe14c2210c987084104260778108869b2f544be80c685c30d343b3428b85160b8213ec27d18f1274604e8c7a8ecf27443b342fd93a2390a17dc2fb10ae0bf46b549c185f6359a4d0c2fb1ac91bfe0588a7483f307e437f8a348027004c53e441d92f610724c0c1e703ad22de26c89c08eef09a414e88b68bab) (q (ReplayFast.packedGroup 6 0x62260ec8b308a6110a43dc6ef10f528ce4b7859507f520c609c837a8b0335842c08d7d16d21ccc6e687390ea620c223eca3f100211f2492c8cf060a28ca0dfc5b90a7d06ee0df81bb042120ae2ca860487a70ca41e947f98ff2292a2fcc9251cb9154e136882a809f11c40278552835728dc1f981aa87eb16ec3018b9a836306c41fa45f78bf217dc4724b5b860a2d6a60dca3908a6259458d86529833233c44643f581e60fd260bc1b70d352d8e4ae8b6295ab330c15c41bd95ae06f2484c90d15aa24222daca3713ea16d25f3c9a117cd305622785630a65304e2b480c4897f12fc51b46a189761a82608c05304212e9e0fc8532930b113c29948499b221ce22e0cb370b822e9a3f3ca370b6e21242d487e70d4510ce51b89ed0b6e10cc4c288490fcf03a43f34c0f90be26542044c0d947225744a64b9f9142086c28348c983ca2e7a2a7cb1b0a9d1f9e0c08212869715bc3f342f3870603d41f3834a85270bcc14947e18dd62322279ca1f09e61f82605c4a30f29302646588c6962b0cd41998b14900f28ec4658806932f28ec3b088cb132d11b623684e2962b1bfc58a4c0784062f1252ec09b14b930164e08d7a9807043c2454c01825a2a825ffc7bb109504a6094887297fb27ac1ae845c97f702ac52e4bf9957e2f52251c4a310ea211a196c129065912be6b18d5717650fde3898a3707ee16dc42489ed095e29aa5fbc5b703012d864f58b6085af0b5c1844bdb8b6e2f6a5fac75912052fce37f89d497e323144634bef889208324c6caed13192fb63eb8aa508b92fa6063858e97cf35ec5f2cd9116d12f8e6e086d88cb30aa415586ff175901e603c865888bb0a7c22e4969824225a25f0c3df00d2061a5efcb370b210f4e1f483d297bb19945794a7d88de1c6453e45a38242168a382cd571765195e62c8c47146a2e545d987050522195a5edc9f50ec2240a5d1cc91193219d45d14bd99b9e378a0bacc6b02ea31b25d9c591172a2dac2d58d6f0d95195e32b845f166d2e9e648845f166e2d642c64409881231aa5cbc12717312dde10b87788f4307944398b968d67021c03f86b28e5f1bbc3d041b5811219f40da4109863a042217dc72f05f5093612682fa8e631cbc3984b65849a1cc2179c43d05e50b5e21e82d68e732d9439c4b7196ca36ea5b4cb651b7109f613e8b68813b02745b442b999ba0ae25b3cc7716cd2b9e50d8b768127286c04949cb974e28fa4b8c9cb147d22d645a8a3a8eef17a4573452180fe1482009c00f0025199e3338b7086d325c41b4431b86361dda07cc0f701f1290e5d98a4295cb2b945214b1d853e2c722dac5b50a7d025602f8094979b100458d4aaf853e0bdc4124a27979a2aba29fca370976289a089caf1022614fa5ebc2130f2a09840898af097a710bc347849684930f7415e422b849208aa02ec06300b92bf6388828085473a7c15149d582422bf22c6c9d50b192f4637986e7092d20c614c8de310612f3e66186c097672ecc5724bcd80f215fa133c5b304cd0a8e6e78de306920b8415184c51bbe2f2e6e08dc895bb286c56e495781ee060a254c08d12ad11de00284a8851711dc1454bc98b6629aa5e3c95d0e96239257ac66b15ea195234fca370b6a199c34f4bc583ca0762463c4bb13ea231c2ac88f30f2a24343ac85229773146c1ef803e970307940ec491f85ee0a9c41247e1918a2e023ecc4b109a519ce2d986728a03148c48f850088cb1f8423287d890d70f7443541c783ca28fc1ee81c7177228fc05880b314c60f240c982bd03b2049c1ad4bc396362df41064bb98fd6074c0c9812702560d6c3c549e788e619d24e5ca051396124a01cca190f12231401c434f8e2a1c2c1a7436594760d945dc495593ce25525dfc9f50ebe2aa25dec56f177712dc2454bb994761d8445a4bb7946e27d425d87190b6e24ba0b5c16b16cd2dae6c78b6a97672ecc6614bb58a4615bc29b479f8f3e084a5d9c5c1194d2ec64ae8af88d8b1b142c64baf92ba1e923fdc7fb0dfd2eb63c181d297572f046238a3517aa25fc0214757922a1d5c4864ba985fa39520f0c1e103b92e9e5318b3e8d8b173436240c1818214c21a6c20303f207620eac34d055e07545e04ba59aee2e525d1ca430876330a5d0ca1b12f617ac2e74b9f86620cbc5cb4b9d846a173a523ccdb0571071e07a81c6806300c45234b9b98ea2d9a5ccc0eb138d10262048c6c972f1bfc0e94b959b1a2daa5c9c58f08e51ac604c86b09723257448d8adb12992e1e3bf8b8694f7061453d8186971f11cc64d45cd88e61ae224fc5cd093d152e11a854a971b36345b58db48523360c1488d8497171d2c5514b55909229aa32bcc6b18da05cc10d86569487326c6528a43195e2d5248eccd7051520c61a487690dda395473487151239054e51a8167005e054a2c1c5830b1916263b486ed106216222d1c1e50b4522f605788bc9713113c2e34b87970e25e456d891a970f25e42a84b8583ca1cb25c1c5e1140d18e604c81e70c712e064518789113d127625b849c96ff355c12e43d387a60f22367c6cb0d9d2df639f869894d327d45348aa88cd3199c334820c96f711c401948358b2a15ba359c4250d65115651a845510691086237842096f3081405781d096ef10d44d64a078efe281a3d0c67b0f412dd633e858b8b62162a2ffc21308c217fa420c7590845) (ReplayFast.packedGroup 6 0xde451d832b03a50ade7388667146e204c0918939128226bc51c8013146a207415b845312ca206440d823508ea12940c685c7119e0d5c0fc81d7041208142a285710b2a0edc309824086af08d451c8a3512ca0ed42ca816c865715cc52642b7814e20ec55042399472004c51a89651032206c11a859308a6083458d823884a739c413a822f04a5096e3b1825482c7286c45b401397e6204c73888b5147609b40b18819103608d451c8667146e2bfc40e89bd0832086409681e50b36096c40e88131ce222d451d826d10322fcc51c89bd0b36206c20c82350cce28dc57f8a1b0e26136421a8af318ca0adc40c8a39137a199c51b84351436206c11a871315e6318c57f8c6510f6207473888b5147609b40f2812d083208640b186ff065639c45f98a39137a13643338a37083222d451d826d15fe20741998c730ba209544298523000226f44f5897b091612c425b8235041a16cc33983df03ca004c035822d112a31745dc4013937a000425b820d0b6608d425889eb001225ec0098255121628ac128884f1222244c230899906661c4c3868b9d12d22764502863b01b22f4a195c64312da0e54548824f049600bc01f42b7894a0b944678303184a26641ab81e5025a07740fd8c63043209b423b832b04d61ecc15b85170a2111de23b80630402010401f8005042511de10c87650322121c1008213008211da1abc97b1791096e5e281d30e3a082410380b50dfe0564637826b070a0dfc28881af07c605dc11889a506ad05de07b85970311056612a85d112f60e9c4298461158500be389823512f631042d983a70c7a03dc12d8177005e05625f9c8131ce222d451d881d18e125b64bd88d78b66310446b890a916b199c51b88b5157e39c2133c98304cd22d6738846f119622d442c842b085208240968bc4916b232c2378a390efe260c0b18819103608d47388b210fb62744096854504122f122a2c42b096215120b1c96d02c628ec51c877f0cce28dc738846f119622d442c8abf0855058e4b68667146e206440d823514722bfc40e89bd0832086463a810d1ce20e741368203024a301c4ea8bf303ca286c21a8a9104962bcc6328c63007e005c022816298eb28e4738881d102631c44de841912da04943338a3715fe09542d9897b10a621642158461180e13643f18a2a92db39c40928667146e1c4c60347ab84da014227dc31f09f51e9e2918c5a8d1707e44b646878d161a1c0e043638f560e243d380fe85e70c5c108836304660bca639c3f3147920a66eb82cf10511746047808d12f617422adc523042612c42ad4c6f95221eca540ca570c1105b61068b1b0ade11240c685230a65056e0ad816d0c9d1c7e38f80b101661bfc19187908b2728d42c98962907726dc41d466798de2a0410484191036206421282350b1603dc2d8853d032a199c0da8a3503ca29d2333c6670831245e18b826d122d31c61368b5e950331bc20c881b1032109411a858b01ee16c457f8719097614f43538a81036a28d46398bc5036e07946384c739ce204b40da8a3498e3286c63281889713019c0c2422994720e243bf8b890451092e116824a95672acc32744e38f1a08f42714ab983ce2ae2637c9bd14711ff61ef829f058513ce3fe84f285d706bc0c442c9863e25e4494405185ee0baa018c05100620b22634ca350dde174c2bc4b23964628da3e4c7630f9209fa0d4c4bd0351319e50d89ac8d5328dc3548665097d21762f0885c8ea7373c3a982990ed21c6c14983450e2a39a472a86ed06922f2c6f243978b2a0e5a632c3e107be190a631c1e50a35143651d88cf0a1a29841434c5f949214441c64c5d800628aa62dc6a50a7214cc03688a70585315e09980ef0f1d31564ae852e98a72e6c301816a9727316451a8c450c062e4a553c1e707be2a9a442c3df13f109564bd825490fb21f44428a4a8d331d0434c44ed8cfe13b2628c0a7155d313e4c38b20941325ec50442df94760e54127827e847f0b7c374823f189b16fc6d64c4b8d020d5a381c6f10e050a2e145891c9893378426248c18ce22302621c0ff14ad2ffe2dc8bfe988316cc5ff43bb877628fa61fca390e96123e51c895d091d30f60fc81eb0a612f6e2f78af992f62be2436cc99137232d44364055930e2f6a025c05500960b125a5c12f169530ee1388789099930e646788c505d1290e1388445969228e2145c2af0e4631845cd8c9b088a290c145460f88a625bc3074a5d85ee297261bc8b3094530d64698aaa8b1b329c2c64c3394361072256c4ad051905ce0b98603146927f651f867b13f930c633d85ca985f03dc1de4c2d947e2864409852a985719c41564c2794761dfc4bc8c26807322a44098038985328fc4f58af684471bcc4e48222984f28ec3b088cb0d212e8e14f8ab096b3079c4ac4473992228dc653843b05bd0a2e157872318c22e6c2c784731746324422f828b16b21b0248bc383122d0d761ae83f3146e12ec2574c25919e0c143f14639937618e2228c4510c190eee1f983ba8ff3035458347f58fea1fe23e0c7130f81308e229852897870d4c5e1441b86060fc420d47cb8ec61f2c13f48f386b62d6a43bca3f13d6124a257c8f3081d058e092816302c10a4643b842281232e542578291012225f459b482b88a620aa3aeca3911661d7451c435986b221041094c21946e295429f4c1f832e))) (q (ReplayFast.packedGroup 6 0x12dc05b805b034a06b41d8817f05851afe4f08749094e23b424b850101721e5435f87d880b716e402d8a6d0ff521f64ae8a3890f31b7c3d247d184e20dd445b86df175e28e232dc5610ac6234c4eb87e48647235c51f4225844a0c8c51f8325064e1bfa19ec87d1bad0c8e058822501660c8c51c8a1b16710b7619e8343030500b607a802c81e703cc56942498ac6113c62d40718bc221ea014c07100520802112c225147106fe32d878f037d089611282dd049208943e88a3b04da286c59c43b991660ee23e8c7d11436089416e82488fa30894138880704da17ac43c465d894207021dbc96f0b3a258a112cb3f076e28e405784f514761dfc32e8983044914fe40d87d2876f17ac0b1853f1436073c27a81c9014e28e4559806d03821bbc51a80f5076e229c53b83830bb10ede0b181c909ea14fc0538a39156601b40e086c715721b0c05787d102c6072427a81cf0a7e029c51c8ab300da070436386ef146a2ae407a86c31436086407685b90a7a0edc4de87bc8fa327ac37f8001045e1f44128803905da233c2ac8557096e119c12a820c9573286c40e829f0a552ace1f38b45185e060a530ca35077a1cbc07b8a6095632b245584a9386361bfa29fc0b3152615842b181cf0a7e1bfc153822f063609444f585610ac61e54483453f81da27ac2dc853f021625ec535453f946e19ec29f4a93947228d43778a1b09ea26b43418681163630ca43ac4530c091f662b088750fb12a3605c86a494ef054451c4a618f1e28da521c449152528ae51f8a1b0a56134c363843507c21124566818294272e4451c4a07919e12ec55540ef81de271a3a9c20d03de11b22c0cd6f1af61ccc6d684c91aae28e46b08581129635dc6ea8dd716d2221c3a989bf9b6a141c5ca46a38d4603a42d449b781ee03d4205454193ee27ac3c544898caa12242a04773853e1dca45dcc1d147120ce51a84531175106e230864706a90e6e103839b0835053e51a8b47106501262388049029d26be4fb83c890af215c0b9499f8bae26364bd894e8eaf25e43ab4833946a175c52b8832930f18dc00183f492ab27dc4f783c0927328bc34c48eb80d2221246bc9cf078519ae574866a858308cc16682c0834f257c0d343bb947e0f6c18c83ba916b0f8444a829e91271e0c15644ff937e13fa447c97916c121e64bc894690c327ac2698adf0b95217e2628be31bc121761368802909f12cc43a89ef1002263453b483b8392061a414c5d715f1208650d885c90070a7c52e47ff88de261c1d347cb893207023e4ca3915661a223deca3f083214aa129c2af04a5170e1f38b888087170c0218a348493092451f40fd822203f434e479d8f021ef23b2c43b10be28da35bc3dd0d6d1c1626d88c50915053e0a78a3a8d7b07e437581d28103020446b427d84fa31ac04e8243188e31145468c6c828304bc0a0416d82da28e2345c0a71571199e0408c4085f30ca4639428b85f20a2a048c0911475058e33881628c871bbc34544e380fe138a265c31f12f6132a308c26d1485088e45c82228bd304b45ed459389b21f021e9c3d3147d11b62f4846c88bb117451f457397da28fa2b8c71117b913063ff8b7c878328fc26083c0878728fc3218aff0785133e2678a3e8a8b09c43e445358bca312a276c82109d9146646787ca809b09bc02641bd8d7a06f224ec80309390fd64148dd482d70fd40b544d3952e28fa256c083011228fc4f58022894b007c00d817282a314d40fc8150890f25e45a1447787c2273c0348a12851325942eb894c80570a24015827e88eb12542564439983e21ca1dbc3dd10c2079460f436787c226a415e43578e0a28e215bcc31147d09de4fa836684cf2724584425b92e6292a129cae1172508e63ca88e8846328ec1438a61051102d64aa890c802702d43338a37102639c451c8013146a259440c881b046a2074229823118e202bc102805d1476260c19583b50472286c5c14239815e39c451c85190e4a11d44708442846302d411c8013146a28e43338a3715fe207440c8e71137a106410c803506ae096c0fc82191ce21dfc465846f04ce0c5c12986ff086e075c4dd8209046215fa12dca3b04ee1bfc38f822f04d6096a13bce7104da07e41f3843703ae0ddc13b89bb045e09ac15b4357802628d440c8a39137a106440d82350b2a0ed2195c1f90dde075a15bc25104a909de03188930afd08c625e842a844b232c237855b0eaa1f6c59041199306281a05ac013146a206440d8235147202d450d8713137a10d443d40b59472004c51a881b103202d42ca89bd041902d63338a37002628d440e8a3906ae09dc40c881b046a28e40098a3512ca114c57f80af137a02d420c82190b2a1bfc12083b5044a046437e8231134a27141db86110c2a184c31f832b0a0108c651c8013146a259440c881b046a16541208aff103a39c40d382310a46295c258848b10a6232c15b825486af09dc40c881b046a25942298aff149a09041da822503ae074c08c86fd040a26dc23a84a5137a233c20c800906ae26941cb435791ca23ac0d3852314ae12c421f84810872134c4a981f10f3a223a195ca4b043b21e445f821c856f09ac51d42779032206c11a8a39002628d44b289af133e09dc05789bd016a10642ca83b7034e090430886130a0109de7388a39002628d44b28819103608d415b826d04ee) (q (ReplayFast.packedGroup 6 0x1cbc0118501140e28d43088471172e28e410082df17410fde0578afc87630fcc51e43a5943628a21b5c9150eb200a44aa897b0b6e243a16ac2130d5a12cc35342c580521f5a14bc0f701d6181213dc67b00521f5a125cab10496319401f427984e209d4222402394361b5c2f885f30045047e51f83f30781041e083811e84af00044f584351562319401f8231845a08aa0d6c0eb087106a625486330c5e1e5457840d5841a035449c417b8e8e084a0a8c47b1c9238d46e0858080df18cc3178af080b718cc3f44029805201bc51f8a1b1472257402d86d712f6254a02dc05b147222bc118806f147e088c0148a1b014e13d40e483c3138a2bac036853f013e12b45b18973035100a602d80a700de13d40e4815102f600a40d68a3884731f045d541ad947e286c04f895d044622bc3c3878d086a0f0c3de89c515d617c403685c90353099c52586e7038105460378a3f14362a4449e89eb14721e1c3c68435078614ac3de881b0101016e51c806f147e286c02d83e107861a0c3408b1b09a61ddc20c405b80de28fc50d805b0dae17c42f987bc80b7072402d8a390462060c036895d035201bc51f8a1b014e073c27a81ad12a605444f5809f12e6099c1e184930d8e1a0420c8449082508c6112895d00de28fc07b83fb005106b61b58b50835328e405384f50392016c0378a3f143606a423e802913d61e1c3c68a2b086a1ef440d896d078506a60378a3f14362a4459c8a3882f728fc50d8801139a21da05ac5630da21b1c546850080eb1d5c140406f816202cc3bc8bfd0ba225ec05880b307be144c2918a39014e016c11284f50392013c0e0806d030603dc0148839178d013e36486cd0b9d012e1388a12806312c429187e3093a23345e881c1147100a605980b10062144c01486cd167228e2014ca390bd6016c07b83bd01e208944ae80b5014e06b402c80b3054e02c401486ff00d601bc018851309ea013c3898a3b0b360f7c0e4804b00b603dc1de80f1044a257405a80a7035a016405982a7016200a437f806b00de00c428984f5009e28ec2cd81c91672286c22e83f1035201b40bd8bae809728dc25d823900da1ff40c382c505aa0bd40258077046201d4108802b052e25ec1d28a490b9e06e436e84be847309840e08522835328ec1ef87fd030e0b1416a82f5035e08c414b8075007d05ee0e087a30ac6158411c404f970e28e2018c1ad015e016437f806f00d60004058802901660a9c05a81cf039a13d451f8a1b04f22a4413d86c90d861b1c018857512ba28e2018c6ef146a03c451f8a1b07860f8407b84f514760e8c51c8b490b9e1e3401882d504fe11c43f4850f0a7e23f4425403194760e8c07b82ed0586233c036817b0a7e00c412b8471009e0a6c0d4427b947228fc50d827b147e286c36b85f10be61ef213dcb490f1a2b9a13cca3f143602bc4f582790eae0a043698487147109e60d684f5044a02d405380af00b202cc15380b100521bfc000806f076228ec07b8a3912ba098438984a9184a084a018c03104f609e40b08a39137a2ffa1d8ca3f143603dc17688a71472257413082830a560f0c40d823d076214d458d43b1938a088c4ae8a1b013e2d244a98b2b12e611c413387e90d861c2460a8a4b117e156a141ca1b0d021a0c58d897b16c506b602c8a39143e231401c8789147e02cc05886ff160e144c0008815047a04d206fcb1b18a902de51f8681185102d62f580b5016602c45488779147e286c2ec8a38816b25ec2f5805b09ea072405980b1014e02bc05a86dd0d9a286c51f8513016e1c4c06f85230ba22ff206fc4a917fa17441098495038228e205bc0b70a4617445fe40b787be28e45c8854f03821e1c333806d12ad02d605784f50e2612a405880b312f617ac04f80b5015e13d438984a9016225ec2f582190b661ffc14186ff00522bc451d847100de1e54612827f06de176451c40b5876201fc25b80b70d8e1ef4289842f093a02d205bc08700fe027c38980b1016625ec2f584f50dc62b9c06f8a3f0a26253c4ad80b70aca06b21d8c0af013e016c27a8713095202c4059897b0bd607241d885eb0a26176451c43b1947e27ac1fb85d10a02084c29184670fc61ef420c820d117e1b1c24980010ebe0f844e486ff121a240c02c84970c260ec224ec567117e156205ac6e717a202d2217c7590426148c08984748763305c0c4417f984a084a02dc05b0dba1b5c0bf85d9147106b62b38523085e1d6405a41a591da2b3c47440b5816a253a0bfc05b0ce228fc19a83330dfd04d63c4895d1291016e02d8a1f116d016e05980b100b6144c51f89cf13d62d0202dc05b116d044e42c88530ab102de05384f50edd027e4f8871712ee18fa02dc0b10166089450d8a0b142a28fc3bc887d10f224dc02d85610ac610bc14f85230eb224344fb8a9d0fca28e202dc87d10f224dc05880b3143628fc3bc8a1514161b5436f80af014e1bac11284f500b6127430386a5115a027c35f8135104620bc1068a6d022623d447c842280b721f443c8937016202cc50d8a3f0ef21b5436f80af014e1f443758225039a13d414f805b114e1f1c4f98533147212642278bd70a9d016e176805b119e01ac3f18559118e155c37f84bd096e02dc10c8b11041a27dc3af890d09521e5202dc29f016202cc3bc80af0fa2073427a82ed119e15644638557097a) (ReplayFast.packedGroup 6 0x28fc14f83c683630ca448341ad98e20aa447941ab87ce06c20d3ca4912320f2a074c0e9020a122a0cbc319112905f609680af16e62afc51b417983f6081c524416f82f2192c51a416783ce075a0b2ca3f14360ada0b0ca3908a62a520acc16502c1055e6598cc682a7259461141518f123152086ca3b1ada16ac5d2410b92f6242a083c0f714ce05da025c26d0095040e359820c8183198c42b40b594362d4a049cc910876160a046c523076101d61f08069058501964bd8b0e80c31e54484405b8f122d8a022c9cd171500c607b88e8805f1e541098747154500a63ac816f166a097a011cc0309a100160d68a370052073c0e68005004600bc51f836d07e606ac1e4817d138e0aa437f402f835a28dc0118029143600bc36b85f10be610644f58030805f008c002802f14760e8c05880b3143606b451b810d0052073c0e681c90c221c4c0b18045015e13d41128029035a008c3898005146e073c36386830d020dac4e381a71732016c28f404590f628d428d87b113d6092c022816702c1016e30f8500806b018403281568063172c45a89c2805f130c51c4023844a00140d68ca7146e00a471a84f50392029c0578bc117aa0abc4bf8723013a089c0058c53193e1cac4dc8023005e02346488a4108761f5c15c89eb05f600c440088131032004c6f580350fae206440d823d00b62f04157897f17aa1c8c1138c53148210ec64887d7136a08e435c86c1138237044098deb100236b400989eb0c6e11ec72480930d861bbc03a8a351ade146c51c8d7b173e1ccc4a584c916d21d0c6e682991bc61da41a486ed1caa39a438a821f05ae127c3858e651ca238f42628ddf1b9236d45ca8d771aae3582049cc670fad016e51d8487147100d674e803504ca18ac03a40359472355c4d0805b015e029c5d589bd0069016e35c86c102a100c601487d7000a06b451b81cf09ea024c018878f1446319a018c0af004600a404687d7035a28dc08380c11476029c27a802f012627ac4e180b5013e02c400281cf03921bfc000885b00b61b4c11e842f0061016e3eb80c1147627ac4e1809f00b61b0c3778a3500621d8c3ac82510426140411687e3184a11c45dc850d04fe0da40a9405b98ce1f5a018c9eb0846016c48a8795020600c202dc90d12e6099c02d40c193d6232c447876107fd024e0148107035a28dc3eb802f000a073c36b86830d0226a406086ff13d6000404980011472257458d84e30c66254a083c0290fae00bc00281ad146e073c29580c10dfe00041418a388183041c5308a38816b00a43eb80b3000a06b451b81cf054e041c5308a38811b058c01487d68103218451f402f8052286c3eb402380521f5c05784f500461b442544023815e286c4f584f5044a00a40d68a37014e02045e082af12fe2f54391822718a6027464f89b900161cac653823915ca0ae417d8023143627ac5d184f5005206b451b80a7000602c40598005039202d4017806d018202d4017806d13d6286c001808d015e029c00281ad146e00a40e784f50392206c40c823d1472305424388e30d8606fc51d88850a021bfc308845b04ad030650088c107c22bac44283cd107603dc01f81971472286c60a83bd0d921ec42438279045a08ac51d40239d3a008c616852b064637ac0098c9108761ae436089c11472121c0a840b5800a13d401480a7015e020450d816313d62e8c001808d015e029c0d68a370052073c27a81c918ca02d436186ef037e0a042808a350dfe28ec22d851b04d2095a05ac8a70ac6000c05a844f147102d629c8c5b00da22141638073007d020604680b5133a2b7414f87de805f023427a80a7015e0304361856314fe1402002c02909ea02bc04084f5015e1c4c25485eb035a28dc01481cf023e286c0858029035a28dc08f8159044a13d40578005035a28dc014811f02c6286c05985eb039e072430881a70dfe0a9c000824f147225742618993005e058c50d871300fe206c25b868315ce00d43e98793146a11fc28d88cf005600fa017c9bd06d610d401a8a350a360a5c57f802f04950a5e01481ad146e047c50d8793112a14aa0acca3b098628e2085c2810a02084c51d8471184a18440ac89c7021621cc07b829682b31bfc16f8ba11471020604085d113ee27ac1e040818e2612a428082130e26119c4bd85eb147225743eb89eb074a056404280890d02020404943a5943610644a98787074a2c6a1d8c6eb0cb90e9621a8474852f0ef451c41a7823e17ac4e3810b144621cc0d380f718ce28d44d2899b12be0a5c2238ae70e7a1d4459788e886d71bfc0008a3916361ddc10641a7938e042c43980f7034e28d20e2c1c50f910b1643980eb183d09ee40988170fbd06fe51181be84b721d451a41ad84f606b43e74223943628fa05fc0bf0cc106b6057836b014e148c16283b10052255413d84f50392286c5d18a390446096c0d686c90be217cc0e0841900da0e9446083e1088a0f320d6c4f504f600a44aa82c5076202bc053836b0a460fdc51d8a0714362e8c51c822304b61cbc51a80b10166073c0e486110ae22ca46328a3d033606b40c4883b040203dc0368001158a14fc21c44458336061a21ccbef0a6d096e50d84bb15562334388849d0046263c1e186e3022627143738bd104b624221d8c36b058a00a44aa84f507ee28ec05980b1015e286c1d887110a46))))) (q (q (q (ReplayFast.packedGroup 6 0x26e412641a98c6206a2113c42f044d15666c98b688aaf364c5b8453f9b261ce229acd9116e114be4e08d7c84bf268412f42b9998a0ae2294ccc5123909f613e8c9c8a4b09f464f400b84fa002a04ec09d1939148604e8c9e8a3f02740054043808619d228ec0430d71143e0218c9a855f0abc2dd450d855e1c8a063c0c70b75016e50f805a83ab19b40ea41498bb605220a2c145147d039e3c180e689eb287454140518f12014202fc26d00bd041e2cb810689db2a5c51f42b780360ada1dcc3b9147101d64e6807489d30c1450344e393ba1942076c32701d9134e4f589ae89a3204c4ff44c18632278a249c67d158902460488a3887ef0fdc51f40e381c628e20b5c80f02d5027e50a809e890f1e1c260447f8106138a236c78108d911a64628a2f113d116e2b48a6e888f1e144088698888b1df44a8436b83d60daa126ca47049910e62eb896514321e244a4443393061542206c797081910be0638722881b11a42904157946e329c21d815687f312ec4fa8ae287ef286c4fe43e583ca074a1e0c45f0781058651a8a3901fe058410943cb900227343a58c36879316cc50143a7874e16cc31e80bd14d50f062e0858c875f1e644c3405184e21dfc0288a3a874b2bd451c43938b0a161c733438b8e06127a1b6c121180e00144ea433d947e0a943ef40e181c20fe205fc0bf0d2103fe22980fe85b32ca4242426986a630da12bc81d147d09061ef83290799082e5ca8b6b0a9a1b2a0fbc97b086507562f28af2831728dc38c85b10a7905ae33f87b8829b28e44b7883682970f940fb82f50819039e073820082931a04389887a828b27bc21285ca81af235429b40a984e209b44cb405d81520172068c305015e0a7c17740cd94322822065ca3512be0902062c335066602aa04dc25f1aae268202fc27118aa28e2027c04f188e1bbc06281cd0e46031c1578bd5178203340278c47018a073439182af1782149402f86ef09d2311430085fd0bea034427682ad025a026c50c80ca81a3013c62380c5039a1c8c1578bc1018e2f5437786f9188a07e451f872d02922a9a066cb59146d032e3b3852e8137286404d40c580be013c6238c450bf631b45cd86ef12fe04840ea8723018a013c6228c470dde048460340c5946e12ec5c28bd50e0a089c28e8bc0813725242c58a9a80bf013c6238c450bf631b45cd86ef12fe033404d8a3b009e311c3778c4503f202bc06281cd0e460abc5e080d704d22604556878301a2032c0a5805f0b3e0b6453740d7813628ec18280af099903365ea80c70e460734113812115422f02062c1211179026e0278c470dde03140278c47188a17ec6368b9b0dde25fc090809b17820abc3918227117a2f52062c1cd0e46031c1578bd51782147428480cd16b228da04dcc470dde311428e85090242301c0668a36809f090c0b582af1782013c51f80c5146a031c5ea809b0a1214740fc80d70dd62a845998127146e0eac32c80d10b3e033451d825681af090c0b582af1782013c0628a3501ae1b1c0a2833d0f9d05163668b391471035e51f82af17822a840ea8c5918c22e6c6358145154d0316377892d0399013e0b580c717aa0abc5e0809b06da013c06b816b018e2f541578bc1018a142428e80cd16b228da06bc9ff14750336237871904550316027881b103220741b6816b055e2f040638bd501ae1c4c03486ef146a0bdc04d85090a3a07e417487ab019a28ec062846f007628e41158753146e086404a87250725035e50d881910361eec40e80d70c22014206bca1b1032206c51d8983173a28e2027c36d02d6031c5ea82af1782026c121804f071628d41058c5918c22e6c3058c6d18d628d40638bd5055e2f0404d85090a3a07e4375871305ee01a41d280d701360c1413684cc81af28ec0e784b10812035c0d980c5029a062a1d2c713146e19ec25d83af0c2608ac1d2855e839f11bc0e743a59476233c13682e6874727bc350420b818e2f541578bc104161a2a1c5c6ef0f360732027ca3907160db40b580c717aa0abc5e0809b048607e41d18a1b01361d6c027898314760c1430884cc874705540eb81cd01a228d444985c48727026c4ef438b87260e8c51d846f02d60abc5e080c717aa026c51a838b0c161c4c284851d1196157c25d833d146d0e8e0b582af1782031c5ea809b071609d400a800f06da0c142de438b94720e2c36486cd0bb10e2e0008015001e0db40b580c717aa0abc5e0809b0a4a07e41c589df147209c41348a3b130625744a6438b8bde08d4586838a872705ac0638bd5055e2f0412181f90dde073404d815487171acc51b436d94320db219ec16b018e2f5419e8abf14690db640988c502d60abc5e085090a5a227c3c48a3886d704b40e943698e321efa19ec16b055e2f040638bd504861bbc04c88c3039b316430181cc81c725743a080e285bf1e1c34c42d5988614a2161c1e5175907fe453882483c307fc0f0418987160e4c5244035946a03c401a818882f705ec47642b7802e007401f42b3886a164a129c2530d710ac642d8b2885531b9c3798a4a852f17ac4bd895285070acc158818284f317ac50f88e684cf0cf46ea425f8e661cd42a68d7a84af216c401424b93ea2fd416a42398ec2313a116c2af0b1d08ae25d81cf9196157a0a8ca1f02a106963a38915034907366308b9a83930c1402a8a3a837f) (ReplayFast.packedGroup 6 0x138e6e68de4898b147c395449f8e521caa21ece9d0e350e1674e8720868b3a741a243099d3e1c6a146ce9f0e4109f674f8344821b01b4146400b8afa09f41218c61045a2d9c64c85ad148e2c7c5f28dcd1bc60d243768e55195e2c4c6b08d77172a36d46e48ddf098a38f47288e6b0b32127c005872b0e62097c264874305321db410f8309087a3b22044c65702190216044808512d90c7626d85ce8143004405042738cce28e208cc5d70231075638981d4808309cc020404389c6010a0a5c385029503be18e80ee89c70abc287415382a628d226fc979125108ae38884d90455089e1138b9a88c725ec2f5894e84c7095431b422b88c6158c115411b8bf217f4131811a897f355c51c8a3b1ada16ac5f344ad8baa2cda1b6c66f163506a633181a8826b287c09a436789b212b21b1c5350a9a155a1a8c5f90bfa292a191c5eb1306251a140ca3b06a20d8a00fc01f003a17d212ac08b0bf508f604785fa8033005c00c85f4841728fc338832283532b5c0b9418f9aae0d5c2c885568237397472f85f911fe24ac2b5410586923a7c2c440ed87d60f3205ec35b098102e64f383ee814722a40ff408d820a2ce2030c20b1b69016e02d80611472137c318864b12f2023451c836d0c95023651b85a31811018602d80a31476016c3378631011a28dc4fa84b9100a12fc05e8a2d1476137c24c86eb060a2c7405c86ad0eb225ec03040bd946e27d431884b9125e16e451684df0cde085c51c86eb0c9604842718c5101da046c42d8543031e231c49d89370dc5028e51f89cf13d6206c267408d94720db4325405b80b628fc33889cf13d62d0202dc0a31472016c05e808d100d02f6051805b017a28e414f8b870c621bac12a831f07b608f415e408d947225745c38671167a069414f863104da0234199833516b60a0205eca3912ba069432586310b460a02051c1a91476139c26c84f90146016c51c863112ba069404f808d06660cd432e80bd0a4506a651f8671139e27ac5a0408d813e28e414f826d09b218c41b3808d0aa6169c61281a889cf28e44ae84f90cda2c6c27340bd8dd60704346808d92ba069429186eb011a194434381c10f8a22e445784eb0d0a02f433a44f9814628ec02d84f88be3233c59444f989b2138e51c895d034a0a7c31886eb000a31440ff864109c60db432544e3946e27d44028212814713e42718a39063e2574051866d1636139a051c0a3147513e651f8671139e27ac5a044e78dba1b5c4a444e389c6028c51d432394360c8a271c671167d12b6047808c847b286c26c80870479095626c8945000a095451f8a1b095a08f611e86e284ab09b426c84fb18a210143208160831f0a7c51b89f50dd61364628800503fe133432088cf09d2027c3cf84bb0eb212fc43288fb0d5e063c34487ef12c2234a051c63109c6016c51c86eb053e028c26c854118a200140ff87c70c820952051ca39053e150405144e3947e286c256823d15e50956109875904a9028e31789bd0c6613e4106405b947217c433286710cda28dc0518b3d147222a42738a1f0c96138c31f805b12ee25cc3b8865b0ca1028e50f80a3026918fe3c288110d31028e051863e8be328e445484e70c62287c2f887890fc2028c23440bb994e02ec51b46758d36125a0eec203000a07722f8c66d0be21f8227dc26d09f5199e45787dd0b8d19862738a1d088919763e18aae8ca325740d286eb0c820ec410945cf91521e2423443f5898a0fd46ef444d9ac2173a05dcb8f089902e605d80b88c9f38f43788b6c8c9728d42ce83bc815b02b451f45cf8a5e173a320c0bb130914e6516863e817302e429c4601800a333a2ddc77b0c0111164098444885f10bc2d7cc5917aa2f044bf85af0b75156651b8ca708761b12228c9350ab1113665783ef88762c4a1b4c3ef07d229221afc35f10a10a1e51a8a5708a2084a0f8c06913b506062f8894882371bac3e54111946a2594226410594721c3c5058a1512f616dc4fa80550c960fe4327811b08e20604485821303e2044435a810512061d8c485804b1222125c45f84d9184a276414387f50d1d046e50a8a0b07f216dc2f5870f12f6190408d89f509b2060448581e3042607c443783688c9f001450f897b0c9e012c266464f8e1e0c142748ac70951192e5df8a390cf219dc52a8b1b0eed18fe1068a2f0ebe284212cc259069d184e45382e684ef232c13b4445915211121b2cd630b210746104871103a1021e043808906c9182e3888aba8c0f1b3c44385068c0b25fc28e46018e821c1a2ddcbd50d5616ea2fece5d1256397a2fdc507147117d64508a528bcb28fc40c898e8a7f21242a6853e8b27164c0968a34814302844ef45db855e073462345cd8c062fa42e6442f98b210ba2eac0c10b99173e5f285590a9b15346bb45c996362082016ca3503ca00b22e0c12d03ca07722dec26d073a20c2020c13f008116ee5c789050a1d02b650d80ac88af115c51c42af855e2e6c5b38a8f045916a63a38a208b3f279c58985290acf10ec2b3458f85ee17522c6cbd512fe16ba2c5c2710f120bb22c3c121180d070e0c781c30c9d161629089b88b031a54441887f042515d637c88328ae308b42e64567994a17322b2ca370e1e16a22afca37194e10ec6578ad4818f031c5cd8b67151e2fa2217c42f18c22d9c0e68c4717d1093628f85210e56)) (q (ReplayFast.packedGroup 6 0x22a41ee896f08a61304152805d09a626ec313822f04a2241c48988db11b2102c30486fd06be1222081ca39146a06d4081812f04b228d417981031472114c09781b504da04f44de810106361bfc4dd8405042e06b212cc9bd0202130420b41ad81c60832080c7190cc62efc5348101074e08320c6c0af060a28e451a896f08a60a7c22c8c3b09ea07fc308894d031a23844d9824714ae18641fc418584da06b2088cc5914722f0408880290aed044672481b3189238fc5d48258820728d451c896f0e32175c0888a39146a114c4b789bd036a0f74265819b07e606140368419177e040a265ca39146a26f40da841909fd044614f87750ee613dc18c832509961bfc61d898d13da25ec20a88cf13622fdc08844ff85be199a247ca35147225bc229840b11c2123c057829f09eb28e41e281ff0fa9123e51a84f5147222a44b784530e5a07e420588e1091d126e4b284de8927115c5bd4293946e10ec6538c9117822f54592851d17be03020cbc3dd0526065a060cc91172a0d5c00f823d018106ee00c81bb052912162ee8492869b04bc183816b093628dc1a68412877f25942eb84de87731a0c40d85ca875f2f041d74195832a29d21d1c3a3146d0ebe4bf804285b709b426642ab831628da060c0c10ab1010e6488c45055e326451a804305b60aaa1d3c81b0d650aae58989951922167c589876503510a4e1df8c5715920aac37f84fe816f27ac57b80b70d060a4a1c5c6a5074e2962149c8c510261fe210fcbc10a1a3244338809d02ae1cc41578c990abe026c2648d6f163e329c657822d162611446b084e71aee0a643b4884506922cec73482cd1b6a37244e98e3d1ca239942cc821f05260e2c37486d9166e0e62166cc91172a0d5c00f81730ab106ce6ab8a391ade32443748dd51bae0b3c166888702e6141c1d7823e803b0bd4580401b94721e1c1dc4017803a006c00b83e7036600fc07b8a4c86b3080c24388b3146a0864099856f0f5e12142b18358812335bc2948891012115ae1c283470b9d0e66367856b08d90ae664882b881cb03941cc42b993ce0ae2338c09d09890dee1f3831b15f61e0a110c9b707ce27ec1bd8381035e061453a806d044207a231ec26d08b112162298485174e07622ffc06d15dd116605783050999044622989eb0bae1914004811102a617fc32484b110d21164441863c886f0f9c21b465b8962122a21bc437065626ec03185c503220612110c2210c7b27642094115946a1bbc1de8c67186604543418b1a8c77001426c892505c50fe630a86a2835b04f409f81ac874f07e458c428f92f6175c45987af14ae17fc55b863b0a4616cc52c849b051d0e866b78d770cb50aa659a8654851f26f45e14185830a0e840fc89b683c725ec38785eb0b6e18f44fa8bbf09760a3c26c809f093a29541fc8b5503c61ad435d82a91496282c4d64353874e0d4c1ac441792f6105c58d8288831719f40c546458bae1bdc322815288a32f94228801f003225f4589466f846a0a3a336cbbf0ccf1f3c4de84248cc72efc21283f88ae331642b8464b9782192a236cbc117aa11b21f7c74513a60a641f7465d978208b42c68b331889196e6488bc1012225fc129458d978216322a5c4710a951726499853e80e31c4c50d80710d0605242e445539c92154a32bc807147112e621d8c91179e2fe425c465186c60412325cbd512fe094a2b3cbe502090ae656a8567057115c651a8c450c0615c2320c21713751816109855b09621374532842a81df04f407745c38162170a1f7ce3d07dd170e37f89bb01dd15861ef83f3053e2d322a6c42511dd06ce0d985c28a8728e43a5896f1175073e26c8713039d12e65e08604839f12c42b081ce88db25fc12e4427946e10ec6538c911782181459b43b39c7e147c23d82fd0a990e0e4e98ba908f6155a0a6ce3f0a3d00d671e851f084e14d42a1402d825a07941f38383006a00b2047ca35146e06d44f7867b0e1e174c3778c69147211b42dd8453011e10641068287029a12e4138872707650bce4038a38805b04b40f280f5005a291417945db8a462eea29ac47b1cd10fbe28f82fd0a6902e62ed83ef01722414021463f88de07945b0891503a62f1429184dd04121fa2259c95f0bae253a213c47b0a1d0626288818906f5023e047808b146e27bc20c84b310aa2bb42134633870a39942e7463183f2102a277c5fd09dd09661a38258850b079414245fd816202cc4e543ef87de176a260c29f098117e650d852a8bb732946578a371626303c2cf44ef947e0f9c1f28afb0256049c53184ee8bab14342ed45258a4a26e22e7c599068a0b5a004c9e90011138e6da83491b92138a2d5ca3f102628640404393918a2aea005c3930015168e4af88288b23175c5d745899ce21c52146cdd50af909f62cc828d04f915ae25285f48aa72cec23d856a86130c244e985528ad71da42b545539752154a29ac43d0a6909de3b0827684fb09f416b4227818e2484113457d889a35842738d7705321da418482d704fa1c547348b3b069221142718dd71b92221c4df41058e86211414c81048ad70c242a9ce690aa60b5a235c8cb111611aa2abc76d0a99150e21e85428aa71c5413e4535852639a429a454d887a39a42a1c2d70a6b1c541a242fd85fa1daa28fc2fd1cad143e376876a89f31bb472b44eb9b9e3792273cdcd0e9d) (q (ReplayFast.packedGroup 6 0x333c51c804300ba10ec14f83df002e023c4f58a3512de114c4de85d1133e16444d989b104e21e1c1cb856f041a03cc25b8475021a07e452b81030305023e4f58a39007237ac14f8a3512de31146ab8c9118b2023c30185d1133e16446538523136609c43c3839708b215bc58d8bd508da06142f88bba821731146ab8a3916fe1b3c2528b9e820703dc12340bd884a106423a408f836a26f42eb810080bb010c51c8a37146a06d420b404385e60a7c51a8a3904da010c02e82f90246190c26e89eb01e501760218139053e02f40478a39146a25bc2298a37020602f404784dd00b9040e05182db082a0744467856d01c618bc29e8a310cfa05b2079ca3512de114c2eb85d105aa18341438b290c36309202eca37097627bc136829f147228d438c81b5137a10644928b290205010e13680bd1bd6023c5ea829f12fe333c00b8a39146a25bc2298c451aae32445e08c590c0603cc21d82f902760be4724847b002e38d405e8deb1aae2f042868c910ce2027462282af10da1cc46678a4704be25fc0478bd500863584297853f146a180c1e0818f1b82139c14c876908760d5c14f83df147225bc22984dd016202cc2898a3d027a01744598b291b5a233c6da8dc909d60d2459d853502161c6425d88c70ada10c4281410b994e097436c811080bb28e44f58029087628d4301897f199e25bc2298c451aae32445e0810b0336017403685370a45042e653825d021504ee05182db119e051c653825d030a135c09d89eb146a08242a4832b073e20d4205413b830e108409d4187999e023c62c8a3514720be40a38e49017a37ac4f58029030e12c42a38a570bae0d520c3c4d513d6370423d843b12fe31145e08c9117aa28d4301845f07be005c71a8a3912de355c215839f08c215bc40f859514660e5c5268dad0c6e26cc15b821e81e728d4136829f147228dc38c81b50206028c59484dd119e12a414d8467083203ca0c2cdc1146a180c51c813d0215051e4f58a350e3206d425d856d073e119c230856f0832103a09ec441079204ee2dd846a8217355c5e0897f008635846228c9107820d5c6db8dc91c6a3924286809d055e21b4523852f031e13ac1a48b3b0a6a329c23d86710e62097c29f84e705321da451c8a3508a635bc085811183663124327410b92fe2f0436c84731b5a09545128966820728dc51a81b50e32040c25d89ef146a06d438c8a3912de114c26e84a9137a038c20c820d084a1acc23a84030426120c433410385b6233c2b6846708c2106443180f30ade051c54f40f3946e27bc20740bd807228e205ac6ff0829023e1798a39007218f2038c29f015e0f142c8405d95a2061c07b8630803b16542424017802e28e451a896f00ba005c51c8a3512de114c00e8017147228d44b784530f361bbc2e9840b0c1a236c30b862100e22bc42604071827228d43778225146e123c51d808e803b04e403886430816238405e8a3512de114c00e880680e328d418f8a39146e01c451a81b5147225bc22988a90f1213c43ea8a9f084a04ec106877311c2237435984b513ee102c2408897138501c605a831f0ee60a7c51b81390b7a09b41be83810b361cbc0ef83690cd901762eb864500ba01c44de80f3032e26345d78a0f140a26cc4d889ab0f0e0e5c598856f041a148c5dd8475117e084c24b84a90c56042a079ca39146a28dc0da841680bb28e451a8439098e28ec2eb805d146e27bc0c640bd947222a43c48652816b28dc53e8a3a802f28d43018c91178231141578c9918b208b44f38103146e10ec6538571179e143404e886d0572355c6b0852f05e6005c51c843900ba2f544bf8583031e0d5c0388ccf08da36dc6e08dc909d619c4398825f0a7e139c6f5834905c2131c738896f016a04bc088405d947228d44b78453015e0814195840b11c213d414f4017947228d405a812f1aae2f042868c910ce2027462282af10da1cc464c860318b208b415c825f13ce040c51b843b194e15c45e78d610a5e14fc17983dd063e37044bf813f027a02f41ad85a513ee00a400b8a39146a25bc229812f0a46017427884db118a06b200bc18517aa160c1ab818f09ce2f546f58a390052392451a8dc112de114c21d860308f631146ab8c91002e03cc1368a350ec607a43c8871f0b2a10dc20541e984da28d43b1875f0f221c7c2b781ff086e0b52079c90711b6102c52686ef01e6333c4c3846d108a36dc1a48dc905c21da451c80291c9225fc6e08a3512de114c21d860308f6241c48888db0816293430486fd0dee03cc3238a570bea261c4e98ba91cd207a471f8347069e004c21183ff119a10fa0f4cc45146a355c6488bc10dd208fc36c8d6f0a8636b20d6c705177612c40d680d4816b28d43018c91178231141578c9918b208b44f38103146e10ec6538571179e143404e886d0572355c6b0852f05e607a405a8bd512fe160c0c78357147201c4667846d1b6e09646e08dc909d619c4398825f0a7e139c6f5834905c225bc2eb84c71ce2044623d829f098239244c68baf0a821da44d98787005204441cb856f0db20a3c6d640b5947228d4182883f015e02d461d41e984b228d40818a3705e628e44b78453003b0e6c18f826d13f60f7414f859b079e07a400e817905d6076437789b6803b0e0400e4259807228e20d6c59515010176409813d027e0c7c51a812f1472) (ReplayFast.packedGroup 6 0x29ea015ca37137a062c2b7820d16ee28f41f489bd146e062c20c84bb13de1c641ef843312ba12bc25488cf011e106451b84bb04e21e1c58d8c3b0b16166c212810d0dfe0bd41d18a7b049e06f40dc802a811f31544a68881136625d429e862d11a214042ae817b124e2c12036c0170016232451c83e5016202cc2b08a37147a0d843d080010ccd00ae1c7802a801711ec72480c91bd628e44ae8bc10a1a32443388d57199e2d9400b81e5013a0f7c14f8dc113d6002c090812d0bde04ac62c85d505e639c426f85d90f4a00a464c886d1ade26cc138878d0aee291c58f8b5f04be2f542c680d9017210ec6318d610b922e7c4c38d770e862e541b1884506920b843b4806d0cc604040db817716e901b6653864b166e1b3c6db8dc913a62ea4734834f01e638f471f8e350dd203d435b886b15f6298c52f86d9183e01b43c18193033236b41188b231166000c070400b93d6370414f83df08f639240648deb1782143464886711aae333c5b2801703ca28e404e872d07ca2e045ea80b509ba02c4059820912fe16b4523825f01fe10ec6038c63056e316417985f5137a25ec31f8029095216346b786370426148c05c8b1f184a35842e48d770e862e541b1884506920b843b480e3194e192c59b86cf1b6e37244e98ba91cd2002c58a8a631ce238d4047400b879a0b141588c6307be079415b85f5087602c426e829f1bd632445e083cd058a064c37f885b0d6e29ec11882ed1c6a01b40b982bf1c7a29646d6800a81ff28e43368a368017311c00540e38412065458585b70cc62efc07b81130d2e11d411a884a81c3370423d8e490c6e21141a482e10ed2274c5d48e69069e03cc71f86e90db236b43a58801139a209a06ecb170305036651b871903ed032601c8a38816b25fc5ea8bc11932089c217408f869e38f4079401b918a1f8a00bc01b002e15ca038c6370fee099a00dc01b09b2005c00d8a390fae0a7c038808b82762e1c51d8005014501c600b801b146a28e41de859508ba27dc2f086ef02a625bc22985330a6203fc064879504260584201874709061e3458d80e10d260374455401b802e28e451a896f08a601c43ae874b116630fc00d865501161374138874b146a25bc229829f0fae30ec5fe82e5119e13542b782bf060e165412d8a4d0c120b7406c85f7105a2232045ca3500e228e4459845312de1d2c32a801707be11744fb88b3146a114c5128b3514ae148c12380f7071501c651c808b09ba0a7c03880a305e501c600b808b011e1f5c6f584dd1aae2f042868c910ce2027462282af10da1cc46678a4704be36b4264847b1c9228e451a845301c602d4738811703f213f420a832b02aa061c5f5812f041231645ea860308360ebc1e08d61089a0d5c6e08db50c6e01c208bca39146a114c071808b12de045a05aca3512de02d408bc4d50ade0c1c41540bf8c7a0bca047c4dd147228d44b784531152139427080e3060e083410c859504b610542d18377027e0cf2045cd5717821434648809d188a0abc4368ccf148e36b400b8a35147202fc0fc811711520a7c3eb813b030e2f541d78d61089a14bc51c81471ce228e44548deb1aae2f042868c910ce20274157886d0e62333c523825f099211ec72480a3011e17f40458e350c6e370408241479476309c3bf89790936232c41e812f15961f8a08bca35017e005c3eb80b508ba27dc51c845301c625bc08b8017017e07e451a87d7016a051c6f58e7108ba27dc6ab8bc10a1a3244338809d188a0abc4368731199e291c12f8dad099211ec7248a3912de37040c28bd5075e3584226852f031a05542fe8e35020a37546eb88870afa35bc114418d92fe355c5e0850d192219c404e8c45055e21b43988a4704be36b42648a39146a316430180290782148c02e8a591c6a01b41a18aee822f28ec3bf875704ca126c2e38389022e0c1c24a8bb4830f0bcc0c2c45904e216420a3c5a3146902d6199833506ee02d2088ce3d1cd203cc13e40719b922f6403840bf9aae2f042868c910ce2027462282af10da1cc46678a4704be36b426483df002e28e451a8453022222a414f87d708ba27dc05f80171472044445487d7053e229c6ab8bc10a1a324404e8c45055e21b46678a471b5a28d40518a8b016202cc5ea8513075e3584226852f1ce228e445480a30bfa38d46f58d57178214346488671013a0abc4368731199e291c12f8dad099211ec724808f011618dc6e08104817f12fc09d8e7114761d5c4bc877f1bd611ec7248761119602fc31b8dc1020a38d41a087a682770ccc19a83750dfe1012047ce71114e28e44548a8b014617f471a8bc1164a37ac6ab850d192219c404e82af10da1cc46678a4704be132423d8e4919323704082805d059e023c0d48d6f16de1562088c01708ba27dc088413986660cd437f82da822328d42eb8110822b28e43a388fb0ca9044651c8a3512de114c16a87470551023e6ab8a391922375416781a90b3e15f2038c3490e8a0b843b4830880bb11ec7248357031e139c08282990b7e154c6d684e2802f005c26c81151471010e29184031081005e51c8a350086044451c8043053e01741ef808f112a0cbc19886ff146a114c05180e300e2005c4de896f133e16444d989a318760e5c2d488cf041a15bc2ed4111877e28ea081cbc10cba2c943cd8c5881e7392423d8236811f)))) (q (q (ReplayFast.packedGroup 6 0xa7c0708b3300561e2c59f85fd013e0fc41f5832506760d0c3f58825194e080c0fd819f0326067417a82f118b217542d78295197205e4292824d195e1cdc5238b13163e35842e48d77172a0d8c0058089057e296c16140899b5a36d415180ff130d00ae0708b3312fe2f546f5857308f628e44ae8e491ade28ec7388ccf00be001c6ab8bc10a1a38d40d280c91b5a37044bd89bd011231642ea85af0b1a148426285ad16ca291c12f8b1f099200ac07680bb05161c642db8bbf0cd2311c07e824a81ff05c408e40fd8df216742eb86470c1d03b625288710c6e2e7c2b340898a4625ec0908b0312d213740fc808903822ebc250849904262c6c47184a90b6622e445781f30e1a125c57840e1976e001a06ac95d01aa17b457c40dd84aa18da06cc5df0f3a083205acbc1193202d40fe85d480bf017c4038a3881931d2c4f088b3094e257424381a511ca165c5da844f089209a43f2409f8bfa0f6c14f87eb03420f1a04bc09f1471017e04b805f01b2001c0b18a39011e04b438e826d053e00e42cd8b15025a0e6c136829f019214441c68a4905ea07b458040d99472001c02f809712ba03644de80dd063a179c47340dd853e28e4003808f025a1c741cd826d0b362c5415e80c907ae317a06cc8b703aa0db414b40c987a203b2062c4dd09b2048a04fc44f01a61f343354097976e001a047c5751469023658a87d680df126420f405f9472176451c800700be179c1d480de80bf28e402f85d880c70edc51a405f9472018c003805f176e001a02fc5d7146a179c56c85ef12ba0a7c599808d1666047c1978331012e017c37f878718762c6c202848d03a615bc4678217093212dc61e842b092601ba046c91b0f0e2c6c2b78499096e02340d285410ba1023629181c1091607e437a86fb119a22fc0ec849704122bc43118500811318a4312850080df1de408f4063967228e2025c5f30f1a2522017c6db10bd005e5e584ea8017370427340079472001c00b83f3053e0904005857314362ce200bc657000e15cc0058017146e19ec50d829f147225742f58c550e1e001426c80a318761b8c46784e9097614544f781150a45005e0058a39000e195c136829f048227dc2b98a370e1e12ec4de80390316106431d40078cae005c0178a37001628e414f845d17fa0fc41f5808900c6001c044806317fa002c136839d0119001e04f84d912ba09e44bd85d108c61c4c0258a0b0a0212a4046859b00de084c1c88c2509620bb424e82f5000e125a046c4d912f617443898501095211c43178213120614643f14063802e002c51c8063060a09b413c808e80c7023422c878900c502364bd804a811300bc51b8017053e37045fe8d57178214346488671013a055c398843b194e11ec724800b147231642ea827912f6174464c8deb009615dc2af8caf09b2097c22c8bd50c9627443898523179e35bc2548d61163e18dc109853f1aee1d0c10d8c25099a0b643008c4701122cdc1b18399108a36dc1a482a31b920b8473889d30ed212ac5d48e35022101b60f2806c802f27ac00584d9143600bc51c8017167209e42e8808d143628e459c8abf146d02363898005095205fc16d402f801600bc4bd804a80c713644ae88a9143e04d40c085f308d100be0058a39011a005c0a5800b005e018c1ce812508ba0a7c062859b019203641f881a107d6068c0ac40d99472002c017845d13ee26f42db8bbf1841032606287d70e221364238829b0271031613c8a3880c711744fb871109b225ec2f585b70c6a2d542388c2500c5023e3eb80c50999018e4bd804b147202345ae8b6f0ec609fc1b787d6805f002c51c8a1b1672002c50d867b1472005c0f2859300c6078c0ee8a3900c6078c27d826d053e12ec01c871113da1364002863b05c6269c4678c250c1600ba036c0050f6d018e01c863c8057355c51c844d051a0412005c00b0ae6005c0f2802b024e19640968e71024217bc0058a3912ba17a45d784df1ade355c5e08c910baa3264179827116be25fc6678bd518b2163405c8d611aee14343388b65013a21b4523825f163e17246f5847b1c9228e403181c71c6a318c5cf8dc1172a261c328406385e62f042868c910ce2355c6678b65013a17544368a4704be35bc58f8c9916be25fc5ea8c590b1a02e42e48d61194a0e841b18a370e3221342db8deb12f611ec72484ef08ba38d44fb8a6b01fa375c6e0810480bb2c6c521402b85e60a7c00b83e50166002c05883df150e39c42b9845d13ee13bc71a8bc10a1a32443388d57199e2d9404e81e50e5a02d42d68a4704be25fc5c0820909ba2f5451c802b0876301c0d08c591b82329c01484a90b1a192c10980b9166e006c6b08deb0a5e14fc02e402b9922005c0f2872d016a32946578a3707ca002c2b9829f016602c41ef8a871ce22e0422e89f709de38d45e0850d199e02742d68a470412137451c802b1bd6018c104815f02ba00a4554897b0a02231c31488cf0a8a2eba031cbc10a1a32443388d5716ca097c51c864b16de00a425485291ade25ac6b08b1f166e14fc6e0805c805713744bd8bf08017005c0f2806d024e1964179812b0bde04b400580c9147225741bd802b00da005c51c812d0bde0794093865912ba02bc1e287a4805700ac1ef812d03ca00043a080270f06268c03180dc805700ac1ef85610162018c2bf87eb0322) (q (ReplayFast.packedGroup 6 0x27bc51c8001146a018c00e856f0e3226f425480310f2a084c3ac8064806302f410640299cd238fc2b540019472001c51f803905e62f0402d81e5006a04b43968bd512fe324405a80010b0e333c62c865d0172143404e85ad148e355c6b0852f0ce22d9412f853f1472001c14281d90412137425480451b5a1134005871d040e052c023843b147e27ac23d8deb12ba25ec4de80290296081c05880b304da04b40f2891715220cb43d982a704020dfc2cd826b02f206bc3a6851707da0f8c53a82b5006100a672480290c7e18dc29182131ade086c0718d77059a329c6da864b002e2cdc1a486cf05c200bc3b48ba91cd20e1416b83450b3203cc71f86e91b821b62018c1a70061011651f88b3100211f44e6874b186e302c4f5897b137a01144a1891706a5000602d803503ca04b439681d904120a1426e8007147e28e451b80010cd9011e00f8019052a06ec1f18a7514f603c4538403581122ccc5e08bd512fe016c64880890b0e175464c8ccf18b2163405c850d013a21b45238d571ac214bc3388b6504be14fc4bd843b147225747388007147e11ec6f581e500ba329c325806f166e0d8c04b8dad0a36002c6da801706920b840558d5717822f544bf805b192202242c385d51932333c62c858d01723584286809d10da291c297800708760174653806f06c6025c6d68db5002e19c45b2825f0a7e002c6f5834905c2079428d8a39008e17bc1bd84331ade00d2023cd5717822f544bf805b192202242c385d51932333c62c858d01723584286809d10da291c2978007147e10ec02e8ca700de0d8c04b8dad1b6a005c3388b6504be14fc0058deb06920b840f2851b147207640e98209016602c402f80351ade11bc465809f008d02ae724808b173e00bc3678d6f09be17bc31f409f896e10aa01acdeb1b8200d204bc05b0112161c51c89bd12f625740038a3f13d60794459880108fa27344ce874b186e25c45078b17011e025c0f2837b0e96273440088b303b2074c10484dd016602c4254805f1816011204bc0290426113c06183a5127e210c3fb870d0b4217fc423408f8e96273440088b300c6257402283fb16ae302c1fe834a80bb2f045ea897f00b6324404485870baa32646678c590b1a02e4286809d10da291c6ab8d610a5e19c45b2825f0a7e28e44de8007147e018c73889eb08f637ac0f28a7d097601742128d6f15c636b46bb81b70a36113453a800b01ea38d414c808f14722e545cf408f9b6a005c1a4850f087a0b5c1a287151cd213e471e89871796274a024c017009100d671a8bd51ce2355c325806f166e36d401580171b921b3c1a4801907ea00d2044ca371472001c51f80630ccd017651c8a3f00c622cc40089cd133a05ac2a6867d00b900062548a39152226f451f895d146e062c4f784bb0832022451b89ef03ca00043c387a90dfe1d4409480eb0b72023c53a4089884a08340a2847512820224109408f91121a72045cba90aad01e651f842513de1c6425d85b116ea1a9c0db810680df2f041ab8b3712fe094a031c81905bd017e18d80e680b7001c51f8a39075226f405d8819083208d43394049869200d2023c5bb013d00ae71a8db7002e37241a4803513a631340174007808e001c015805f14362cf2003c05f0056286c51c88070fae001c015805b008e017c51c829f06e21004047826d00c60c1459484d90dd60cd41998b5b17f602ac44d88971132111c04b808b042600a44fb83c7057601e42898131042a0124019820d08ae01ba045c3b1021e0392031c02b1472001c02384d906ce1c4c25482131472001c02f89310349016e51b805b14760154015805f143615ca02dc04704da017c498802b000e1bac51c84d906ce00142028c15034a084a023c04700b6018c015805f14360a7c1dd878b13ee2cfc1ed80070dd628e41b383410ba20924109406380561b8402f405b800e017c01584d914722b6c4ae81a50dd6148c0e08499179a2eba023c02b008e089402f86e10daa001c51b866515b6286c3758a39167e0f6c14f8319064e06fc4fb808b00b603240518a3915b628dc33286d50116016c23f86e1143e1bac14d8c3b099a216c10b80630daa28545058a370cca28e42da84bb043a0834354873b0fdd032651d877f059225e43b08280811725ec3f34047808e28e44ae805f00561b8436a8007146e199450d86eb07c20a7c15e81a50116018a023c0070056017c370829f146e00140234063982a1e7a023ca3912ba285450583670976032445380a3008e28ec1158062819328e41b3895d0dd6305447882130f5a30ec1e28923124e233c61a402b947200ac003805f075226c44de80bb85be08d4339820c813f08d4219408d8386056c211408994721d1c45587c880c728e43d682130e8e0712015c089000e28e4015805f1286018a044c08d005728e4015808f000d00ae044802b166628dc2b98054811300ac4658a390efe260c2378761047211943ed86048057001c51c808f0ae6017c0038a3912ba00ac454889b113a17a4069829f01121e2c2fe89f70d7a1f1c2e882128113022459980071472017c015895d113a225c0d28af90bce176c06a4089947200ac4ae85e9011217f41f24089800e28dc51c805f00562574454889d1136034c0d286ad13ea12ec34f85390892035c291402b8ae635bc51d8e71199e355c5e0850d1bd6) (ReplayFast.packedGroup 6 0x18651a8a39075a01841d48b1a80c316ac02f80a705ee209414e82a1146a28e42688081143625ec14489bb03ce074a02fca3b0a4e265a02ec3731471005e42280dd002d016e1538a5c8093046c32d88fe808f28d462285cc804712c4011401f947e20344584019803e08f400c84ac808b2c4c6024019803e00644be402d92f619ba00bc845002e16fc016404392f612ca01ac36500c100a60a68028805b36b45c6402b801a0282014ce690b110076738843c801313242734007919a0022002c5f9147d00060028007147e000450d8b391471001600080051472001c51f8a1d016d004e4ae8296800b004c0038005146a000451c8a3f13de286c2f58165137a07942f2841900f2062a009c001000e082c00080071472004c51f89eb1436257414b806307721e3458d8435010a2d02009c005146e28d455f8001000e28fc51c801d0002001c51f8a1b002500762618a3a8027001c000800b1b5a001451a8bc1188e0abc6488c99194e32bc51b84b91aae358400e8c5904da1c4c26c8bd51472004c6da8bb3084e00a4300802a8027355c6538bc1000a311c1578c91193232bc51b8a350972358428685850abe14bc29084c50e62097c29f8dc1000e00040058dad089a37ac51c8dc9002e0d2451f847b146a26f40318435005a318c2958e35130e004c1f7402b984a1332014ca35029609b44bf8c4717822f546538a37084e024c3008c6b18da05d420481e50b8213340b780670a2e081c248401d80da28da005ca3f13d6273440084ce800b001451d8007147e28e42618000800b00141368458800b001c51f80011472002c51c8007147e000426c87130952001413684cd184a0074109400b8ba61bbc51d846f039e2744465800b07121d5432f83130b2a1854307401d943626f40a482b308321e1c3a887a88017136423785bb119610a425b80d88003000451c8007007228fa000c029000228e42378c268003001c51f805b147200a42dd801d146e10ec6678c911782000462282af1932329c6578b130a1a02744368a471aae3584297867116ca097c29f8a350a8636b4226800b005637ac31e897f052636d400b834905c2370401a80c5147228d4229896f0efe09cc2068a3f0c86232c237840b0bae191408c85950c1a15e450284190c92156c203808c806b3164301846d008628d42a18dad0db236d401780170692232c51f8a390b7628d44b784530efe175c3228009023209cc502835105fa011471a831b006a10dc205857908aa165446f88db106e27942b780e90b01011671e851f1cd20e1416b83450b32399438086e900e208e2021c13d079215ba01ac31b0b8500a60008c45003a28dc02d802b020610ec6678c9117820abc64c8ca7195e2c4c286809d10da291c6ab8d610a5e19c45b2825f0a7e37ac51a8007147635bc6bb80c106c6010c62c86030c7a002c5ea846d12fe36dc00b834905c237040148dc11aae016c00e8a370876333c6488bc1000231141578c99194e32bc5898d610056040c51a8d6f1aee03040218c59000e28ec1ca8d57087632445e08c45055e32646578b131ac2143404e886d148e14bc1b18a350c0618f42368db7002e19c45b2825f0a7e002c6f5834905c225fc5ea826d147225bc2298a3f0bae26f4322847b00c601146d6802f05fa00d471a831701de0c6c37f84cd086e233c18182ff0816054c00485950c92083432082208053392423d8769005236b4022c75d128211f2021c01d146e00040158a35000e28fc3218b27024613744f58a3912f6175c0a986170c3e186c2808759122a243a014ce491922311428e8b371ade28ec085802f0db22ea40d98028806b3244622851d166e35bc51d810b005e1b6471e81b30a3e1c0429a86328057001c51f8a39005616ec0008a350936178c2ee846a806318840a9402b9ade28ec738805b003a28dc21d8ccf19222f040008c45055e32646538caf1626143404e886d148e355c6b0852f0ce22d9412f853f1bd628e451a8007147e00ac62c85710c0602441b1800b0b2209c422c8bd508da25fc6db801700620d241708dc1006a28fc6ab8a39178222cc2df8801139a1d2c25189d30bf608fc1d940359b5a00bc36c81b3076500c66ab8a3917821b6c3728dad079617ea015c00700b600046ab801d146e10ec6678c91178231141578c99194e32bc5898d611ade35dc51d8e710a1a02744368a470a5e19c45b2825f0a7e37ac51a8dc100622f54592897f0a3a030423d8b3706c6002c015805b003a28dc21d8ccf19222f040008c45055e32646538caf1626143404e886d148e355c6b0852f0ce22d9412f853f000e28fc6b78d77146a28ec0188b2501820d8c005897f17aa147459b8a3900c627ac6e082031ce237ac4b78453116616fc40089cd0e961d741a6899d108a128c1ac8315011e0d2417085070d9e36dc6e483831c920c6c37f832b187615e460c402b9b5a36d400b8dc906920b8402180350056011472440439472001c51f806313d6007451b8001040628d44b784531606175c0aa832b026e04cc52682a70b2a028c2b7816d082614cc60a881b008500ae6e48e3500560124367826313a501160848a92806b35bc6ab8a390706022c6ea8dd70c0e00ba018c0af16f204cc513401d803a02fc51c8001146a131c00e8a3b0c7a000451a801d14760c140578a391876164200ec007147e))) (q (ReplayFast.packedGroup 6 0x7600080a70eb625ec2a7401b800e000c056800900ce00b45e1401983ce025200bc29d00c900264c58000800f006c51a8007098e28e2003c03b004e00040018025012e28ec01c80070112029c59689ff0e3212ec25740078002079c51c801b0006008c51b843b188a090c648809d02ae329c24f8001014e00c456a82fb0136000c0038ccf0446006c0218a34800f006c00180231922329c0008a37014e00c421d8d6f008a355c00d8a35000600940118a370876329c6b78a3b0076009c6f58c91188a00046d680a71b8200cc1828bd5000e031c405845116260024448801706920b8401e822300c601e40b38c59008e08243f18be9166e26642fd80190d9e18dc024802f0db20bf43748029003900ce0138039006500c651a85d7188a090c40581cd00f2013c01884b2807b006c0218a34807328ec54c80388077233c01cc01b146a257c01385d7006609c43d240338002029c26640278036168c51a4025803628d42eb895f0f4a006c0008a3512be142428284d50816165458d8a388037000c00d8027000200d44808a390fda2a6451d80010006017c51f401b804e00cc000806905ee01ec1f081f50046006c01e802500b100ce51c8001014e00e41e18033055900e651c85ef0bb1006e51c895d0002009c62a805105ee162c46780690036293c62a8787177a037a019c95d00961b5c2088054804f28e40308083011e009c51b806700d6037a013c0610106023c51c895d0066012c02a86d7004d00ce0008061011e28e405086b103b6082462a82710efe1e1c51d803300c2095c047806d000100ce153803b007200cc23887e909aa0132050c12702560a9a047c001044600dc4c4812b054d020e14e82a104ae00043c180370a5501860538000809b02940268060805b020c03f802c803b023c001801c813f228c309402580d2009451f4053946e014c51f409785ee000204ac023169d02160018084811f023c16b4093919e225c173409193762a82011c0230001023e001834480af015c51f408d900228fa045c8a5147d00de01b8a3e811327bc51f4007800e28fa043c445147d02160be8a3e8103200451f407d898628fa03dcabd147d01e64c88a3e80ef14f451f4075885a28fa039c425147d01c640c8a3e80df206c51f406b8cfa28fa033c67f147d018e5028a3e80bb000c005405993f2304202bc2ab02d1015621a8a3e80a719ec4f7856480730bdc052803b03ea01a4609403794362a8201aca19147d009655e807300e900864098a3e8033324400c4003800628e200dc1e708b5000e001801b09e600040538807155d00665c680190069006e51c80210002006c053875b0f1225ec606402180020bdc14f80a7125a1d6c1d58209004a2b0455782e904e228ec4678479130611bc25887b48007006c000802303ce0a7c1ef8aa705ee01a4475806301ee0b1c3a6805300e608440018a6f007a008451c8a35077a2a844968057028204bc0a183b501f614b407c8a7900ca019c13887890055000e000802303ce23ac1ef829f05ee01a4163805300c601cc10880db000600dc00d856900d600e40a88a38807300940008023014e136c55380f700362a841d582090eb61c143f484bd0b8a1e0c51a80cb0c3a2d2a01bc00100460a7c0318aa7067e01ac02c82f707be01a416380730036029c0128ac1155e0ba41388a3b006e06fc01c830f048a08ea01cc30b00fa0eac50d8322806f2a9403d833706160c4419c40038002008c0f388eb07be0a7c17b8069058e014c03180730422036c0018be100ee029c0128a3d006e1f5c01c8a38806f2abc174807b06160c3416982d1006d006e00d8001014e009402a84a909b22a84600892d025e106c51a401b8002029c00d805584121c4c1d5401b80020a7c17b80a7004a02a45fe8c391202136c00d879504261d640d88907147a09ec1ae402580020094057875b053e28e41e28bae804b01bc012875d14720a7c05783c4804b009451c806f12de0a7c057806310ba2b043a6857b1475009614f827500e228dc02a89ef04da28ec0378271147225bc0438025053e09d40388a3700de01540da826d147609c451c896f042e0834220844b00f2018c3a6850b088500964dd8aa10cf600943a5880100ba232c3f940259472008c0f3806317c2114c3a68a51004901e651c884f101101562b9829f04ea01c451b826d00aa28ea038c0950c7101be51a8abf146e01bc038826d00aa28ea038ca35157e28dc03781c9180228e414f82790b4d01be14f8a3500de31c451d8a391802130c2b9406f80de15cc1368a3b1802198451c406f90ba28ec17b80af0b82083c09681e1180228e414f82ef0602198419482bd07a60f640c4406d947e11dc2764067942e0802032c22f0b1d018e17b81f0808f316402340359aae00d2030c26f12f608542a588f68047018c01180a700c22abc50f85eb11ce28e2011c02300c2018c0538aaf14721e243ad836b175d018e51f8061004607ac05382f709a216ac412829d05421e0c0e98c2b0009018651d8527132d017e05384c300be17bc55a405f9306130c1b58550804728e4053805f00c228fc0118aaf146a25ec2eb8bb08047029c02f802300c228fc557402380be09b451a8a3912ca018451f80a705ee0a7c0688b3d05de233c2ce8a0d04c2227444c8023029d018602f8a35014e018451c80cd155d) (q (ReplayFast.packedGroup 5 0x6004800f0002029c0088aa1027e0de44ef40039476003c00080a70006001c1368055003200ac00a8057147200dc00982df000a1e3401640039472000400780230006002c5e380f7014e079c17b88250505000e00780010012000c00880a7154204fc48f40038002002413682f7001a0c8414e822f04a2000c03483e7002e0b2c00d8290801b01740064019801e000448082a113750036000800f001a002400c87c3003a09b401181e700020f9c0d58069000e2d3c01f8041054e240200cc00100d2006200ec01d000201a400c401d800208cc17b806907ce163c160803d054e00c410a802d0009005e00b8000802b0244000400f806a28e4010800f118a2c1a007c789147100360048015146e1c64006800f003e16dc01c4015802a28dc38c8027008e007426d88c50726103a00ec001146e029c013827714760114008891e802b002400a803b003a28ec2a18014803b0094027801c804b000413680290022016a00ec033146e005401d801d004a28e401781ef008500be01980150076000451c8a37004a007404c8a3b04da0c1404f802f14721e34021402f805e1cfc60d4043883a28e2019c015146e011c019403b946a02140138a37008e002c01d4029801e003451b87cf003f000400f8090802b28e40148001000e02640f3804b002a009c0218a36802b00440e9813f002a28ec02484db00a50126000800701320154024404b8002009c0f38a370086075a014c04f0002001c04c81e7002200a40e94049800201a415382010fda033c52d4029806a0004003813f06f2277a00ac001000e09b402d40118002004400a8090804f009c0258006804f000402b8a3b00d20bdc053803d0042240417480551472009c01480510092260404880cf151101460008a3b00a20de455040498ea628dc10c85b10e4a012425e8a8880af008400080a713fd0156000800f002a09d44ef4051946e01443f8400380060e1a029c003010d01460018056809f000c1114035800600d2026c00300f9012e001808c8093000c0294037800600da023c003011100160018004808b000c1fb40438006263a01ec00304ad00ee001864c8073000c03b4033800614ea018c00300e900be0018072805b000c02a4029800601c2010c0030041009e001806e804b000c035401f80060f5200ec00300cd006e0018a728017000c5424009800600240f380008013001c005801b146e001c000801d004a00dc004801f12b2072c1048a39175e09c43c3878d0102025c04985550115009623e8006803f000405381d6803b00042f78007006e11f200dca39000e000c00d806b011a22c200dc0070006006c00e807f003d) (ReplayFast.packedGroup 0 0xc000804d1471))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40080000000008100a000000004000000086010000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40080000000008100a000000004000000086010000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40080000000008100a000000004000000086010000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 76, 85, 86, 91, 122, 157, 159, 168, 175, 215, 226, 229, 231, 235] 0x8a40080000000008100a000000004000000086010000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
