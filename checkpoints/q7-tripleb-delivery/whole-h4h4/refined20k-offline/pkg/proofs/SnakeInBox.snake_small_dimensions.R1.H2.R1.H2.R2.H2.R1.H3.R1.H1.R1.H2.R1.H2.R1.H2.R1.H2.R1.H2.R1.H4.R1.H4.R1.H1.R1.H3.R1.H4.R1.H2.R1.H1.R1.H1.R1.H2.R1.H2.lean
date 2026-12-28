import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x13225c4a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101b1) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be36c6789f)) (.fork (leaf 0x11218d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x10c163) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1111a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1101ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15687c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x10e1dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea35469855)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1111f7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023846f8dd)) (.fork (leaf 0x11018f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xce18c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1558fa)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x10716d) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1f23646a899)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a835) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15787e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba35462895)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21642b855) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c69853)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422744681d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b5)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b61742d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642a849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1857032aa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6704e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2544681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10817b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18bf102ae)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10e18d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631461883)) (.fork (leaf 0x103163) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa25449815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b3)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1111c7)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1121ef)) (.fork (leaf 0x14227c4d897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ea2d459835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742681d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x112a23)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021f43a86d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62d459893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x104139) (leaf 0x2023846e8a1)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x184f022aa)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xba15426845)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1578fe)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c48821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x101163) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e43b875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61bc3686b) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2cc53897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15587a)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1b235464859)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2981b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x188f0a2ac)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2981b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101bf)) (.fork (leaf 0xe619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xb614c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10d18f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10e1a1) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18c7112ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10f18d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19631c61883)) (.fork (leaf 0x107163) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e43b839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10e1c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1541a815)) (.fork (leaf 0x10e1b1) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f641038fda88173cb42048f2e87ff3e947d38a83150a076a1c4c86707110fb61be855887cf0df42ad43e19e063c521efcf6d040a3dba1eacffb07a90f765c6851d06910e9e1d3900487ab0e9c80143cd94f629e45ce43c9945e11dc5c643c78d2a1b6a0cfcb8510ce1dec5c287a3033e1e821e2c6b90d7e1c021d9c68f0c9d0ec63a581da875715a42ad43a9970e14741b143a79ffe082480043a594061a5451283a191fa27a21cfcb8310ce1a4c36c439d8ef62aaa0d8c1b1170d0e5634a8a2113d10e265c5887904a5095612a8b8a84a309445c5434d869a2e321c3cb8b04fa096a1c1c25b17150dd62ac8b9086e70bdc17881d286730c0419c43719706098c03980f286d7078c3a187770e750d96203840303b10d8e0d58b8686bf21bc43a8b9c86871b745c1433d93620cf21a0c9fb13e62e7219fc39d073e074a19ec9b303b50cee3708b8286730bec0e9432b8222044c0ec43298b0e155218fc55506330e641cb81d2862b0e341c581d2861f0d4c1ac81d885db40848184291852239da175c2911ce90ba61488e7285cf0a4473842e5852239ba110c2211b250b8e1108d9085c308846c742df8442363216ec2211b15090e1218d8485b7090c6c142d98486360216bc2431afd0b561218d7c848f091c6b442cf848e359a161c2471ac90b061238d62856f091c6b042b582be3562158c27b1a050abe13d8d00855b09ec67f42ab84f633f2154c24119c109361268cd0854f0934667426f84de330a140c26f198108e6659828104723292152c28119410a8e5c0862c827f2dec09f42a191b229b214dcb83006e03ba14cc7170e322e7214bc8b314fa291214ace8b1d1a0a4e46d82d517190a4673581e51cd90a360d38b8682c72dfc3ad816285172b5c5c3804b17190a265c287a7182a1e92139ccd90102336a123cd5d03c6357a121cd791af61d6a11ecd951b2e088e0c58b868443361c0fa8d88843f35246a38d1d17aa347a10dc0fb1a65057e0af8d431a6608740af827904f6350c10d8cf31a0634540af827b0482350c10d8d451a5634b468e8d1f1a2234041448cf0843b341c5e88d08843734cc6748bc519d5057e145815f04f6341413c8cf704e6339c1268cd70442087c111823d0486087410d902f205a319a10dc21b18e9087610e8c828487090c646423d847a326a111c2231955087e10f8cba8443091c664415f84f609e4120824d04de346468d8d091a0633cc67a8ceb19c63344661828d047208846518ca5193e324c0af8c90851b32cc3768cae851709ec13c82411a5e34c468e8d1f050e34546818cf50513338466c8bbd19b50a1e68f8d1d1a0e2f3468442818502323c0ef8c9085030884649427b99f207cc67d4279848209cc672424184f209ec1208239044232d465b8caf1946329464f8c9302b6324213dc26f198909e61268cd284e709cc1378247198d09ce1268cd484df32f40f38cbe849b332c0f08ccc848f087c1208cb8843f088c10f8ca8844708f41118c98847b090c11e8c8a8487090c123902d20563192123c21b18e5090e10e8c808483087c11c8ca6843f088c10f8c96844708f41118c88847b08f4120902b2052318a120c21b18e108f610e8c7e8473087c1108c94843f088c10f8c868447088c11c9029204e318211cc21b18dd088e10e8c7c8443087c6428221044640948118c5c8447086c6354221843a31e210fc21f0442409c8128c5e8443086c636421f98f608765bf8c7684372dec634420d8012304c005420b8012304400542098012303c00542078012303400542058012301c00541f980122fa400541f7800a2eb400341f5800a2eac00341f3800a2ea400341e7800a2e9c00341e580022e9400141e380022e8c00141e180022e8400141df80022e7c00141db97022df45cc41d996fe2dec5cb41d596fa2e045ca41d396f62dfc5c941d180162ddc00441cf80162dcc00441cd80162dbc00441cb96ae002a0e2c8ed000d06ce472800683471dbc003419f8ed6001a0cec769000d065e39b8002832b1ccc001417f8d12001a0bdc685000d05e6341800682ef192c00141758c82001a0b8c63d000d05be31b800682db18d400341618c66001a0afc5fd0005056e2fd800282ab001c2fc8004829b001c2fb80048293001c2fa8004828b001c2f980048283001c2f880048273000c2f68000826f000c2f48000826b000c2f380008267000c2f28000824b000c2f18000823f167c004411b85da001208bc2eb00090456174800482170b9c00240ff85ca001207ac2e3000903ae16e800481cb0b6c00240d185620002064c2af00010316155800081830a9c00040a985460002053c295001102960bd8004814705dc00240a182ea001204fc171000902760b78004813705b40024095826e0002043c1330001020e054800480e3029c002406b814a0012034c0a30009019e050800480cb027c0024063813a0012030c09b0009017e035800080bb01a4000405b80ce000202bc0610009014e02f8004809f0174002403980b60012016c057000900ae0298004805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbaa174cfbf05d117867de82e885cf3d7c17342e19eba0b822efcf5b0bbe13147b345df87be3dca2eecf070bb73be42eccee309bf3b34266c2951d6d0b7e74382de85b33a1416c42d79d060b5a263ce7f05810a5617284c7099a39f414a8e8e899b133474e44c7898e3aaa148ce4b05210aae72382aa854f391415344cf9c820a92172c5d705ca133c71f84df1ca5133e2678e608baf38a42e8ce130b9f37f42e6cde70b8f37642dacdc905bb36dc16ac23d1b4d0ade6a68272847b134c11e82dd05aa35bc6a582b6847b08f46cc44d39a6a12fe6858d208357327c0d542ed993a06aa158c2ed056212fc80b42b18562407a176c2ed09a612fc80a44d385624072175c2eb1fae130c7e642eb882e3f82174c2e91faa130c7e542e9882e3f7a173c2e7098a3daa173c3df1eed0b8617084c51ed10b861ef8f7485bf0b7c17082951d2d0b862668ea485bf131c75942d985b20b7c14a8e9485bf133475142d9898e3ac216bc2d705b20a5474942d9899a3a8216bc4c71d5d0b0616082d7052a3a4216bc4cd1d3d0b062638eac85230a4416084df1cb50b062678e6885570bac15584df1cb10aae2678e66854f0ba415384df1cad0a9e2678e64854b0b9c15284df1ca90a962678e6285030a0417080b51ae60b62140c23d1b3909ce13982df05ae0b046b84273847a366a0d5c2ab035609cc1538281054a134a2d4c619006e2e0a18fcb910b060c7a046c1e1011916860f2890311a622922cfc1e10caa193a2cec1e10cba193a2cdc1e100e601b225ec1e5097916660f080ad011b023403644b183be12c2231c1e3083d118653c8a7b08c611822cbc1e100ea0dfc03643b383c20eca1cdcb9107360ca22cacb8b04c6096a0d3c0c303c2023c1bf81a68b1b0ff45e183f68b132e0c36d8c1d067516164f38c2d13dd095e5c5825317be095a055c1f3015515762ae8b908b0307e444c457d8f522e122bdc1e5114915e61048b588aef07dc477457584161752079c0f3170515c636c8b828ad71b6c5c1455990a62e2a2abc84f171515560f9868c856707941594205840a28d22a8c1e30275121e10284868a9f07d43b9454d83c201b2076c0ed170503be0778b8281e303c45c1402f83be00ba0d6c1ad170d0bbe0fb82ee830307d40c04539840e14e20d4c1a9170d14ee0f1873a868f0d1c5c645378f4e2e1229ac7a1170914ce1058b62869f0d3c5c64345868a2e32298c20d16d914be2ab8b908a5b095c5c5425984b22e2a289c1e10c9d143e4288b8a89ef21345c542c3841a1782137cacb093e290205ac2c3016a35446a98d491a8e087c13780b51aa20ab66a3870f1a9109be5c181191a6634dc691826f043b341c3588d08816b13dc1568d33043a0ab4699850f09ee02d41378d251a160aac0d58273054e0a0426982a5193a2ec464f450f855a34cc27b8b831a3e348c05a826e843b3474691821d04dd02d668380b51a1114261fc8365080a10040dd81bf1735141e4f28c4d13d513f65558c4f1545134e2698cb0855b0ab469d44c189823fd227cc4c11fe513de1568d3c84e709cc66e41ab835633b2278cacf155513b67e78ad91fa1139e76f835b1dc1138e70788211c21137e728888b1c9d136e70e8e0f1c222f9a26ccedf129e3b8226bc6ad1099135619b8baf06650d0655d84b8856b032c2e1825c835f06bc5c342af868227aa07bcb8301ee2ebc07942a98eee1dfc0ea42878aaa2e4213dc34b171909e63c0878303a9091e0ef860684871d445c2424192da25a40ea4221880a10045cd421b93d231544f2415f89aa135c1108243049a35dc12382af0552057c120827904f635646a38d5b1a0e0a1c10d8d091a0e35246a38cd919b6036435b8b828437338467a821b1a1235243718cea8437340c6788d011a2e34ac10d8d3e85530aa468882b5043e349a157c2b5043e0abc6958d4102be356a26bc23d1b4113566d18db2859f08f46cf424d859e13541568d41049a0abc69644d59aae0ab469d8d331aaa35245eb8d46855b09346948d27050e09be11c8d0c849b08e41548d1284730ab426a84d7049a09bc269823889af09cc66f44d5835633ba269c4d3195a18ac65744d3971a2e1c657804d1959133e72e81f91cbd133674c81f71d35131e75389111d5113167b083c91ec5130e5c28fc5159a3f1a260cff1093e3fba25fd0110416404a158d019041a406a157c2a91a2e0ac40d5827919e50aa615784bf04e60aa225fc1ab19e108f66ca823d17161e146cb41ab99d219ec67541a780ee01b204ecb87034e02740d544bd85960c1c15944b99556314c55244b18d2218343034377948a3114523436d86ee0db40ec44a981160762253c08300d207aa252c55b1721128e3d18b848447088c3be8b8a893f15ac5c8449b8dfe05e424cc70903b512164358b84890714042818b9a89031b7c5c1432b8656076401a80f888ff241448581d488f702dc05d81d288f3125424981d288ef2e341e4834e82f31bfc0bc86fa88e308540ec44638e4e1ca45ce446194fe29ec53c8a7d03b61c843918b9c888b3e945408fa6888707ac5dc81ee88831edc3d98b9c88732e1c5c683dd0a3a0ea41a281a701d610ce04e81d888632f640d6434986922e32217cdcb1bb5086670782191c21094e1298b8a88571c2c3d68898884f2e1c0d88bdb06c5108e5378c4714e5107e3a2873a882f) (ReplayFast.packedGroup 6 0x20c622b83b8904b3b245c68ee91dd6136475a85d090431a9c37040f181de0194078481f88ea024c1f944998e0e126240bc6ff183e1c0a40aca0313d1202e0f480a303d9202615d8336900f2e143a78acd0a6920165c2874f157614d2315c9070fcd0136026862b1719046610f82b7023234ca401c6a90ef2189c33e426f915a09ba196c32d17ea0cd2400c3b717fe0ee23ffc37d0ff315a41dc47e794421ab44f246f989da1be2303c76b0c0d177e3b585de8bcb0bb42f244c78e42131a16bc72105ad16d617681ab0b6a38c216cc72105b117ce39085f2849b0bb412640b585da02d2152c2ed0e4206ac152429583560bb439082948b970bb40d585ca89a70bb40d584d285cb06ac39082ed05c90b060d582ed0e420b0477d47e583560bb42da8e2a85bb0bb40d582dc85ab0bb40d582d4856f0bb40d582b6843f0bb40d5821e897f0bb40d584bf1c09179e0af85e68c3f13b430f44c189da1302174c4ed05d11f4e27685e08c1f3de430746099ef21822170c76b05c10b9e3b58f5305cd1f467bc8f7c8f833de47bf41878306061c0e947bf83b619044668a708f7b1e742438b9a8f6f03fc0ec457d970a15f461784a28f67383c1178e108f5b0d6401a83348f572e2c13182568ab72e442c3855a8e6f3c1420587368f53090c3a781f08f4f22bc52547a59716062413a82588f472e2c13b80b10a591e860d582ed1b6a0b723cec35506ae2e6a163c30f058e0d3a305c6230c16091a3cdcdc50f6a2e123cac3a709f21da61ea87688f27203c61c880c847322043eb82388f1b2b0438e478b817e098c2e182568f0b0f2451083448efb1474294877391fa2ae4556477190ce01fc5c1476f88ee0a4a3b1c8af1481057e1768da30ec6057a176cd6b048635b20d5cb85035616a4176476b9eae11647aa4769a01e0ac23b1c24d0169116e35386730a251146228845b17350b2616484030b1904666a481191a8d1d86224843e8ebf1a9c35581d486d707543ac836a82db1c040b686fa8ebb1c2c3868b9c8ea7076c312849a8ea31c1c3368700807700c401d802e876719cc1d947499716062413e8250859b2e1c0248b870a4205740c3828c810b0b34159406f810a01ba3a1c7130e222e7238fcb8b04ea1c7a39fcdc50382371a39ece0f1052384239dcdb509991cde78682739e423cda11cc6731019087e11c821f04e51cd677487339d7a3b4a398cdc50f62371a397c0f3005a03ba209cf2d08263cba396cf871f311cae6f28dec84ab09f412a47299c1e20b4708472590321c9236cc81b0db11c9e6a48d470253048c09481d88e4b207c5ce47239e4a3cea037c06f0a991c8673c82bd1cf51c7e0c4825082e314d40b885368e3b0aa455247199f161c5e7ce8fae8df3187c2f083a709f21bd614083d505b51bbe40e85548ddb09fc5cd46eb9bda380a329cab90ca51b9e383866f0e011b965c886e38ad214ba370c6750a2519965c1866510e615c2130cb8b04c209c41c146df97061c1c32f83428ca7190432946dd817202f40e946db93ee28141e646d98eae2052369c67b011e1bea362cab315591b0e45a8a3e86532e44194412b825a04ac5cd46b997221ade2c386308d6b13dc61a85588d3b2e0c23086410c261622346cb9d079a2b14522468b88da02cc21f468984ea0972342c79d0f360dda341c7790eea075233fc66d104a203a33ec611048d05ee0bd817f0e01199e3ba84628cbb2e0c3308707068519563568b8313fa198438388670685194e5248a4711661d340ed41c5948e0714520464b93ea28041e6464790c219163bd8858836b06d40dd83648c8329f453f81da8b3f199c2cf4431970e10c41b1463f8ad22e4231ec77b15762aba31bc2fd017a188231ac8af0b4118ce15c82b28c630eac5c8462d8922123c0e943418ef60d02310c033031a00ba2eec6a50a25176e2058f3a8bb33c2479145d79dca3bea14ac2951d9d174675c8ece899f3ae476a44c7899e131a2e7ce151c55173670a8e308b9712fc6ff45c99bd237fa2e3cde91c090b7616e8dda89bf36a46df44cd9b5236e2172c2e50bba3c7a172c2e50bb63c2a172c2c10bb23bf2160c2a509be3b9a152c295099a3b4214ac295054a0b041728e80852b0a5475d42a58b8e0a942eb8e428b8f16d42e88e2c8b6b134c2e78e1689a712fc2e68e00897f12fc2e38dea897f0b742da8ddc85bb0b5416e8dcc85ab08f416a8dba847b0adc11e8daa885721c40fc842a88fb078405b806d80ea01b2171cb5d0c610a3e5ad88be82d70a3c0b540d788fa035a119c5cb0465059e2e58166839317240e4423984720b8a139c2391a6e09cc2698d4e856f08e415b84bf1a71130617584c08c3f178c260461d9f423ed230dcfa31f6518667d08fb28c1f3e047c846099f023e3a303cf5105cd180e7958f408bff3cac79f45fd9e523cfa2fdcf031e2d17e676d8ef08bef3b7477845f59dba3bca2f9c2df1d890a4671b82908be338e414845ef9c1a38822f6ce0b1c4117a67068e228bcf378c6fa415f82be3752171cd37056d08e617182391a1d0b8e6858d248563402415842dba00e0ac2167d00920190a06803900c816b02d46e0415f816a057c6e1424d850236b205ac5e7059e0b8c16d80b5049a35d22f3c2811b6117961408dae8563402c15843a79ffa0e9a260cfeb098113e67f384f885d73f0c17545e39f82))) (q (q (ReplayFast.packedGroup 6 0x179e6eb85e682bf375c0af8de31bed2e3e5a183a687ab2d0c1ea4b898e363bfa5bfcdd71bc12df66eb8dde96f71c6c7804b77954221625b9c75914d92dbe4fe86a113cd2dae350885885831a4c51486e70ea50a966eb871b043a0a942eb8b4b05811e565a184c10f292d6e10c8df896b3092c12780bb16b22d6c5c8831f11d2160c24f8b690aa2090c1698b8515762dac2908b8696d713245408a4696d305645c34b679c3637942e44b6595762d8e3bd8aa496b702ec05b862d17212d665c68b59169a0d045c24b598d5e02fc1278b8d1722160c143838112352d5e510890713d12d566eb821d1b460b722e6c5cd054d2d4e5308aa496a32aec5554b4f91021f0c323447388e60b0a5a6c48d091611ea5a5cec911de3b2a5a1cff7168e3fe24e4ce0909b5210e4218b8c868706d44e48220845f0d0c60b833a845708bc11581d896830de45c885c30d712cf64438f9c966b0d941dd4b3394fa29222e7c5cf098d2cb60188890965716a45c2447d81220dfc23e450b85ea1e745cd850b069d2c8e53e883696330d941be83c2960709d45c54afd971a11d402588c295cf1a8457348c3971a147417a8344856f087415b88c287cf161c1f34afb93f209042c24af98fa23b5a38cc9a90e312bce04081e895df161c1be856906ea302c3184aed861e089c3ce42b7855a0ada574c57b03a92b9e433850e95cb17045c54ae38cf226b2570c9a108d22a4256fcb8d058a11cc1a74ad98f0214ea569ca71189229ca566c24314810db676f836d1dc12b1e1538e191c5d2b1605281d885930df41b282c907f202240ec4abf877201a41e042a794ae0a9a263ca57098d0aae52b82aa8be3295c2f8429194ae0a42152ca5705490a5652b82948583295c1604abd83b20d9415d83be95671a5450189f0954f2b5c5564a99971617045464a9580ba017c1f94a93813e0762031c3fd00c60fca548c44706f210fa1ccc69310c62162047c399011e166a547ce1d09b6138c3954a8d97161e945e5871e923b37143dc8dc682e305c448e85369517159c2ba4a89932e26545204a8790ba21a45ce4a858c1a0752541c1f703b52536032894c94d32e34290804b0689299e3ac853a81c3038406f833489bb14a426e8aaa94c32aec5c249d19706274460a865c94af38f44dc8e3a816b02d452acdb51b791c6e77b83811de914a62948b8d15ad1b0e592881d1036190436181da8e2b1c5438d81da9497222c12e40f19706098c0784a438cf205b251fcb8d009611bc1a24a3d8cb2144a51acaad186e2a8a517c241112528b65a08530915722ac120857a944f1a4c42c4a259716098c23d825293ff2e1430989fe942307bc46880a5061d283e145828c941301fc0f449ff82de15f24e3c135138d18a631486270689276e305864093ab18a4313834893a32e0c33087070901273e7d582e8939707d424c49c9836e06fc1b249c7855212c24e2ce0f045638424dfc3bf177e0f023e0c56f0ae91c765c58253179e09622f7cabb0e3917a62f785e91c1e38447038be71bf11c862e08479050d183e4878aa48c13098c12e41cb9482072c52242e785ce183a16bc2e70c110a9e15382d6816b02d46e9460f8f82183a2efc7c11f190b7e2ef8f331e950b6616c872105be3b1a4dec2d91d851f4616c8ec08bbf177c3e842e19e9e0b824d0c0cd134114a62948b8693732e1413688791705241641c84389193232448249b788d20f244d84621860218824aac13912a90e2e247838a904325e441048a391462e2a4dac6b5171518d64b48634917b0af45be88bc8f371e6c6e344df8bca137a4d8c9fd0d2a27aa4d7c90f121a07524d5cb9108f214ba4d4cf4d05c12696024802e9343033c0e9499f970a183440247478e8e14ea4cdca7d119e29ba4bdcb910b8612924afcb230a65257613181ec92b325540ea495788de10fa4aac13702661f141b549518186031c0e946078c0e18224a7c04d170d25365c1807901ed252e487890d1245250e56b863c927f3cdc49dc7d11e92177a49ac8671229070e6e281c31b8d24be034808303d90196032806b03d924b65c18343182a1202494c77b10ce2164491c7d70faa0752490c99b133e290248ec1a303b5246e4838a2113c923b603288ec92332c7c29944859716121448ac50f187e155a489c907117d2416454857a91e322bc2bd48ef9dbe2ff477048ed80d607aa474cb910a5e300c2ae46a39172075448689e4823304643518d09043e34cc15680b11a3a0ada08ccb831a3e1ac4684811891cb2b5c15048e38d36195c3e388a491bb1d3c46dcabb1481235608a81d891a307a403381ee918f37e42718e031c31230e5c18d1f02311c663e987c10e3120ce3518832917f27bc61489e488e3084c23848bb8ad2157a45cc97512f20752453c90d12ea279a452c9790cee144a1c5c38b05720bc404248998326003418080331131136e70f84db1bf2380a451c2591796094244ecb8d04f62fb41a4489b970621cc44b489983a611ec017473d8e7a1ca40ed48979706280c30b856a912727f44f3489186662fac198488f8072014c076488d88b227aa443c7c11f1521be049885490b70aec0ec485797d60ef242ac3f917da0fda428c3c117760eea425c4751719210e02583dc9083024c1fc4839971a2e1c021851d0692015c1d44837948630bc524483591ae15ea419ca0313cd) (ReplayFast.packedGroup 6 0x20da14cca7914f60a62054c0a91816030424a8c510d5a31ec10d88810cce26d46384c7f8afe11ca63ec94f00961bea63dc6ad01520304605849518a20af450b8a23110231e633389b50fae31d63bd8c7398da143a054c2f50ef602a24edc9b910ce03ba054c0a913b631cc356851d0436252c26b81890c1213fc5e08313113931ce35685c10436135c4a54c718fae26ba1dac29311b209ea1d1c3b5074614ba4edc881015228841e4851d0692288c50b86ad057a31d418984ff031231ca054c77b18f231d433388e9093e010c28e8a2118de288c50b88810d5a0af46388189157613fc41b8a41062629e453d824308ee1dbc54380a910b231443eb8551135e052c47881d9124607cc4ed4c798cce253c356804b11021bec3398c77935e086a638c66711021ab426b850f18e131d65118a1711021ab415e85c118e7143c26b87d518e31f5c6364c6f81ca03d423b4c6d90d221741e68abb135e2abc41b8acf16362a1a22fc50308bd1cee26f873b16f931ae3a28a4098a306246284c618b8202c46304c69942e0aba633c04306b22272632cb830d42219c32a8aef0c81318e0c281d28c6f012431b4c61831209f43044c5f8d5a2d5a414c829150608aa62eca75186629c262bc83f154520be417857897731a4c5dc4c53925e0762628c47b0c11313e77685fa8b9734745c18d330b960ab42e784e317d131365308a4089b3136475a4acd856e0e5468f491f9322263456648b7916e247a606c30517911cf65c68ecb09ce3032167c73d03ce2e82158c2cf05610b8679b82e092af0df437240b38166255a61bc9bd1dad2b0e1e68b9d158629125a4cb49186d21062c388409897127c4744ba7915e20d216dc49f0a5d0a0614082da8f7f2e9c3df4c49811e011423c43ab86fa0eaa463c8c70f29310e6a487151a8d1b8e3718c09186d30fe604852e987b0bcc4ab4c3b843e133261cceed16fd30de1c283aa985f0adc3d08d1e985715a403f81ec8df33c9c2ec86f887331f0c1cc45db9846176a603cde51bda171c6034c279e4e3cea5f4cde5098f134c2e78b5b098d2bb650e86ad13d528f657682250f391a6634c8a3c915723e409c88aa913304945f445f18022003c44c42d98be20b62148c29105b117ce2f885f2971f0a442f942cf971e0b3a140cb8f050117ee5bd85fa98472dec7894b7f96f63c4205ac0b516fd0aae71a82aa96fb37445be450b8a162e32570c2f315c130066118b908e431c845c844d789ae2e2a5e2cbc517212fde5fb8b90977330045c54aef97722e0a52bcaef17210f9e1f38b90938f04944e3465b92da196a117c65714ad02b61178b82811f02b404748f794c21372401c8f71005199e3ea87590ccd04fe121813e8547253c1514c238ad20c541ba46f99e763cdc37c459980e61662505ca7f0eaa2b4a102c461040a0f3248cc2bf0565023603b808c8fcb282c48c44c78fca131a610c86d10be0f322dac90715450a9e2da82a6983b2ae445b8a4098331a6c34f81d4922728644894c178cde15525cfc499173e126a310cf931f0611143104c15885e171a609ca1d0ebe27aa139c27305c12e267758b888baf170c2eb4c1189c638625fecbfd07f92a2e1698a8a97d304dc5f44c0f94fa233453a47bf82aa05140a687be89af220426b47c58bbe3e722ebc46905e6175a057c7c5015d2f0e75a8b8d1d96139c5e148ef8c4a205a412cb8911de2092606ced317e913de44086af017e13da603cbcd04323862602c9f911fa279a601ce33055530063e188630ab12ff6031805711a92fee6e78b7c97ef15a41f6465b8cb61f1a5facee917110a6614c864097df0184041885497db0c645e24be98d3628ba3e3c7c708b52f9e3d681d885df0d4c177474d8fae2e8a2a7c75714fe1d3440d854e97cb10bc6f74bdf885e17225eec36509512f6e75f8ed297b319ec3824bd79dd22f565c48f0c97a32e34162835306992f3e5d081f70e792f366f78b679bf2231c7018b6697973c8449f44a987fa0fe416284a88f2b38bc153460383b20c3c17745cb9a3a2e0c69982ad0b95176e79286030bb6181c4d48619110e3e747d787d30f292f2616582b2978b15cc2b184a49517018c18747478e6a2e2237cc2d705c2188630c88870e2e1be2057c7590e8d011602280af0c41175e1c8844d017e10fa22fc26b08be2a2a14ac29509ce175a5e1c5d10bad2f0605f86b112352ef643a853297771f143e381d49773184c38485888d170e44226868a97532e945d44bb384e2097c12c4bb18932162251ec7d714792ebe44588a2974f30cc5d34bad915e29225d5c907144227b25d4cba70ea51cd67658b8d1d6a139c39a4a3d8cee28f2207c41303b23cb42078f2e974f05140a68b988ea71d443a949cf9f5e3e644e78794974b05040a48b98974719641d94b33916a2cca5d0ce0f045638425cfcc210e092e663208a75084623343ab81da972f1d5c21146e397220e143714b9583e6076a5c9c2950bad2dce5b981d494af1f1c1d947f58fea1fcc53644f989f20f523d0c961143a26c238dcdd7043a1e8237ccb430df1175e38d85d68b6b08746eb85b48bf71c6c2fd43e18e360f8214ac21d1bae0a522e5c21d1bae172a269c21d1bae134a172c71b1bae087452b82e48fcb08746eb87e485bb08746eb82dc85ab087416a421f843a087a217cdd7085d12fe6eb821d097d)) (q (ReplayFast.packedGroup 6 0xf842fe412b80de2e0c350886715de27f4333888108d21954320851d10b21f5c55d80e5135e0e7a07acac90fc901ce7c984b680df2204356806f0b8222dc4da87d5135e01bc03985c10b7e03d403780730b8205ea07ac0f50b0901ce356888100de17044da85bf116e1f5463b406f8a3a01cc510895709261254333806f02563144138827f0536012423c81e1135d04ae35681a480df255c249849508be312428e807314421ab4440833f00de04ac4ab8493092a199c624851d00e628841e486ad11020cfc037896f12da25a462a8241178a1a0c0ef847902f611ec6288abb0b3609c413f84b10cf61e74053847713aa2e6c1e9870508a604b20bdc96d12d21a0c35686670482182c50b8a231102143c434885d079a261c34282470dd21bc455d8c790c7a200c45a898b159e076c0bd8a86825716144fc89fd08b2029c07a847b18a209c413f829b129e012423c831906e2166c5e2812b17b10c8e23885f081eb285c51186ad11021dec55d8c79188a03d2096c12d090d05ee415855481eb285c51189fb0d5a2204287885d079a22dc333863d18f22b3c4578993150e075459785790c1620ac1d840738d5a03d410d817b0926125462480730cce1bb40d2417b8d5a03d410d866702f631840d2c8b7135d05ee35680f5043601cc1cd85dc81eb11a41c8844d0c6e1a2c21f8073017211e41944073910201cc2df8c80814f14041ab84d480e71ab40398493092a117c333821b06461772039c6ad00e61ab43338241034a25bc1438667048215fc5a386ad178a01bc5e48c4b0a3a2aec3bd8881067e11a44ef845f0c16061407883b103e619b40bc817b18fa275440789050f3a1d6c05340738dba1ab46258abb0ef622041c885d7116e26d428782870faa21a442e8b4700e626bc07a8b6f10062ccc457899313e62b545678923079a2e7430585a70af11b7610d85dd93d6243448785dc8b4f20ac0ed445f88d20e4436e433f8b4e117a059c44d067e02ca3a6c35306b21d3245bc881116d26260a881d8916f1f5c4da48038e9629fc1bb46ed831211ec13a86088c2309c437644b1896218441ad88b68bbb220433381d5124619cc22d89990bb9039632a80e507611d363468a3c8aef0b141a744b1900632221cfc3770e8a1d2c5c1886715de27441d881db188a23243a6868303aa1834258839f13aa18a44cb835b052615da4c3c987131220da1d8c641148e2ccc1d84bb18f3a120c19b417182e2291a053c0a703592dde5c1886717612dbe4d7863c80df01bc5c84ae98dfe05e414c49db90ce289a0dcc1b903b12676021834890470a4c2bd46dd8dba113421f4761943a1ab4283418d831a318a38ac75b05191a36116822903b117c60a8820e8afb368c39d442b8c2616240ba857c8747219c3bd8b6f16d61f544d7406f80de31945c1869310ce2bbc32a82bd1102199c41b8b1b163e03943a685f1142e288c4d783a303b61d2c215868c8be30af45c189fd0cce319441b80e50e9a1a4c07a442b904610aa1d1cb830d26219c1d1459d8cf20cf44678b4513590e8e464868303aa183425886e90b1103d64d789f081cb2e0c4fe8241131e18341cf40a981ca03d413d406f8152030424a806f0dba0c241c885bf03af11a43b040f78c160752078c907128502a603785bf074501ce3bd89af0c7a143c4f88ad513e631b2037c6ad057a1474054888b01e225bc4b4896d0d06075c1e489d91442285c511859d1816267433382f508be319c1208c6f03be11e4039808f178a17c4131824504fe09c42a6806f0f3a19ec0ec89d50e0a07d440584b1093e03dc59187148be31ab415e8c788b3b03c44b4896d0d061ab40eb89d9015225bc63a82870cce0904305857f0ae6288c50b83c918aa222c15e851d05ea117c55d8c7918da0b6c13e8271106e14cc3ce8c7a864725b43568c7683af03c43568c84834b243c10d40f181e2199c24a8c0b0152222c35682bd0a3a06945108a1714461dec63c8263048a09fc138829b009211e40f089af13ce2dbc22c81d68537117c17a889d0be22fb43ce41d79816117c24a82f50a3a253c0248479063201cc5e2829b0f3a091c3b78ae8834b199c054888b0d5a0af44f5821b121e24344d789230ce626d413e85dc830315fc5cd40f198ea0bd405486ad0a3a075c1e48a21142e288c637851d05ea2aec3bd866718ce117c44582bd11d2312c41b8a410ac629e45408a7b04862a1c28788590312098c122827f04e21f5c27f879d135e0c8c19283dd16de03c40d081a501de06040ec41d7815231d417a888b0d5a0af428e89eb0436116455d890f121a312c52089230e8a26d45bb81d503120914339859d09fe0c944ed418183ae060263ac0a911161ab415e85c1136a1f543eb8c8b142e288c63a4c8b8152222c640c5c10d5a26d410d894a98e7173c5e140a9815231cc60580c1092a314435688810cce25b462a8c8b12da25a434186ad1901322e4d789e8991319f4643c94f113931ce17a80a90d5a31cc642c21b12da320e33389ae98e722044b689690d06315435682bd0a3a0f244ec8a171446199c120860b18e6199c44086830d5a1704640c50f1446285c15e8c6c98e731cc0c48c6109fe2aec6258c6d106e0c4c2998c7a98e7199c440896d12d21a0c35682bd18e531ee1e6864113aa1c443368704933b2c9446e45dd8b3e17740b6899d0c82) (ReplayFast.packedGroup 6 0x26c5db4333866e11641998b2b09aa15aa60bc7071366305a640c079061e038263dc907132d2ebe6da8b831a3a0ab45aa49878a522b5c44e479380f6261a37cc6f9175e1e4a331c6630aa9245647e8b62806702ec0198914976f2e1c0d78bb70361319e5c587c318cd31e663a8c77921a2ab263ac2a915552aa65548b8c98db19e450e88810d5a1c02633cb8b0ef6135a5cac731172a06e2607c5b718fd2c0e111877b170e2c0c1c14aa995ae11fc5544bed95ae303a0b8cb850e9e2aec5f682a902e12cd64058b3498a301fc40a4c3f9f26294a5f6c74f15760712163c2c703b12236223888c97630de44c94b1f9276102c79b4abf972230fc25241818ae60602545c03b03a5272e5c189fd0cb206924c4c0b50d2f368c12640d397061a5c069496785ea2ec225fc989170d02ce17980b2885710ac5c242dd85ba12fa48ac0110d090a2e56b828a825704ac5c640a785ea029a45bc8b7171522ae6338b8c8dc71b8c5c8482987562e421ccc88107311a2e1cb868a8d8b24545c540f590ee03d234cc82d105118be4b386988b5304d4455455b925e13de03e866a89b7007400c81b889a7008c00f81b889630aec20189be87ff2b3c36242db8ca2134a0bbc17717d90a3e5c68a8b05a60d3a0bbc907171a23f42738ecb1d6a0b6c21b89d713be10f4216842512221ac45c884f71716389c08c80bf019e033406585e517063474496862d08f234cc05a82ad0e0e1c343848fb70e16057c55d8c5102ee222c147852915aa2b3c6da857d16aa37cc6f785e91c12136c5c78c030bf21f4476b8eed0bf60ffc58f83b087ff2e442b48f05170e1c1c38483ff0c823e0c7c98e271fca2e3475a84b1094a2d1c15e8abf0b5206cc2ad45a9970e2e3424c81f5061e2d6c149855b8fee29ba258ca450e9e3794603855b0f2a102c6338df91d7a2f3c2e4873d0b9e12c2147cb83125a1c243838641155615dc3c88259148e0ddc52289b9093e0af42b884a5157e16a45a3833514ea0c3c0d989ca82ef2e4427b8b8b019a033c55d862d017e2e0c06589d705b61ac449687090e0e190423c8907171a23f4486890f13ba10dc4ef843d085a10944888c6d172203340678abb0c5a02fc5c180cb0d6224b438487070c8211e421b843d085a05dc37d894f051e033405f8b83171a14a41a28349170e03144d08187010e025462581ad046a08bc2b48a10851f2aac151862f051e1e445238377148a127c45e84a503662d1c53a4c6d855226bc55581e3032a065c5c385291342291c1bb8a450182031424f8abf16b60d14252830f129e2d1c0fa8a6f0366126a628cabb121a314463a874518d931d654d8a6718db26bc22d4c5195560aa422d4b1f96362c7a258cf0d09612c7e58f8b9c8f231e3c3c8857089ef1ac43bd890f121a314427b4c65804e11e2631c5291555314644080bf17061ac4486890f1251312e1a2828d018a02544d042db85b631265c586b1121e2434622c77b09ed30461878b5a89ef2e2c48a892310ce13dc5c1463f958a20e454942db97720b6c4d08bed03c603345c38187017e2e0c31f8c0d83c62e0c32b89ae8c7f18fc5fcc659135d18fe04a8087170e020421b84250c7e149e1de83b903d207ac25380ff04ca08d45628bb70a4e0d0c0d84ac5835e00ac5624bed886e10f43724b5b971a0d345db834e85b710dc2128b5b1772241c05f8437087a0b6c21680cf019a02fc5c18659018a07944ee89d712221ac415489af0e8a2aec5c1866106ee2a243208aef10ee21c45c8820588f22aac2948ad5069e0d6c10242db9706196455d82db17b31b4c15e8c0c96b72f240608b5a97932ee415c8c0c9773241c5c64b5b810227545c84b5195760ec2258cbc309612cb64dc88670a5928f65c28ac10c2e067a4e7cf83139d282615e83b893f306e45f449cf9f0e273a337c49903b619bc38141158576202408a89be939f3e4c22289ce93e70ae41dc41c183b2070414449d58ad20e141dc49a597722e2a4c4c431035e010c4c4499995ae28d2015c1af00560a324cbc6ad1442086a4c9c07d130f101c1de46dd971a148402586dd14d1223e5c68043111e12da4b7c979122521a656b89071469216e00b80110632161c1f94857971a0f2423b8bb7069920ae2c4833b0ad6020422c83b8903f098c2b48a08902b15a4405480f915a20d22f8c2130be1200e19c8b2d03a51e8e0378b8c8867015c219473f88b20d9433583c100fa216a32ac353058a195451084768cab27a422c880880cf019c32a46f991021e4a378c2bb16311bb62c3881e85172e34294828b068a1b765f983468da731ac4d7468b892612f21e1c07d125e0f0a342c187134919ae42b83ba8cab020c42b85a68c6f37b47048a8e8bbb23f440a45a78106019c1dd457784462d4225fc2b70bca36f45fd8def097e30441cf450f95762a92269c66b0a2512de5c6834717f20d32258cb7f0bfe1be222fc00d062a114e03b854c837337146e38b870e7e06e2217c36510a10f4e5c885c10dc90e8e5c582630f450e7e15b85e51b7a2fec266842f180e3794153c4d3054e2d6c2e6406f85ea01ba1cdc27d05690dc6445871486531ab45a7429b916a2c8a0d2c499125901be0378b9082f71b4c2cb412b86a615da072cabb100501be037812b17061a8433388811706219c577877b1576216407287d7074504ae3bd812a825b)))) (q (q (ReplayFast.packedGroup 6 0x32a2663c64118b933165a38cc3849e20a2660c65b163a26ba65fc1cf0e220a6265ec0cb0d5e32ea256c4ad096a0a344a78cba85df0d9415d82ee99232e1c0158c91115532ee37f8880990f07cc0bc830f190d32e62c188ba850f2e441434cb7849e2e7a659c2cb0c6532b619b81ee99531dec5b54c9f8eae305e53f8a6e96ef2e1c0258b768383093c0e08b9f9722255a5bbcb8702b2266e290828c9007234456281ee838307045c847cb89c22d4a163cb8d061e14844ce82c6838307045c2476199120254125824500960a320e0c1c10ec22cca0e0c77b15762ddc3b0899b09aa1f2c357823f0f9a2a9422c89fd09ea138424984950ad203c45c6837d0382045608a88d103d20764187805b10052dde3e5824b048a08fc5308b850ef62aa43b08b49970a2cce357890d121e2a12554caa509d2205402d8c6501392a16440892889ab23f426a499b970a0334067824f0f962d242b4823f0496266c5308023003611e4122877b15521d84433823f04961f2c4cd8a61019a033c31680cb08f2327c12286af08562a1465487e58c82221443e87e50cb92aa60e08a0783de08ac23880a5013e220433c866710261f5c5db8aa88fcb281c3f24a858ef62984011801b03ea0ddc121874505c60ddc3a281f5093e18be5998a4916ee22bc3178a8485c707bc11580a5182e076c3178b4505c62aa2215c1f5028a2e7c423883b08552e7e5cf816116ee2e1260bc661182d1f9661087e50799324604a8c8893371f2c11f8569070a266c579c8d1010e268406084470785266e06680cf0c5a093c5a4824b048a2bcc4b7c1f7133625bc0ec4af3887603340678cb315ae2e3465683850ad211e40658c9f0ec21abc1608cb315ae14a465683850f9615a464f876115e628f43b04af3893202a45798c6f819a033c23c883f19290b06160844705760c3c0cf496f8eb625ba579c7610932327c3e586af047e02b441580810d9618540f481db0cba0702054c0cb0d5e08fc06080a918de26844a7808715e63242659ccad019a033c31683850ad211e46598cb594fe2b4c3ab4cb38196327c3b086af093232bc64f87cb0d5e08fc27e80ad010207a412181c11963268c60e4caf858224445568a60833f0cd45308b2b033d0b0624c82c1088e0c3c15d8335170a2cac433882a85832e34160884714c212e227ec83f09f932b606680cf0c5a093c5a48479170e092c12281d903ce32944d08c89018a2b643ad88e5171a010c6558ca3195229ca56cc24504960334067847915b132ae2948363086609ea654c0cb0ec232863578ca10c81328e4238ca2994b025456c4ca394c22aaa650ca1d0dcd2b661518a0b970a269e55d839c92df233c53e8a75054714a401541c1810e1d845c387cb0496091411f82a30382032c06380c3020203ec08489511912079406880c51722229e2b484790666229c4b78630914f2d6c6508b8c838307045c8463184f216d2199c92f00fa019c05542a3943a1d8435785dd11fa2e4406780cd13422acc23c81e512f209e464a41c1810e1d845c387cb049e092c122823f0ad2070406780cd084a10dc21689a10c5a11e406080c507862d240cec2a317da2b5c2da88d911ca211c53a819d05810a8e5c68337182107063e58569047e0df42ad86af143a18c4446837d0ad2093c3b08459157e2d5c5c684a5168e25e43e689af121e2444453827917d6090c5c3824b048a269c5c681e700360074530804306b207041518a1d14fe29f432084990dce20ec1b188f706650a8e52282a305c6076c3aa8ca31415269e654856906fa093c2528b47157e1d844d3870918d9269e5c68a1d0ec22e1c35789a70e0e31b24d3c64103b607d43aa8a0b061e29bc56c8529134e21146524ca983ee0cdc0ec4ca598fa0ed2651ca6f0a520ed2171c99b0eb62eda151ca1d0292053433788bd11820b8c15146318ad218c402f805b0cd6017c12783d9094918c63e580870ec22e1c12582450d5e08fc6448631004b077c013802506fa19d42b48a1d194a0aec6518ca781e22e12651cb8d0ab6328a652c3c3066a0cbc2708a6119422e344b784b90f021a8a318c087049e0c540e980c1137e0f643184ca3994a298447b8ca2994b32841984675943a211c42487810d4622e433a8821078a2bb2651c243066e07041b14ca1866e0c3a64fc7610f9602ec05f80b701ce038c5c88c9d8f4215a440f808703a60c644f947618f962e0c5c887611937021c40f4761970602ec05b8b9103a6034406087611903258403f856910611d865c180bb016e074c06080d1191202fc11f8b910f96038612582450ec22f045768459193215a40704a11866e07c404f80a5176d03865c68c9d1902038419b8a111936110a64ec1e9048629844904c9b813e2eda64cc07f0ad227ca1cfcda3073d325e4a78529051931665248c3114891f364f48c5913cd1f2e3238b910f9a1f2c41e88490d5e326424a8493134211ec5c18a1d192d32665c286470f9a1f2c4d78b64992f267c351464791021abc3238b84992b23f4649cab915492c763c080ae8ca71c1c384875d163a194a507c529141d3246056883b0dfd16d656b85b4991f2e842e64c11971a0bcc6084c8d818a0d12645c77b13b53226064802903a52456560891489ab280c35784d518b227a2642cb91049e0a1e2c1837d050d135647e8832897f0d0c25f43378142) (q (ReplayFast.packedGroup 6 0x179405a815f0afa37cc2f489231b6a3ad45c8867f1e8600440788ecb1fca11147c98f8303823c64125823f048a093c3578b4f150a116c6f28b831a3e02045d08637016228442f98d330e4e17e45aa8c0705561f4476b8eed0bf6176c3a385cd0b92103c6fc467f81ae033406789dd08f22d922fbcabb0ef617dc078877b1722035c1e4824b047e091428e8493092a01bc27a88ab08f62e0c1be8beb073215a459a807d00ee319448245f796c6183c48689231102276c22b8b82863f161c1be8bdc802f0bd445540118bee093c00b80111722123c18f45f783820b4c06b83c9170e14845c88583152a12842488c8489430f240e98a21005300a425045f58bea17dc5a58ed68593160c164465588ea024c165885a899b0adc266464b916629f462c463f9b7a2fea310c2b70d2a347a301cb91070a25ea2a6c0750a9906ce5c68021004606ca177c023003a0bba1e3cb8309320f1a2c4ce071c390fb65c8858307d915263e689eb12f226ba250c0270689103e5c8858710510eae0ec863f19590a1e48e8b94839b0df42b4866a836711a460840d783662e0c05b80bb01ae07341438b910b0e093c1d54287970a07de4d38b650cce298c52e8239135d07365c8847917220df41e941b3881e12840d98b91018e030c23c83d2836706cc5c3840f0a922e3408c857d050e2e440e0824f0d5e2e7c24a849308f626840e681cf80de2e120e6cb87171a147417a88ab09ce26246f98d33175e37bc4e48f431d96057c2f48f931fca111478c8f831e0a102c52b8829039a37e45a382ab11020b642fc83e10bfa181c30c85dd1d6a1f4476b8eed16fe3c9479d89a9110e3e7427089cf12761cdc39e8ebd03ee37945c285c910ce32a43338c8f0fae073a0fbc8810f861b642c441b3881e15245c880d70496091411f81b314fa07dc5c38b8d0a3a0bd445585690c06298452282431862200c0f788d11525180e5918b848b1322043a8886303b6126c5c2877b13fd152614380d7049e1abc6238881175214f65a3882889430df45c8440f91022e144338abb19522d8c3338c70873f2b5c5d4428781ae093c5328a0b17221224143433396ca252c64541cf935e19520e6cdef14ae2d9a0e3c4550f81035e11f82450496093c65b8b91198a32f406b8cc3110229f4357853d0a9230242bf8a6f14ea2e1c3ad87590a52283c64b81af0df619cc3fd89af13d2086c22c81c703931dec5c241c790b21f2c2ba8343077a05ae3b88b8482d32b5c425828a82cb086c4fe890f048227aa06bc2451722035c65b824b02ca031c0618479141e282a0b2c6af048a2e4406b816b02ca21f40e68cbf039e29fc6628cb704962ba4380866d0ce619040b484ad0c4605bc64b87f516e616044868c5682d71abc5c880d7048a092c662816b141e325c65b88810df619cc0e48c0914de327c3ac8169038d0726122824b01ae2e44662816b192e283c35788810df619cc33d8529051a009c0e0881715ae2e341518cb703920df424c885503ea0d920e4cb83016e2d6423c8a6f0eb2071e4d7817596ca2e120b5ccb7049609143578a7514ee2d64248848f1706254425687570931059665b8cbd01ae059453f8b91141605a612582450d5e13a424a8493051a11ec4a8894f1706126440b41658232179405a815f17220704127824b048a1abc11f8ad50afa37cc2f48165092a124c54e847b13d21b6c5c1416595ae2b543258eb50a52283c5298c3f054629fc7f28b911e323edc4148b8d09ce0a344a78d331d9636d46218f43088a3e0c29e85871bf2220440b8e07093605e45478d1f03b617cc5aa81750bf22f346e382ab0fa23b5c77685fb0bb61cf475e816500460cdc5c28b4f1005059620785fd0c0e18844d48f3b1e4a2dfc782821b19820e7a06bccbd198a2e4465b824b048a1d6c25a8a6f14da305c2948cc30a7a161c440816b1722161c44085490a7a2b54294875b0496091435781cf197e19fc0ed81e701ae02dc0618b8315d2217c4a78161013a15ac2c4873e81af2e4404a852915ae2e1c2c3888115aa32fc250867b0eb619fc0ed81cf0a9214f45c6824b048a1abc11f8c8906661d6c5c88587110219fc0ed81e715ae2b5429484b5012a00442498cc902c605a40b280d70392332c65f81f9039e22041228b8d04961abc05880b715d21c04644894f0cda0d8c44e81db06ae05bc0e3433388f625440e98b8315d2009c42f816102de027444e856b067616242c0830f08b202041de881900e20cca250cb8d0d5e1c0463e80c302121d84646895082d7180c56a8529096a025412582450d5e005405b80c31706126c36d894f13d2027454e8163092e05ac25046038c0602746328cc88c07091412586af15ae14a46488095171a2e4454084b502c6333423d80c1018a115c1b28b1900f6180a666c167093a05a406b8ad51706332c36d801113d22a7424b4ccb83a6034c06281090515192e47e864b13d133265c3875b02a208e45c28c8396ca320a65eccc5172232dc1258245019e033405f862d1706332c2948ad7171a11a46648ccd0eb6025460b8c890932312c4a78cbc999b33245c88ccb048a32dc66280cd019e18b405f8b830496325c65e8499193d332644082451996092c3578cb71722331406580cd019e18b405f8b8314fa29bc3ad8c970df61fec6644ccb996e03345c880cf08f2282a664cb8510ce) (ReplayFast.packedGroup 6 0x21d64fd887512bd30c656088fd154930be4d785ee9847078403a8c79187e2d9a60bc4f905611c66391871909f130567c38c1485bf3cdc16f461b910e186a60ac8871f3d2e5638d85e88c3f3f9430f44c19fca130227ccfe509f12d9e1bb8b6695d30df45744ae795ce2e2a566cacd170d06ce0d98b8c8b8f1e142e3403385e227fa006c00d00652d665ac8b948f0b137c3c24c0b987e0dda604c3e10bfd2d9e5b38a469277115c18a893a979f115c55e4a8387ae19aa0bdc1df0c4e05ec0e947318e6224745414bcd8b862a425deca1713ea27a2548c46905e62a425cacec9171a30dc5ca4ba78116101c42a41b3858a06ca39ecebf1da61cf25c9c4d917252e5661c84d913492a0e54181b8971310bc15d81b896ff0e2c5494b7396e6380a5bec7430e0117462e88f0c96e7368c3c2497b97ea25ea5b3cc59093e28225accc371681269675e89a496ab2f9460a49a592c6269236ecb8d05a611d436e4b4b870a111c61e4b4189ce30e23fcc07f0ff12ba62b9856106e92b9633f8de50c6d24a675e8928899f3afc2674ae3911622041284acd8a4228fa55acacb164228045de4a2d95aa28b212acb8b016209524d2cc39134a2d2c7694a95971609d405b8594952700cc0e9445381220dfc22944b7858a12da547cb8d06aa11941a74a578256076226fc4df16fa36d426644bf897e2e1a4e5cc150f2b2b1c3ca82198432272a51fcb87009609f404e44bf880e100c25f49cf9722160c5fb49cb9bf22f7a310c62116fa36d461d42b58bce0ad21b5c71b0faa17a433f836a937b321c5c649a59dde2dfa4bdceef184517ee77785fa8beb26f42fa4963937a3b62494c7d11db11e5670d8794904b26246f8480f816a37c23eac0b51be51c6e05a815e8b8f1c6c2e345c98e3617223c2c71b1bdd137e15b84de8e6f0adc2f24621843e137a16ec6a713950a9e16e82a68bef061441242f795ae2aaa019c2f70065103e2078b9085df0b1417744f792c62e9a1cdc8f912ea203a15ac5e905690dae6018290856b13dc14840b3970a2624059815f056a37c42f48b8f0be6389c712863706d62e4413b85990ef61a4c44089db0faa1f5c23f821b12522e1c0f282630736023c0c345999a3e11be15b857c86d72e447138e2506d6241c237857d043e0adc5668d331a3e1b5c2cc436b9bf2381c70e822f138a1ecc7138e2504c634cc63d86ad16ae02c41be845900fe15a41b5832a88df1dec2be82b70732347a1d1c4570576200215acde5056a0ca65c783291c4d0ad60cd8de5016629544a5832904ee273c5c88b870746170c4838da30e760adc5668d1f034e11644fe837d1932061a13bcd33045f087c2be421b8c4e271a0cdcde5171638945c78a550afa0adc68f8881134902ce0598e25171e26240af85e91be237946338b84816708bc6d18737171a08bc6d1824d016a057c4bd80b3045e1bda059cde51be217a42f986370e760adc68f85f7172202d46f28df104c62e340cd8e071bf209dc05985991709066e05a8de51be218dc44082b71a3e18841318b8d1c3a1ecc4e2830f170a2e1c654804b04fa1f543eb89af04360bcc23782b503360d2239bcd33043e1cec12680b51be629542f986371bca1bde1948b848cff37e427185888b33220415b8d1f0c42098c65487d50fae26bc10d8215185502ce2e182b50166060c5c3421b856e347c131821b06fa115c03f867f0ad20dae15d83b8845f368c12680b502be2e344bd8e27171e29544a585e90e7637c410f8de51a66273c5c686f7056e347c39b8b870336060c10f8d3307462e341178435147e166416581d2845f188410f8d330096060c5c28223056e347c3c28a57121a243c5dd8b85056e347c117821f1a660e045c88655185e115c64c422f845e0daa52bc1870b320c645c84785834e074c3c289e90daa20123c2c2cb0f091bde10f8d3305e22e1c0d381868437086c51786f7138d29560af8df30bd127fe1bd8cb2939f389c5c780b1129609dc2ca497b85ee00345c28da3049a25ec05a815f05ee00342f48df1170e37940198c6692f72e3c7128033170d252e6fc815f0bda17a42718de51be1117e009845e927732640e94935956a13c2491c379096116064388580920b32fc1e64825827a052c24a8550885f0df4217473d8e7a20945fa45d197ea2e245a585d090b7173c425c4db123a2f3a3e5cb8b0ef61f2a40ccb4515c51fee5c5892309ad1fd624485c10f811f2e5c586a112690236061808c8f830df465c478b970a2aec14447619d962e3427385f88e8f241c55347379b4617de39d82b71a3a17dc5c88b8510ce1bc65c386d98f162e2a0cdc19b1b6a371431f45f7972209342fb8bfb14a917de39d82b71a3a1af436b821f1a6626e46e28dc7170e2e1443385f70f321e245c5808f01620e1c0cc818703362d5c5c6847505962a944888344803b0074378467f856e347422b807f043e34cc0588c51065517de4338ae50bb71cec15b8d1d043e34cc4338b8b01621d245c344f78c6e300a207c4a518160dd2008c011196d0eae1b284f703b100465c38011170907065a08df88023004448882f516c9004606b83c90bee03c43bd8b91049608fc12280110a3a124c24a806f115604ac23d8b83073215a41d5837d1325004606b83c901e22aec3bd84e70cce3edc48a8b631556183c4ec890d135e14a4455812b0232))) (q (q (ReplayFast.packedGroup 6 0x181c4d487e289f31f1430e861f056213e43f4c9fb0fa51f8e59e861b098313043e38c1682f723f40bd40e9828a055407447d39f6231c2260cfaf09811f1e7d78c708f673afc4b1461f9f6e187a3c2cc4f0bf917ee2fd85fc8bff17ec2ff47438f0a272214acbf51e1d099e14a82668e7b1a4c54243278e120c9a29cc53917150a962e182a48e332ba45c846e38b861b8a11dcb87159a08ec0c38077101509765c682f504fa210c188825c86a328fc2138bfd06a109465c3827d0716061c12881f912a11c4e5028ab70a6502361c6808c8ccb19945c142e585ca102c16f471192460eaa0b8cb85170621cc3b189210cba05c237ccd1d1a660b52377cb8510e61bba332c60d0cc91bbe3bf899e85c3102c170465f8cda197a362cf1908161c8a32fc65f0e0e1bba361c27f18fd19fe35c867e84e73c6420582728d6f176458f46978816309a345ca7f172d17266f28da31bf217245c2885b17d1198e5c586930a71171e5d98b8a8b3b2e2c4a887488b2f1c2447745618032006c163431184be0c4216acde51b46137c6f68b850b8e0b542b04565930e28d22b0cac70f6637944e58ac70e521cc22a0ca1d11fa15044ba8ab28a83287447e8ab312f21e3229cc8670ef61b121ecc8fd0bba30c445f869b12ea0aa21d8c37d07550dae5e883aa86bf203c5ca432781d21262188c2650f390a960658b4a84df1cf478642679d922e345c982a4814f029c5c842558c2202720fcc27d16ed029e0538b8482f705ec3bb8c30814f2554053815b8dee2e2c3a78b2515761d8c1bb88dd14f229ec15e865b145a1d7c63382a912b20ec4361866d04c607e40c488750b8209543a1815b055225544d78ad7155d056e3318b8d1386147417a868b187a2894133866d0e862df43828a1702b60d7c4034267892a13fa0fcc65b03972554617417b98621dfc57d4151943a290a074ca1d12c21672053c6f706fa03a40538b8b08fa2a642c382750aca21a45c6817b0b6e15040a886f7171605ec2e180e90a8216dc1be80a715322aec3a782750b0e21a45c68565186223f43b9839b156a1df41118ad5097e21444378855057a030433d8a4503f2055c64b81cb0d622ef41e689050e0a21fa0fcc6f7171609d423d859482a3115c006815117162a6423e8869171a00340c1893a82a305441a18c9082a32edc0ab815103a60dcc06087ad085d072e5c582750b2905ee1be86b7014f03a41be840b1e0a1bdc34b8e2717162eec0538ecb1f0611143a78abb03963ad427385d708ae02cc2fc8f4307c205ec2e085411f6e2e246da863f0faa19fc6018af9187217fc30381f908ae2aec3a787231e3219e45a2807f0ff22d9c15e88dd0fd21f8c3f588110f8e294463c41f99352186c30f82b109f21f4c7d78b3d1f2612446118b7e82f715a437b8b8b1776072c2eb8f4309ce3e0c05380e906fa1a5c0fc8493092a05ec25241f997123c1475a80b31d9617e41f0844506fa102c7138fb7157e3e4c6da863f0faa19fc6018af9187217fc30386190c3e099c64841cb8ad20df422b8c99177603a41be86f71716072c24a817b081d072e37b8b8b1776175c22b8ab511fa2aec3a78a2d06fa072c2db85ab18861df403f8b6704de07e41308c57079909be5b38801077a2a0418b8327068614e411041cb8dee2e2c5dd8db51f6e0df42eb8f431712139c55a8abb0e9e11147c180a71d9628b42528abf1f2605ec0c1895f111609f4699826f0d62072c78c840b1e0a1bdc34b8e270c7e1f541b5867f0bf2300c1f085fd0c0e186430f828109f21f4c7d78b3d13521c8c5ac88c717ca368c61d426f8dee1eaa133c4a505020f6438c41cb968e192c50e867907b21c0437c816d10a2076c15e87110e26072c561417b88ae11ec549859700ea0f5c1de40a78dee2e2c5dd80e906fa2b5c4838c8f0622228c13f827110d2124c24a847b04ae099c05386f71716241c18880e90926125456b8c8f1146222c3a7895506fa11ec54981e10b2e01d40bd826f1505029e549859700ea2a0c24f856111ba0af40534a839506103a5ddc0e90dee2e2c5c68ad7120e323c1888bbb092612545124bbb971a0dd655d874682f728843af817b03a90c462e0899881d303a42c38bf681d31bdc34b8e27171632345cf85c10b863edc7a18f83088a2aec3a38db5196e1bdc5c58c8d15762e7c2e087471b6a11147c185c31e863edc34b8e27195a2b3c37b8b8b15762e7c2e087470b86255447e8c31156a1dfc074874f093e09bc523875f1776075453d8a51149a2ef43398c3d101903a622b837d06ea01fc3fc866b06220c5c0744cb78ee632b627385691e0a3ad40598ecb0bf20f841be840b07da0dd45c48f930c7e1f5433f8c0315f230e42ff86070c32187c15884f90fa63ebc59e89a90e463c641ec8c9180fe19aa074c3cb07a22d6a053c79d08ae029c4b3832d190e088423280e9090d28b64448a231459323e0c48576991b1bdc5c58b8d173e170443445a98b521e322b2c5ab0aca1292643c22108a20efa642c0b1070d1c6678c871897130df422b879309b6134c5c4482392d2208a5bec66d16f931c67db87d298cf2554632c9af055203da37cc7570df1315e3588bbc8737287447e8c9507361e343bb86a70a0e30c43bf88b8988706240c58aa4987b21fc4448b9c93f73e0c39647c792f21f1a07bc75f01ed257e5c581831145) (ReplayFast.packedGroup 6 0x1ff44bd85ff1bf22f7c2e78bc3052a1a5c193c9a9063f0b9c3f1428f9a3a02345c28db508de1cdc6f2880f1c4e0ad431b8c031b46133416484db02ca17d407b82cd06b22e0c3e582a51e862e1c02584e706fa261c2bb83511f2621a47658c370ee60a3a164cb85120a0b2407b82cd08ea0c7c5c280f7059a2e1c025832686d71a545c143278ad20df41b5431f81ee2e0c5c287cb059a0a943d042c99a3a1cdc0468de5101e2e142378e27056a03dc5c187cb059a0a945c3804b09ce15a41be847506ca0b2418f8f931bf22414765876117a207645d083b101120fec1498d1d0e6e02346f2880f08de18dc7138c030dd62b1c61b8f4317060a3c47e88990b510a3e75a82498e6609220bbc4db063d05965aa879481ef2e445c2816501ee3e4c5c18b87051e1e844348b8d0a4215a41be8177139d0a3e5c187cb0dc505de45584aa82cb2e445c280f71f262e1c491852110d222ac19380f71f26248c5c38521170a160c434817717061a541be8abb1f262e0c14783c9136e05944b68745181631e2193c56907da0df425541778b060e44234828e81ef03dc5c8415188361faa07bcb8517060ccc5c285811a3a1cdc0468de5101e34cc5c182ad045e18dc222835f1c4e300c14880f71e861e8450e8f050df217d41ec88691d6a2e3476589290e66139c7c1861e81ef2e2c5c2858101ee15a430184470ad22e1c5d883ef07d621a460840f781ca03a65c1869513fa27440748b87143a2e2c2e181db064e0b740a88aef102e222c4dc816f165a09640bb818b09ee13e407b45819722347439b808d1bca203c6998b83055a08bc31b8b8506ea0ccc7138c030df20d7c14885f51b6a0df420584e71e3211144348ecb186e1e146d185fb1a3a1cdc0468de5101e34cc5c182ad045e18dc5c283750666389c60186f906be0a442fa840b1e32139c4348ecb186e1e146da8695088a27f44e8864b170a2e0c1ba8da31a3a1cdc0468de5101e34cc156822f0c6e0ccc7138c030df20d7c14885f508163c6427388691d9630dc3c287cb1b6a2e1c55d837d0ad211a42238bcd0b8606cc0bb8a35188614a42e388ab0d860d940ec831f00fa172458c8bdb05723e0c4bd89a10d8a0b5c3f188e9178a09cc043829503d223b42c0826503861ef2325cf430c9625ec36289a905ce130449f8f21052a194c5e18c95180a1dfc3bb82408bf73c145ac86c50bf63d0c4d482e7098224fc7908bd717b61ccc2e48be91d6a161c26d83a517b917ee1be8569088e1c441ac85fa8ca7368c1be85c917d2161c5d387308c971ccc0bd8eb48bf72e1c5c187cb06fa15a42238bcd0e2205dc2b2c0430ac916067658b83055a34cc0468de51a3a2f0c3be88ab063e2e84403454f97061a5451085970a9d0dd65c68b8506e9153e55d82f717061a5456b89fd0c6a274463a86410cb21e441bb44f98e8a1e2a1ffcf1908160ffc273878489833e0c26044d9935213620b8c8c7127d023637b8171171602345c88b8311c62e143778955135e22e427c8ad7171a0a945c18509943a22fa27ccb83011a238c5c286ef12b22aec63b44d985ce13e2124cf8308163c643c2824887ff3b245c685fb0f0a136439942498c0e25ec124408d9246139c5c18b8510e628b434a840b1e3205c47138b8b1a3a1cdc7c18b911576172c389837d054a2e1c2c08f051e8611bc3ea8b95120a3b2c36e8f930a9e347439b846f0faa2e1c025827d06fa11d45c18c030cfe2b942db85ab0126161c32a86ed108202342f88509052610240c383630cbe0ffa2a7c2910ec204b430387e313521b1461c8af91d6a280c44d86170c960f1c32987af0a9d0ffe2948cc6859b2e3443442498d8a23ba0b8cb850b962e0c0b888e312aa26bc50e8b910d2a072c2a4837d12ea235c41a8819057a10244df417197222e2c0b885c31e8616ac2db840b1e32347439b8d3317060ab411787d5172a28b42718e271f0611145c288690b962e347658b871e0a139c1248b8310e61c4c34a88fd11360ffc32942499d6a2e3c2fc812d0c0e196c6018af918721b144d487e309823e4c49f85830a423c845eb8733158e216c6fc8275059a2fdc316845300ee092425f81cc8cb71cdc11787d51b461d0a2e5cb8310e61c4c3a78abb145a1a544fe8b250cb619944e8869d0f4d05c649184e706fa102c78c8d1d0e6e34cc5c182ad045e1f545ca84e31c4e3e0c33f8c0305b2368c0b88f05170e36d43928f930b9628b45c28abb170621cc38985810d2a2b5c5108829168e2ea45cc887f183e1c1c36f86db0e0624dc53a45cb9d961d8409685690d7237e442d8ac716b21b1416b87e3135209cc7a18bd7088e06cc5d88bdb0372172a392c583105116063a78b8310e61a540a081450c261c241e3833b13ee11640408b67088329e453d83cd187a1c94220858089570eac25582ee92472e34482c8691709130630d8c150981188e3848623102d23be4d487e39f0611143f14549888e11642a448c7852a3c82267c4cf0ba121d62e18a2e834b2e0c34a81a486a3160c1698b870a4209f4025847506a119964aa8b8313fa306433289588fd73cbc49f461f92f62f5c3f586970c3d17fe20585fe8e272c84389486f97161dec573441b927e1adc79684131786106c4fc485b845e2dca403cdf904cd1fae2058c08866722041994171970a2aec5c186950cb62c943a781708c3f)) (q (ReplayFast.packedGroup 6 0x207c23d8c2b027e1a24304811f028609fc119869908a21e4c118455d81ae172c2fd855d172117ee2e58b8d0a9e2e1426984db17221eac03785d780fe0d940e6455d971a004405b80bb0a3a153c0c48dc71b8a06f40e186c308f2228c0d0833f05ea22741aa879d0302158c2ae45cb8a9e16042d4c41b172116065e0862b0f55153e2e08b908a7b005451240f581ae248c07a850998c22e1a27cc6b10d5a1eaa07acb8705ba15a44918189171a106c51085c1120e035c03f8263102a03d42e080bb073f0df44d540f58f56292c3f389970d5a0e0422b80f5094a1fe45a3839f09b1029e053891f103d13661de872f125e1eda255c0d70de1106e06b841b08bf175c5c6441b970e035c1eccb850db203c216ec0a701ad0a9e397894d03b109765c1825084ab2f6c2738bd6834b347c15340a7814e2e1a07acb910ad22afa074cf1908162f2a06bcb91011a2e0c06b80e58b82094206bc08d1706035c074856906fa2e1c5c280f501c905ee249849501e2167207acb8d15fa0bd423a851d05960b1445583b10bee20a45e2857f07a2073403b818d0f96254412e40e981ae02340728b8d05ea11d45c28b8715fa1474421806f05962e2c2ce81890d86125438e83110ac623a2072cca7170e035c0468b8b0e92031c0618479173d035e5c28b87170602343e5818901d22e3417a851d01ae2e1c5c18b850f9602340748b8d0a3a1b0c17a8189145a1a544fe806f13a203d42e3837d0fea255c249849509c203945708bc516a22c6c4c889a313d624b43ae8acf198e1dbc18881c70f39035e2b4837d12ae13844148bc501ae0f240bd8b8d0d8601dc0e683d107ae0d3c22f83110022069206bc37d178a20a40468569171a147417a818902f62e343618077039a0f2c1e883d7069e117c18880d7034905ee4d5804902f506960e385c70f3905ee2b488ab171a1b0c44e835506ae0d4c18883b1038e0952072c08d092a124c5c180f50b9603944fe8a2d15761f2c34a814515de069416e89b910e20e2404089a102f6285c1e6837704861d140f48c65093e2eb20bdcb8313fa03940a281a515761a5431189eb0482262c4c78c6a81d302345c187cb031228b434a8a21120e2b5c1be87f50f7e1b94249849509d214f43458ba9093221fc57188171342253c1b884230db60e52046cb911706094404683d9054a2e14074891102f60f9e5c1850f0efe1ddc45c850887b32e14074831f922226645c6417b970605ec128c7cb170905ee5c28b87011a069c074891115762d8c0bd82cd05e2061c025837308ea09f4128837d0ad228d42948169141e0d8c60782c5012a0eac0df81bb009e0c7c2d5834317ee1c640c0844f0f790c7e5c28b87011a069c0748911059a0bc40c3827d146a0dcc5078095173d09460468b8501d208ee4888869171a0bcc5c18899146a17bc0b488af104502360748905171a0bcc0468177943a2e0c48888bf12f225d40b8c5ef1709023678c840b1a3a2e0c1568d33045e1cdc0468de5101e03a44888b8515762d8c71382b51b460b5431b8c030bea08ec782812d02e236d42228747171a3b2c27382f316b23d0c36289a905ce130449f8f2117ae1ccc5ed8eb50b922fa41d2817684772e0c0748911170a153c5c682f313fa22642c289690bdd03a65c880e901ef2e0c1998b8481d303dc0748b8702f6389c68e8737011a37944078b8b170a36d4237863718060ad455d827d0ad227142698869171a3b2c3b084e700960a940a88f431d6a2be40e0829503d601dc6d1831f171615a41c5823b04a10c7e2668f9302ca1ccc4bd85ff063e2e144348b8d054a0c8e3d08b82863f3c145eb869709b21adc5e185cf17be0a3c6fc4295866e028404d818b18c606a20e0c0a5013e06a45db818b18c505ee0468b8b170a27147138de51a3a36d4237828f1bf21bac56382cd09ce1cdc40782b50c6e300c2fa8abb09a621a476586dd186e3e4c1ff81511d6a1ccc4bd8da30d8a133418f8bdf18e60a520a8c8fd0efa310c51f40e981ee03a40b88f051c4e347439b808d1bca203c6998b83055a08bc31b8c03170a1be46da82c90f660ad42fa844510d215045c68ecb1d6a2f0c2738b4117b6133c2ec85ff0d2e0b841738da31d6a3b2c7138b8b138a134c6f284c102a20b940e08f4282e3389c0468d3317060ab437c8db50592102c7138d1d0e6e02346f2880f045e18dc60187b3056a17d41ff8f191e0a2e2c5c2844510d22e3476584e716822f6c3628bd704e63c84173831f09823e4c49f86e31e8503a607b8b8503ea2e0c6d180e90646139c7138d1d0e6e02346f2880f1a662e0c156822f0c6e300c37c8db505921ecc15a85f507fe153c7658bdb12f61b147658f1909ce02346da8b830d2a0ab45c58e270ad2271426984451bca34741ec840b0dc63e0c7a1817b05ae26a45e1817109810f667c9831f052a2f0c13388fd192a37e43bf877710ea0f9a18fc273063d03a607487a086472e342a78b84851f008c00d828e85932e0c1568d3309a634746d18be8851f0a0c2c38093064503de5c88b8517060ccc5c280f7059a11d468e8737011a37944078b851b6a11bc31b8e271806368c26682c909b6059407b82cd051e21a47658c37168a0ad42fa835903ce2e0c3e582a51e862e1c02584e7157615841a6834906d63e4c14985290efa331c5368c791d6a1ca44bc82db0e66) (ReplayFast.packedGroup 6 0x2204cc29d001100160be8004812f05cc002408d82620002039c12f000101be04c800480b3025c002405580b20012028c05500090076028800480232e4406b8457170a007405c86ad0022023406b8c5f0ef612dc0394011970a1f2c03780d700fe15a41be83bd0ffe264c00e8297170e170435c882907a6004419c83d70a99023600e8ca700de0b7406b807f0ad20df41de8401080a007414b8b87002e0cfc39f840f18a215fc1e583d104d2142a039c06f05ba035c03f856906fa0ef4039801d052e2e1c20785fb07960f44447407380de035c03f856906fa115c24f406f803a2e1c14b81cf01722e3463d801d81ae02f400e8b87171606242e08569001a14f41cf401d817a15a45c58b87011a01fc33286b908ae01bc04380a7122223f408f801d00de2e2c0468263170e02f40d2807304ae029c48880f50ad201fc33f85ab0b6e1d340068665010e0c5435c8857018a074c0f086df00c22984137852918f22e1200ec06f171602341318b87017a06940398257014e15a403f867f0b5616dc3a68665010e15a403f867f170e003418a86df00c223f44888457003a199412184570d72098c05c807f0ad21a740ec89b1006a264432f411f95260304059c7ad163101ce5c3800d0cca021c18a824308ae1ae413180b905ba15a435880b7191211ec06080c507862984187892100e626344c88a4080e72eac42b89ea80df15a44748a61014e23f448880f5171602f45c3808d001a0b742b4807f0cfe115c35c826300de062c0c18c63062a01cc22b807f0ad22e1c030801d11560762039c6df030e0ae448c83c317cd01be16e8569011a01fc5c5867f017a2e1c00680a70b5616dc3a680f5034a199412189210d3234cc7138de50ca608bc31b8c0300de26bc0f18c01023e243448886b9170a04fc154814318c608cc0198b8b017a2e1c00683150ad201fc33f84570d72074c23d86df152a09840308231003a22ac115406f811a02e447e8eb50166243448789111d962e1c22b86b900fe069427385691e8604dc353896d182627ac42b8bf7003a01cc393806f049102f65c680f5017a035a07ac907014f29845c5808d0cca090c0d280b91242029c2c240bd970e2e2c2e080f50f5502e620d8b8b052e2e1c05c841b171614bc2b387a3170902e616e841b171614bc22483850ad201fc05c80bd170a15743bd87cb05ed02e620d8b8b110214bc16e807f0ad20e1422485bf1356157405c8b8510de1dec17bc4850b510a5e5c88b850ef6023464186b3096e269c56a87d7034a25b449a8abb1102116c45b88590836172c53d8b2f163602041bb8a490f522654417426f87920a5c52b4011802203d20d2c26f172101be6da8da31876188416e8de5170a0bdc16e8de51b6a389c712873d00de069217bc16505aa01bc3318d1e852f2e341ac899c84df09bc5c38b850ef60bda137cda3049a12ac16e8de5101e15a4046807f1716098c6158f430d7201bc7138b8515763c142228747170e36d45c68ecb0c7e18dc32a8c0304de0a5c1cd8eb508ae139c0068af91f06187c3998165187634cc05886990dc60cac0c18315093d0a5e1378e271b46093425582dd1bca203c5c5806f170a36d431f863718062aec3a386551d962e1c0468f431e0a3c6420582f7025a11446998c3b02ca2d64362832684df389c6d1824d09560b746f2880f171601bc5c28db50c7e18dc6018abb0e8e19547658b8d170e11142b4808d00fe1994121826318563d0c35c8f051f260df4137837d170a2aec2b4808d00fe2e2c332824308ae19ac3fc82bd143a3e4c5228409187e296c40c897918f109be78c840b07da0bdc2c1812d091e12442288bef1f06181c23d8d3306da2c0c61d8df902ca2f7c5ac86c5135213040748bd704de1ccc2e78eb5052e0e8c16742f7811a01fc0e68abb155614a417b8aa50c1e244445583650d7224343fd424995f217d412446e38ad20df403345a98b520ee200ec02300391b7e05b859a8a7b004c29e46b984c60b74628469d85ba0a9a34cc35d171519fe16e895c8ccb0b7440f465f8c060cd232ac2b50ec1194e16e864b9bca20922e5c6ad150e21742e54603857a31322fdc80b18a5172e0e88c68893f127c1de45a9901613622b3cb9107b115763568b8b0b5114be20d825c896f098c2424339831201fc19c8bcf057211ec5454017971a147400b406f80de2e1a24fc0ff0ff101be5c284b7050e29f40dc806f15760b740468263093e136c269836500de023425b81b900f214ba24fc29b06ee127c2a7c24311a112de0378b85096e0bbe43482ef171912de0858b85150201bc55d808d1b8e12dc3c38377148e127c03f8457100112de08d8117170a2a04010873100de21a45c682c5157616a40468dc51b8e1eec0de81c30f36134c552860f18c62aac488816915aa2a3c44e847715be06640d084b700fe14be0e68b90896f24344888abb06ee1d144d7875f0482167c15789bd04122e44252c845173616ac45144518ef6088c1ae43d3972217042b4849506fa14ba07ac0b701e90d761318c8480df06245c28dc71b8a06f40e1854f0aba16a41c083d318aa2e4406b84f916ae2e3403788a30f56068405d80b713561c8424f856705360604143846506ba12da1e9c55d0702153c0c48b9107a615a42498495094a035c16e8569170a24746e38dc5037a070c26984db04c6))))) (q (q (q (ReplayFast.packedGroup 6 0x25ac46f48e79716032c3a448e392ee28744f245ad879228741b285ac91c3243448784aa91bf2c4c46548d1962a2902465cb0118822c223b4cb8b03121da239cc5870e711e9e58987a6918f04e423f82bd0af523163e7877b10c20ce22aec8d30aba30cc53a4451819e02ec228484f962e324235acb17109d06c613e86b4830b06140d848a18d2621f438586fe860f0c1c45048b985f6122c16841a983522e1a45bc88b11020e0a45ac659116319dc24248af966e2c22454c04906890ace23c82b29143122c042425f84ca097c5cd489f93fa27aa030c05900c207b244dcdc50c72371a334c88110b10f7e33483de9133243413c460591fe181244ac04b170d214e5c3818910a5224e51086fa90671e04551445190662e0a1c9c39318521142447c90d0af521e61c288ba90eb2e2c437c0bf0f5521ae58a87ea853b2cdc14e485d8c1a091a42dc96b1125214e28e828c909f2c4c648484d96762c2a420c881101910e65c38439107120be589883690531f643db4825962a2c2a21cc04b0871208e15e88af0771207647c872690232794376890d0a15201e5608aae84db09b40f4476b90d6219c076803517051ad65c5888b0fb21ad2392cb371615052e09e814b0aa10f061de83c100ee0ae40e944a7894e18ce03e83bc83af0de405f81d68bc70dec15c87250ca906de5c3836502a606bc0da81b70441178659c8652829f04f40a7855085a30dec168863289db2ce457f44c389da178220bc4ed0bc50f7e7bc876b07bd0bb62768416847b13b426141ab83560bb411e46c789da1b1a175c4ed05d51ae627686b88ffb1a9c4c189e48ff72e0c226872e88232e2c12c8bd3070510364b8897303a906c628b8159051906a60d48be103610bfe206841117350be617c82ff03a51fc63ec87ef96762bfa39ec73d0fb1108e32084228b972e2c3ec8b8b0b96220461a884c8fd7190452347a783aa1e9a3f3c8b503b51f8e0ae81ae8ed309d41c143a7874e13143b44763903a19b4408403d96261d8a018c51509fd00be01e8031005d0e3e336838f101a189c1f647bf88b211242c247bd8cf619e41fb47b796722c2a3dac3c9143a0ff23d7cb3b160915ae60d856a8f47145c27f479f8cf212da1b0c36103b11e5646781da8e57380c3954231902608c4406479195b614c2292cac115490c2e2928b86860b0c2c18281d28f17076c19e88cb13591c8e78887228deb0aa429a45e18d8e17841d384c50de9132e26581d88eeb20740ed47398e720fca3b6c8610d0621623b3cad115622ab23b2c8b10b411cf62c1859315fd01b60c8819300d91ce633d80930df51ca645488c50af51c9e456857a8b6f06245c282230b6d1c662a287188e4b2efc1df47218ad21c6658b8b008e2715a403b83b88dfb055c2a8446d819611b421f46ef96262c02376c90f13c9105e7d484168dcb3e147cd46e39f0a3e5a1efcf7b1eb20f7a334cf331e89198e7848f1c847b08f46dc45a383c219a42d1441f83c61f7c20f452b96ba23820a3c52b028d0bae17586628bc7178c33146b985d61ae2363c5e30d711aee7948f408cc73fb433146b99fd6198a343cfe90d0d13167f38686882f3eec20b44c39f72105e20b8fd309863f2220bc4171fb90f7e1ef84c51ec90f7e1ef8f708bab1fc43f78a6c8a4712e45558523171904ee0f1818302b204ea242c1e109090c0e17e82f506060e4c5c645ad87f22fc41fd444b8896082c28185ad0ba9081e1038aea8d3b24f45c643d7943e0f5a1e9c3d317191a6e4a38b8c89a31e7c5c244cb899613445cd469195962c5c520468f970e06140ab828c8cc7198c7fa46878cc63fca048c67b01222032340c08d00e60a3233fc379088e0f02332c6790df50d9e76f83671dc1198e7f88b171fdd197e255841b15fd19561bd82b90781194e5838b09130212aa328cb150f922c1a327c96b05391936347869103a90e3e33686fd02fe204a036c38f00d90b7659b8afe853b2c4c58442178ada085c0f64249853a092416e8b9c8c93285450f8b9c8c87161c2af463b93061acc4f246398f6a1eec5ce441b9306106a30fcb8b0eea1f7c427460591f20752300c98111f2279a2f5c69513e1174e34d898313cd172e5c588810fb2214a2dbc867109d16964e089bb03b5159e3ac8566832b050c0ca81d48b47194424245679672108a20fc775083d1536501854c84b7219c5c5827504b515764698a708a9b23cc1ca453d96622c9c5ce434b971a14741a5452f8d4227aa285c7e10fbe0752247c97f091d130635d86c70e0112de37d8c250df912ae3ee87db03a9123e4be81d484b72e2c43c825a890b260c3ee869b0c9d11464bb8a1913dd106e4c081d4881f08242d243ed8eb207521ebc20d15ba2cc45b643d39282311c4a2439f9426286c5ce439b9702237a150cb3705410e4e4bb8a1913c90ce6356885880db0e4c0e9400b83c22614036400980162de4004432780162dd400442f780162dc400442dd96c2002a14fcb5f00150a76519800a852f28c4005400791d6001a134c8e7000d000e450800284c3227c0014249912a002a119c76d000d08c63b3800684571d9400341cf8e72000a0d2c687000d05f6340800682e7193400141438c92000a098c643000d04be31d8006823f18e400340f58c0a000a06bc6010005000600185eb000102f62e980088173168c00440a7853e) (q (ReplayFast.packedGroup 6 0x1d6453948418fb220c659c8b06903b218c5b5481b94521a1a2feceed0bf906ae23c81aa900f20740ea47bd962620a2321c56906fa190a3a0c7410a75036659b80d88eeb263c449473d86fa08841fc473591c2213203dc07b17050ece00081250765103609a813908190e9e43383a68e4725dc4a0447f8b8611fa228c1df083611421cdc001118d05ce149839a81eb03d40b947178eb21bbe33c88408d731f844d745cd9c321732359c24303d11a9650e89ea81b72e3446c80da8d0f19e45a287510e0205b43208ad314ea1d5c467849882e33e4c7c1844502e117ae47e8a1d0bd50b464fe869505a1191648684f68bfb2dec39189a88b1b1acc4d744b78e6a2f521b3c58d07fa1ef41e484b6843b3b7c7708367043916b61a988088b27158c2af45718116083a053c0a7173508f611e83d58d0e0f52291cb13161505c630c88870e2e05c228ac6a503aa13763138246835706ac0e944c59432241c4f7447f8722113423640db88fe036a1d9c4ab0765130e5938b08897b26bc42d442791ea201a1d3c7d90c890c961f0832484572e1453f874b15a608ac144432f97161dec2ab43258bfa181a038c2e900e10c765158530863319244f8430b90ce2e12168c9af143a27c213dcb4511c908764a981da836f258450c89ec83570c6425e4185898a0f520b8cb430985056610e81aa81bf09e455740db971a28a4313869c81b3236453a40bd90361dd2038cb430d720e9a037cb1701b100c611f824f017a00c4488890f121a142c038824b017a01bc06d8b690aa1036e05e8031122209ea038c2d108ae11ec0f1841b0e7a036c121807116022bfc58b807f10022e1415e8abb148a296206dc1e302b201c61be88ba80df00c44b5890d121e142c5898b0b048629641bb8a60806301fc22b87d902ea092c12780bd00e20bd40188b850a2a0b4c03780bf047e1abc45c847b01b600d4192831d029e0d9419a891b08ee279206dc0ed10ce191205ec0bb016e08fc3168b4d030a02ec05b862d01a2030405e89830fc22c043778b1700fe20c205ec0c101a2079405d80b70c5a2d340388245049e092c13c8171121e26bc28580dd08ae02f406f83b9170a2c5c20f897a817b23f406480c103ca243c28580dd08ae1eb41978a6109ba079428580c101a2036c239807f077202f438c81b70669061623d81e3010e056403f857114c223145524159921e243420d850b1602048e03f857081bb25ac37740db8b261aa406cc07f100101c653086af017e09145c6862b130626045c382791442241c4f4806f047e2a94038847b171a02fc3158981130609e448388b9154901c622e81e3030a07544a78247006e1b5403f80ec80df02fc2918b8700e2037406c823f0d5e01bc1c0891b171a0b4c290812306f611ec0f1873d01b62d340438571160221243f0813b935e2d4a06dc159027613241218a81170a2aec06d41238a4623a2037c0bf0a4601c4357806f16262352037c24b048a2e1c03880dd01b202c411f86af077e0ef415e8b17057211ec0f1815900de0c2c28b8521171a2884483895b0f062a8a037c427051a06bc4a7806f014a02845c288dd03e101be55e806f024616b440b48d592d6246c5c682d30dde23543da881091ab1f644a248c590921e0c20d8b008a4702ec05b824f0c5a1f021fac3c9143a0fd219ac38112d60efa06dca45148e0af458b83b680e3036c5c2824504961dec0388b4d1576148c19a4071970a1abc5a7824b00e2264406d8245066b109c1b280a5013e06ba038cb850ef62aec552890d1222183c291834101b208fc28580710836078c13dc2d108f501c65c682d30e42202c0388365003a09ea038c07100a6235206dc98b170a037406c8245049e092c06d8abb0ef6220425c8523154a2e3448888fd118a25742b783ad0f5a06dc23940db970a2aec3bd86af047e03644c587a900e2037406d8b4d13222654488890711fa2e34169833510c21f0e3e18668932b2e1411f80d90f5218f44408abb118a257458b8a4714a50cd60f8895d162e290452382bd066a0c3c540809b0991264628b8b86931f19cc4ba498b849608fc12285930b061f64201807101b2194421381d90d52202a213c01d009e109a4c2c0a503e125ee5358b0692eb240c48481d492e31e741a743df8cc60f7a1fdc3fb178e0ff2480cb8d0a3a0c241a248fb91f624040ea468995722922253c1890d110dbe1be856900fa129c2038beb0775047608e836f090d25b633d848492d30dec0e9496387e62ffc1fa495b817e23ca4accb0d0eb9255e58b8b0887ef022c1fb484d92ee21324a6c15d0991251e4a7828c928b160c2c98b068ae32c5c58a81e886cf3b7c4ad8ee086c33b7c770836706c107be0f781eb137202042b849418a161c921a5cb8d061e0d2a49bc90f126d23065c6834f176a09ea295c52b118124f60588b8292770aa45c249378d56238a49ac38115fd073e58b8b13077905ce0b981cf03a91aa658b853f160d046e08d810b077d01ee03d80ed00e20efa352c6a50d520752494c1d908e201f448fc065125e0184055491996721f2441248f38d62106c4f2469391021a4c380464591021a4c32248ef84f22204513482f8e9614da3f3cb8b04c602fc129404d970e013404e440d881a23c2246cb130c821fac417874b0fcd122e245848d134123b6514879e91d707bc5df81f091d3) (ReplayFast.packedGroup 6 0x67a061c0cd019e18b459b8479170e092c12281d903ce32944d08c89018a2b643ad88e5171a010c6558ca314e6017e06580e11941009604380e1170e191c12582450d5e08fc50e805f004a032c06380c3020203ec08489511912079406880c5114e25dc408895a804b00943f8405f81c217aa012c08701c22e1c323824b048a08fc2b48025019e03342128437085a26843168479018203141e18b370339009601280e108b2025a012c6470ad2090c07086af047e00940f0805f00b61c4c40a81ed057a0aec03381d903ce298452280d30f02038404b80e1143a1abc4408679098219a2069ca1d135e038c3e640258c8e021c0708b8704960914357823f19120094043856901ba092c122831501a6074c23c80d503ca27cc0a3808101ce20843f040e784f216d45c68337027d038e18e86db0c8221f437340dd81c2191c357823f017602fc05b80e701c6037464e40e18c8e1abc11f8b83017602fc05b80dd19362e0c05d80b7047e1abc05f80dd03a603440608c81170602ec05b81d30182034464480bf047e1abc06e864701c1037650e897715da204422c80dd09da2c5c03f8123010e074c06889f28a672adc4368a05162214ca1b0cb8d1d960d842fc4579961a15e2302ca030c09191e3e78646863b2cfc4428ad5063927064a78c4a93670d4c1ac892893572d1c35441a986ca19aa01fcb8706ca00ac01f851b068606a2041c083076d1b864bf86e0812f25dc3524005800a025c5db499d93d227ac4c189ae8a6b185c29a4995857a29224acc90f048d16de0c485b7171524ee4c089831275181630289e8929b0a242af49498d5a28840bc443988722e32338c671136626b2334c7d90cd1245e4c0898308360aa430748f5848629120b8c2ab02e123be286851b17351cbe39783bc918f2e3423a82d314d1035e4bb8a1912121aac06b89f0911f301c443cb15132921be12181228ccb222c33240d78d56035c4848887111e0c0c22c88d914322b5c55785050c4e21ba447cad71545221e3bf8b8490df1a744a4824706b6267206fc75b10a5035e49b89771432035c484813502661d7c4f840d79212236450c80d7170e037c5c585c514062e0c43740d7954e2b5c48b8aa301ae252206fc135024a037a43bc07f03d2048c2b48b0890e32cec4b285228fc708fc0f645b9962e2c2a235c5b908d5145e5c385170fc511ae23582c28953161c25446b3803e00641c0836510a90ebe1d786b2808301045c6475d8c0a1d72168c96105a121863ec88ee8e1725ac4a6466190ce26aa06dc12501b50afe43082be8cb31484463452791ea2e1a276cb0718b62c0222dc98308b5118e4c0888e81bf2b5c06f4051869e01441a2444b810a2e1221ecb390cbd0816132844a832b12ac276414395922c444e040858d62243c4868205017e2e0c4ef89d702861ac449687090e0e10f42318143032a241c5c6843713be2444042845b1385118e320845b1672221c4d7443d9536050c4ef845b11c226bc2318758832b243448786b1040a06540a180cd019e277c59c843d08f22bfc470443d921a2aec55582a908b508165c58c44832b2a5c05f8b8313ae050c358892d0e161c344ef8ad5159e05b44e0853d161623820b6cb1112b1050e0a18c48829705b40ed4143977206544d0814b03c603345c38187017e2e0c6068bf9012a021c0f18b87010210dc4ef8425135e050c3908526829706544d081e3019a2e1c0c380bf1706020421b89df087a10b42128911120e26bc5c681430cb21c841de820516b60d640a58364840b0f442af84ec832b10dc21281951772241c05f8437139610b406780cd017e2e0c32c80c503ca27744eb89110d620aa44d7874515762e0c330837715121904577887710e223a410249cb9706196455d8b1317b106565e481e50102277c06083b9162e065424988ca832b243c55d808113aa2c245808143032a0aa45238a4d1555270e4d081e3135d021615c8084938321dc29946b3857a0eb43598a4080e33eac7f18070937701fc14483b8935726e43d249a38f72128a4cfc7cf162a2c1a4cecb2b06610cae497832a8f4706242e2848b0f451c5602183628c67253c1b843078ada1074319410785720c1a06dcb8d15ae036a082c6ef020a041c38a41c58e9e2c540e247f192ee1fc24ccc38112d626fa159c2b303a5265e22b80351579208e3a78b15148d14963bd8524877f0dec15c83be85132c5c2b48b068467115c41141a3834608cc144445b8fba116a4cac7c910610bb637182ec93231704460cb8b170a209635685ca857f26e43b881e8808f1f3c412404191820d24020804703b20afc0e9472f8e5e0d924c7c403058a1ed2392c1d5083616821fcc41b12310f5e58a89770e4901a644183d680b301a402c83f88d0b074c1b986848d4b1a54352475d83aa1d7c33e46938eba1a4a4c5c7d909d925ee1c083790b09256e4bb82dc8bd7280c4bb85ea92a721f45ce494d8702100c428494585522aba075c34901d60d122dbc6a10b6d112e2b7844a928322043ec89da923f142c58048f585061a3a46ac58f08e51f4623887d103b1231e2c882d31299049e0c485c509fd0486090812703b10a764b2829c841f11c410747d180f2247a2fec94f0cf905c60b887d10bf923164408664917725ac3de40df91ea2ae406f48939c320aaa38bcb450e2d17f676b85fc910f))) (q (q (ReplayFast.packedGroup 6 0x91453680af093232ec06a8a0a815f2e0c05d80b7170a269c23c87590cbd015e24c8b82808329fc53e852915ae04fc04a80410a9602bc3578101049609145c380c106c602745c6820b0c9e0c3c03e805706ca0e043358b171081082e44e82dc8203204457f40c195ae2e344a78043009608c2057c0bf17061264182404195ae14a4171823f0d5e00940608b83041626044c18279070222ec56a853308c204fc04a8ad70a5229ec53c87d9060a0104057881d135e0402020c6af0fb22e34144817106ca1cfc42a89e90cf601740308693061e11d4488804080b30d940ec80590cd50c165c6824b048a1abc06680cb08d20c144e08816841722ec02387d913161c642a9888d0962264c0ec817182e22e12060c6af017e06bc09f809508f60304068824504962b5c5c68ad50a52082c4a7809d06ca214414ccb170a8a2102105c09508f6034444086af017e02c41b38025047e1bec0bc86ff0cf60a6442a8b1106ca2c1c628820b0f021e0c1fc420b90ca1f0a0d7cb1312d60c5209fcad7171a2b542948b87004a093c12582450d5e325c15181af051a283c09f823108e632ec4408c7d02f219ec14c820b162220a41c0834310a908c635783670a96193c1cc8a5115aa29f453c8a7f093622841188847108a1b6c4c18b0713d228ec29d89ae87330c745c14367908a212440887df02f21bfc20d8641025e256218ec54b133e01fc11f86a9126a2cd40f480c1010e11ea124c13f04920c74122824b0296047c2948ad705c62b5456782490d5e2ce45378031096a2e0c64b8a0f197605b418a83811306260413c87d9048a092c25a80e7004e00940188b83096612bc11f8b070c5a0e6402d888106ce28441b2431d94ee2ce218ac81116150b8e5c388ab05bb2e1448884f516c9092607182dd04922e0c0188c5c84931d6c012824b048a1abc5678ad515ae283c52f8c97171a32ec09f88810df619ec3ac86730fe626bc4f289e911e60e043c188550cd210242bc824885bb1d6c0a5824b048a1abc5a3854b095e29d45678ad5141e325c17180bf17060b72171c24504961d6c5078c9715aa2b3c3ac854b0d5e21044c58817161a260c4c089af04f227a4124866885bb2d1c3ec8b07058305b440b423196122bfc0b688450dfd068e4fb89ea82972e1c08f813f0d5e068c08f813f11760094357823f170a052c4f28911157603c44088829162a06744558148834727ac4f48381130624444d7819f9966078c23d80dc833b14a428e839c82931c843578171029205fe1be898a82e31dec40587710cd1052e45d802504960914357823f0702274c4c1898116ca1a0c28e82f50fb203c44558149066e2ce414482bf0cd1052622c84b10e7e0d940ec8b17177e0a244df8b47057a2fbc3d488da828f19040ed88b30d1104fe5c280bf17060e9a08fcb8d194d04567f1888f02e104264408774820b29f453f8752820321ec36d89e881f720dc5c240e793362e1a012c02501c300c406ecb8301c5034e29a8b8480bf225406f402581ba009459d87d900be092c12286af110219e450e881301c229d446780d301c71f644408c8b1709034e49e80d281c31bbc3ad86af0a52325c08288c481bb009459d87d900be1abc53e80dd019602c45c18b3b0fb21abc4bb85330b7228744f589f701c221ec44183cc81c3032c357897713d627943ec83d71676038456a853081c302c45c189f7004a2cec3ec86af0db6308442c88990cee22944098081104e1f8a06ec8810cf2204c069c6791102034a06cc11f0d35009612780250c861fc2069cc6d143a05fc0a5405f80be19e44408b3b04621f6202fc025049e1abc02f8b83017e28744bb88110c860b7202fc05f01b2017c125824501a62e1206cca7f15ae0362069c3410a2e03745c28abb0ef6219c417405f8392017c0698a6108962a9202fc0d30d5e25dc02f8b8d01a62e1c125824500962e1455d877b073a219c3a585370a521ec41b1405f81c6287418e8937012e238c408890d01c226bc37086cf00be2ac427840e38f0619d2069cb8d004a093c12582450d5e08fc0718a3d05ea072427f8505170a068c433874b170e14dc3d8851706c6010c1158a47153a2c5c0fa8149028221ac47180d31251038e28e8b8681c31d543a040dd8f622e1206ac94f01bd030e455873e804b00943f840ad9a662eba012cb85004a038459940a9812a0a3202fc0970e4614cc28589f7161a254c5b540258ef62aec05480e100be135432386af047e1f34552845913fa13d42708493092a15a40788b8d06fa009408a40a98c8e092c122823f14c22e143bd8aa901c22d2202fcb85019a033c3238b370ad208fc12580a914c2008c00d8479048a1dec06180e110ce08fc12586470152298406680cf0c5a032c23c80dd048a1abc21580ad00be1f92061c025140d02b63bd8a610046006c0fa837704861d1417183770e8a07d458b862e8153191c11f8569070a2bcc06680cf0c5a2cdc125824512de10ec06680cf01aa2b5c5c680c3070a15a423c80cb01ba038435782c101aa2b5c29480c3070a191c2b480dd01c202a451e80e0815312640548c6f01c2126406e86470d5e08fc056882b01021b2c30a81e903b6197401240d581860334067862d070a15a423c8cb50196037407086af093232bc06e86470d5e08fc27e80ad010207a412180251961034e22382bb1366) (ReplayFast.packedGroup 6 0x2fec6e387990f1202240dc80ad0e76087c6998b87056e34744338b8b016226e42ed8be3070d02b6552891117a1022615b8d1d043e022469940518e760adc68e86d7120e0e52023c135024a18c2014ca030ba5003e3ec80ad001e2e1c28e82f503921abc001823f004a011c45d8b8501e222ac1e4812b00522764486890f0a160142014c02910ce32a40578381033e106c30686f312b102be07888ab0d5e052439089e702e20de41d540ad9176011c5c38003079208fc3578b8501e22d9455d891113b22434487819d0a1622ac09580518e4205c41d5817e808f2c74014886307f2049409a886080532e143bd86af0006285c5118047170a2aec5c18b0d14f6208c52382430051011e0238a79150e19a2023cb83170a2aec11f8823008e0af402882430117034c5234051824600a640f8840801f003c2948b8509d2269a007c00f016e0372007c0e100060f24012824b047e09141278029018a003c75a84e700a226844a881d3191211ec7a18027023228842f28ecb069202d41ac857d02be37cc2f4808b00a2000c01480c503a6009c5118a1708f62e0c14980e1048a1abc59c80df14da29bc6108a9f0cd1022e7db8497093a059c78c80e3167222ec0568f05051a0274205810902020d94254816280a3092c11f8245049e0144045849501c620c2045c051000620a44ec817480a3021c04a8029058a092c11f8245162e2c54401400f805203140608029058a1f64125823f048a078c00780af00a1003e0f1800f00a22c5404540c1849609140e9802711fa0a34228875b083e2e12057c12507f1022e59c86510f6e11e44c080c080a3021c04a8803053100a611f824b049e091407180290a962d1c3278b070152029c5a380030792022c18e80c900a102a6510800280530384012824b000609140148b39015e0a34054875b126224e4536402980521abc33481c88053034411f8003004a04fc1e483fd144200a4357854508f205d451083c912222764028891906ca05c209fc02500060f2406883fd1442262c09f800313b200941e480d107e619ec41e883b107e092c12286af191203240f180950836251c38282470d822e0c0458830827f01441b2883d047e2ce43288b07162e202c0b540d1907a000c1c080d10aa612845808087162e0afc5c2413b871a1c4a088c04b0a3a0d12087c15d01cd02260888089021d04be110885080b30df402c411f921e271a08ac07f03da30ac4ab40fb9736103c54040e38fb20962069c45700a901be4fe81b680ab2c4c0374047948a21bc52440038006047a020c6671709000e0018041124e250c5c240038fb22ce408480551672038c5c180bf016e02ec001804101f60eb40238a63149e08e435782bd0572074c0f189af11e61e0c3348b85157623d415f40478d5e015459c80e3170602fc0d7823f049e010400180bb016e03ec1d687d90496091415c81d303c6034c4f289eb16162bfc0238911011631445c2855f0e7e07dc1e5883882130df449a40fb96720af43ec8109149e1ad407d410985721ad40e98b0b03c6034e4c18b6f1709000e00180dc818309e447d8c9280631a0c4a040038fb22ce4020824f04960914357823f017602dc45d80c10006030402a80b1110202fc01887d91672010435788cd188e234c5d281090c762794479838f0c4e076c40b812f12761452001cb8d08ae01bc58583810fb22ce458580031306034c59c87d91616260c58388bb11022e1c28e847903562e144a6876d0a7e207c615870b00e6169c56240d384f204ea060c1e308f60dec45d87d91672115c4dd405580aa329a045c23f08f6021c091407b88f2190a02acb85170e010414980250d5e2e3402a80bf08d22e0c21b808516ca24044a788810e72030202ac04100aa04e40a540558d5e01045c38b85171a22ec11f82450496009403d817301161abc1278041170e2e145c688bb047e0914125802500f6115c02a807f170e2e340218293004a092c122823f1576034c5088115070205fa08ac025157a04543c989ab0fb1015603f813f0a3a0bd41d4885311aa02743478055077e11ea045c6af049e01045c38b85171a22ec11f82450496009403d82930a3a0bd455d88d51156034c0458027014e0df4321856908f2016c40a81a8814f2e145c180c081172e3417a8b870a3a0ea442988c3013a227402a846506960d5c4d9808b00fa08542b6856f014e02aa0b9cb65027e269c55d890f0086298c069850b083e245c0a489ea829704d413088f2827f2e345b289a71576243c488852914ba034c285889d013a0a244d940d38e9e23440e288bd0a5605ca03dcb8d170e0a4c48a85070efa22ec00183811306034c3418b8308ae01ec4a7875d0ccd01ee5c682f5170e027444e834b06420c5c03d40d38a0e260c3418acb10ce18143a280d2822b0d941fb8abc8213249408441038cae116a080cf831bde27242f981150bf20c9207ecb1700fe0ee206ac53d173a2c3458540c19316199c4a08779083502a65c38b8d08ea012c1a280a91911015620284030802101c0da834308660d94241845500aa0cc2057c0fd0206258a02bc96b113d010659c814b0492010402b863d1709015e0a5824900822e1c1228911023e241c02b88c714da017c5054057849229f453f814b0496091435780af0062015c25640af849229f453f86af121a243c0a5811f0082)) (q (ReplayFast.packedGroup 6 0x8f61f08fab047a0ac2209c23d07c20ac21cfc695026612f20c5c18b16a50bde6d18eb51d9636d45c382d50e662f5c35b8f21178624fc5f48f2d08260692004c2f700120e7a1e1c3c3171507e65c3818303f10bae7d782ea883f3e247cc44179f0e1b9211ecfb704790bb67db82ec87c33edc20b430d87c20c3220cc9b904c6155a1a2c345170d07be22181ee85c70b8c5c54415961a2ca458544058dba2e1a201c69f10b90ff62558870876f2c345948b0886430c841db43f9970a184c4d1439f873e27dc4f8439987920b1a18dc97507250c5e5ac89a507323b2a0a9cb8314062e1c29088ab05a62a3c19888fd10ae25ec1ab831b062e26fc2028365068618440a98bb682c709fc2c5816287ef2d14345419f9f0611140cf434b970e100420283430695093e78c824e87e725dc3f743df823e05cc21e4143941a050a1eac3d503a90f5e56b881a8007000c25343d58956123c16d438993420e220b9c74502e50a1628d828482e71ddc0b9421585a6160c26440ab80fa08b420e80aa82bb164413a815d042a15c21e5c97f07650b0e56082c318610f0e3ec84d6877f1a5401443bb86fa01f420383ba81130b1404440299406180447e80290f19019603281d88773389c2e743ad961e130a168c8b505a1056668e8159170508660428a90838b224c10c81c4874311147d5439d89561eba038cfaf00e109161bc85c504890c567c483148733153475a43958b42234c51c8a76871b186c222438792ee244a1bfcabb12890d9e7d78f871f3201c21a5c611075101c630d807080eb01d444343478552109a161c777122d0a8e0c282b0834b37146e381c3037206f4190407580ea2e120adca210d2a1d4a03ac95502b60a8c1be86f7171625542a281a500ea0d2c00684791576245c48c42a38dee2e2c1a38275153211f43a78b1511b60af44348b8d06ce1bdc5c58347153221a45c6874f162a236c15e847d04ea00cc161818702ae1bf44af82a3066e150c21743678ee6323c51a88a31222115c16185430f5a1bf419b842e868f255459c87c90e9e2aec41183f90d56243c3bf860b155e0d1c435434b957625545c68ad707f2241c3bf8aae868f29443b1434586861c541b242e99f5e0ba2198c6950bb90ca635586ec824f143409342f985f211fa192ca9f14d90c8620a841917350c762c688a5135d0c663718fac862b177c7cf430d9e4a1aea184c71b0bd90c162f385ec85db3f8c36341859fc6061214bc9e5052e279a16ec0810a250b0e1b982dc848f0ddc12342858b1e0b0a0d1c285034505be3e4816e84931464124410f821e2e1a017c30d005d0b8e35688811369091e1238a4685bb27fc54942c3850a11aa15fc56d1735087e10f85ce8347163c0d1403b807606a215bc5690e7d0aae488889c853327dc18c41af942e06ba10ec02300420db20aac14d02aa087213bc01900360db2130c4090cd5093e782840b07bd04665678ab10231001e00388188497106c4f342498b662352123cc59162e28220b7cb15109905860b781610945091617e844708d908ce169834683cb389c0078e24831b116422489ee82ff37e43e4872a827324441e4842913c9036648884590842279a000c17f170e2e340f281350272106c31a8765088e06345c6817f027204d420d86350eca111c4ea807f170609445c68135000204e4392841b11a62e1c0bf8903119218d459c8765070a111c4df89d5010201fc5c180d9105228e456b8b8d0fea157206ccb8d171602b41198a210fea102456b80d9174a2ea45cc84990baa307c2aa418d827606320bfc17f171907760ee81cc82ff04e409a841b00021c944818a2102fe22fc5c1423f86fe25a211cca1d0d5a22045214233971617043f3836a84632e2c1c18be30a59063e0c78b86843b08742738b8c843f0a1c5ef421b84c62e142928b8a83271ab4471402f832600ba10bc2230359082e4598b22840f0af447a41599a660ab40ac40c1970e09f406041f7943a31f20ebca1912f226b20e2ce1b0555032618480c8820304045c5408992ee022207ecb1301f906de13e8664836b25dc35941738fb6299a0a4c13502e504ce4b98148821b222c33d810d0e0903160628b8281b704cc06d40a9971a02a20d7c9f50741057e47e8a0308361612028cb851312057c0288df10bd22e3c2f98e270c6e0e9c2cc419b9216086a05ec21f0bc901466f283290336098c52a894b04ee02c45818da30e760adc68f80511bca1f2458a8abb100a1d3c36686130fda071405e40b5816a29520d5c5730b2503ce5c1845d01e504460888b8c834b115c58a83b9057a23720bec17d034a204a0d1c51b0585067e17683d482ff15a41be807f046505ce09c848f106905c65c580b10e91036606c869c82d7120c198416792c213120b1c51f0585052e22b89f282931f745d1413f9426068a08cca79040d04062e287e681c301fc10b40d1967612ac57f40c98b8a075a062c56b090103065c3804b10a502b65c585c511cd014639d82b71a3a01440568b87170a219c43a40ad970a014439d82b71a3a1af42e585c3015a09346da8dbd17f6371c3cc87890182277c55240c1954a02be486890f032902b6028873b056e347435e8b850bb617142e5405180a22e12044c38108060fea028c73b043e34cc15b8d1d10ce2e2c0588051171a11d435e824d170e36d40d8804b1b7a) (ReplayFast.packedGroup 6 0x1a843ec841b00d2030c4148085161a0a62042cb830a660352002c063000a2e1c00d810317162e1455d827d0ad221a45c6804b03820a540f58081170a21a45c68abb170605cc458802398f226bc09a401b97162e141668abb10d2054409f8e271a3a1cdc0818de5101e11bc31b8c03138a0a3c6fc86eb158e3b2c61b8f0516821b1415a85f507fe2e2c1528f4313520b9c36e8f9309ce102c78c8432800b2e2c0318b8701ce00a40818b85010a3e4c20a85c31e0a2e0c2a088691c4e36d41648bc3055a1be475a84cf1a3a1cdc6f2880f1a6608bc31b8c030f663b2c5c68b410d2e006c2ec82e1056a17d45ed85ff05ce368c2738abb0ad22714269802308d208646218a350b8e14a43618f83167a0c541728df904ea161c23885f1082200141ed83f104ca103c4b8408580c62e140b9886917061a545c68521143a15244bb867906fa0b4c0ed88e311c226bc39a81e105ba073c04283cf115100a671381031a662e0c15686f91b6a0b2434a8da31c4e347439b81031bca203c117863718061ecc5c58b8510d23b2c7828b8d16821b1415a85f507fe139c5ed8bd704e60b9c78c8f2108162e0c0f78b8d08162e145c181db1e8600a449f8bc3049e08f20f7cf930516040c5c58b8510d23b2c5c6840b1e0a36d455d8e270ad2271426980230036379468e8b830b8608646218f83167a0c5416f86631786099c30b8a031bf209d4238833703dd0a2e7a18029127e0e320edc5830b86109a073c063170a07d4073413f967225ac5898b0b11c22ab409acc430a5228fa073cb830d2a27f44e88abb12d605cc0998c79185e26bc09a88c911e2143c0ed8a4f15de1e3c3d34085871618b40e98187029d018e5c18063170a2aec3e58b8704fa039c59c886902e6245c5c68b0915fe012c47087dd146a11d462185ef0a520a2c042828d05261d6c2318a3914dd039e0318b85059a039c09f886908ea2e140b9835903ce018c5c3804b15762e0c2b0834d06920dac149852918c6331c63b877f07a904fe5c280e700c60b341ac81e717061f2c5c3804b06fa11d44c3857706a221a41a68293198e2aec5c18c790b45039e5c2806317061f2c16682a5170e012c2b48475120a2f441d8842c81872e2c43d885f0ab102165c3804b14d212ec073406380c62e1404288e9018502165c28b8700c628745c187cb0d2a28b433c8b45010a3e4c0b9886905a225dc5c68937012e04fc45f838b0a421a8c502873503c20f2c5868187078a1afc445887f187a205c1e68acf129e0dc41b18a770c720e841da4063810a3e4c68e8737020637944078d3317060ab4117863706be3c645c28abb00c62ce41d381731c4e300c14888e910d2245c5c386f91e0a2e34765876116122bfc2908c3716b2102c2738b170fba22ac3c286c518f230bc1b28a65026a118c40382bd1d6a19fc7c187331e86181c1ce4063970e02147c989230a422e142c1886911562e0c34a82d3157605cc48b839f170a2aec0b98917010a3e4c2c1886912460b4c5c38b83085a26dc1c88063058d0e7e2b4837d06ca10bc39f87b513d50e765eb89a9048d09de10e827717410cce1cf8b1312d61f6c5854085810a2e14199843b01872aec5c18695143a256c4348977170e1f7447088cb18f2238c4f88b170a520de406140db8cf22e0c5c680db11b228a41c3848f06f220642238409137e0e6c32681d5073a12ac16e81ce887723a4199cb8517060ccc5c280850876105668e8737020637944078d3317060ab411786371c4e300c1af82910df217d43d08f050d2a28b47a1886912ee17ac04b88e3062e2e34765813f1d6a281447084e7186e1ccc20a8bd70bfe226c34b89a905ce21a45c684e71e0a3b2c5c182ad02061be475a873317ae36d469984451a3a368c5f48bc3084b3e0c212443b970a0214168cb8302e621a45c682d1085d107e4b286710f15021668e8737020637944078d3317060ab4117863706be3c64042840b170a2aec1d38e2718060a4420f8379088e02145c2817315762ce45c388e90e8e245c4658aff162e23843888a350a5222aa20fcf43085a1a543a38f0500521be45c68ecb0ec204b475a8b5909ce1ccc362841e86eb0b9c2154085970a0dd421d8b85085a2e145c183750d2a27f44e888690f962e1c2b48447179a06cc0428a350a1e14a445581d900fa2c6415e8abb1626123446d878f15dd10ee2178437820621a47658d1d0e6e37944078d3317060ab411786370666389c60186f91e0a2d64362835f052217d42058f1909ce30dc3c28f4313520b9c34a802908673ad43998bd71e4224fc3e28314885f0df42b484470e220d645c38b830f960df42b48447179a1c440428564885b2e0c0b9839e871b1f145e1838c8843003c5e6441f97ae26a4790842c82b336d40ac433b9a3a11ba123cf21127e0a8a0e5c74f170621cc34a8141028a184c38483c7067627dc22c8081048e1102081cb83020624644c08b850395104e48888aa87430d6c08c438d881624fc127841f0742104a18acf83088a108211ec3151f0611141c6823c85473e0c222861b182a0a8a11ec7c7082e08f2216c93f05ce1f1430e82ed0562061422287c688573e0c2228b3d0c360a8e17687c7054510a65c1891105e6216a213c87907161244570442593521adc59e84218e5a3eac209c61d0fa6104a1f0c2bd0da5063e0c781890785)))) (q (q (q (ReplayFast.packedGroup 6 0x241c48d87fd13020dfa026cb39032a0e542f040499f2600fe3e28f83088a0d9a011c0051706008c0724029958e212c0b24023800a008c0148569170e2e140248b85170e008c002803f02f501265c68afd05ea11d428e82cb058a22ac1d8801f0bee1674023cb830d4200145c682f50fb216dc0d88438807f2e145c38029004600fc0148b85170e008c0788046807f244400282fd05f60bd400080f10f822ce40028b8b0b3a062413e85f70e3a2b5c132803f06fa15a45c1837f0b46174c21181e70e7d00fe002875b0aa200fc0ee40478ad20df42af857f035600145c587490312031c2e3871d04ca012427f850d008e23ba024c37d0ad200142808483008f0884233844f023a12c40424029804600140148b8d05ea11d45c386dd15fa147442188bb05260b2c16288ab06aa0d5c5c5859d031209f436185f70b8e1c7402f81d904ca0c4417f874d0302158c07d8b3914dd00a66538b87004600143a488e70d622e0c483885a80472e145c38b830f96018c0118b8717062e143e5800500c6062434a89fd13a2011c5c189fd0d2a274455d848d026601a2011c04917061f2c0028493171a12545708f430fea3e4c205837d0ad23c1417a851d1156139c76581891a3a1cdc1568d33045e02d43ea84451f063c642a583a71c4e008c5c183a71c4e05cc7a187cb000a1fd47c9840b06fa15a47828b8d05ea14744558189145a2aec68e8737055a34cc11780b5088a3e0c78c8141028a184c3848db50cb6300c16c8761025a181c30c804d0792263c02c8095140a280c0e58eb505aa0b244d28bc3099e1b1412786b704e600a2026cb830e121a5431188170836253c4f588bf0e7e26bc04e83b30ce6222c1e24023809a0f244c780590186280c4e68eb512322e3c6f285f90c6e04b4601860715f2186401140c383ea05cc5c186950186053438385a3012a26bc306824a818707d47a18b830f9600143fa8695018623f40a38af513cd01360b98f4317061f2c00287f506fa15a434a8331133a1cfc061866d0ea21c1c381888b009901261be8569000a2e3417a851d11561b0c0c48b8309fe06ac1d385010a06171c3ce8b9b04422274232844f009204ac042407786fa15a40028b8d05ea147445583b103520d4c16282bb00ee227402482b281873e4c2228f8308163c647828ecb171a139c5c183a71c4e347439b82ad1a6608bc05a8eb5171e17e409686070c322aec3ea86411046379431b8c0315f2008e61c86c513522cf46da86f905922f0c2678022812b2e0c34a892d078e031404089b9102902161e085f70761011e002849509262aec5c1848d008e0e245774069800a2e3428e8b830f96062417a84ff0a0622ec2e389fd0d861a540b9896b18ca26bc1be89f1081a06ac3ce876e80c700145c187cb0fea2e0c34a8a210b2e066c56b8907145a2ce40b98ba91732106c43f85a313e20dfc36d855c808f2e0c59c83328047093c35b84170632008a014c41706321f14011c2e9033e0bac140401b800a0bf42808126800b006c011895b0fb623a4002891117061a5406d82f311c5008e002891102ea2e1c00289111716062c5c58b8700362ce40028911008e008c0d3827d06e6078c5c28abb146a143c48b81f902d21dfc5848195052600a451c857a8047001402382f31e86139c68e873702063794407801b067618dc7138c03056a23a42058f191e0a2e0c69982ad05aa17d418b812d0d8a26a41738b8510d20efc7658eb50e662f5c123401b970609440118047054a2e14002891100360f9a023cb85000a0c7a014cc5d14de1d6c507401b970609440818029170a2e1c01181a7000a368c68e8db5099a244455d8b6300360b34178818704fa012c51a852906c6303c02385ab068607340408f051c4e1cdc6f2880f09be18dc60188691d960dcc340836f02d20b140dc816516b21b142058f19056a1d8409682a51e8626a41738a0f02ae37e45ef856906fa0eac0dd81bf0eb60a4c287877f03f23e4c0f18475088a2e0c59c841b0a8e29bc39e8a7d12da0b3c40385cf1d6a2f6c5e185d10849011e5c28b870046069c002891115762d8c00d82cd05e2061c13e804b146a14a41b1856900520df40b482c5075606ec0df8373141e0254287877f03c611d45c182590d2a157c20d826503020f4406c811c8053008c5c280050475008e0028905171a0bcc0bb8b830d2a0014488837d120a2e341798bf3085215a45c28abb02e6245c51a8b65170e04e42c2852900521cfc21b804304663e4a002cb8300c6001459c80470fe2256c4bb8b8b11c21f743ed8b09076e2c445c38b85157621a451a8b8d159e2b5401186950cf205b450e8009187a1c02023cd1d0e6e040c6f2880f000a0cec31b88e91e0a018c2698b831e32102c0348047170e01a40028b3900c62e1455d886902e6245c5c68aff0fba008a023cb8b1c4a1f2c023898b056a300c6d28db5171a3b2c202898313021d8426684e71f2609e40968165192a2d6475a86c50e662f5c139837480d3040c00288e908163c6468e87371bca203c19d86371e0a2ce403184d306be05645aa81c505b203745c28e27157621a40b9891702ca36d45c68ecb0ec22bfc5ac82c909ce04b447087dd0d8a2f6c2878a3517ae1dfc1398f2105ce10ac1518f9305be299433188071785001607b8004808f1d1c55b890715ae20cc3b380471706) (ReplayFast.packedGroup 6 0x33c31384ab023903365c68b39019a2b5c5cc411d871e043e0be845a820b222c44088a2819f28844a481790d62094a066cb870126248c2e084f9171a1894510881702622e34510890707a5000e13180031519032e5c68a210b82032c3128b87031208e43d588a30d6206da065cb3711b225dc510867907ee206420f85a50ad201fc1be84570779024e5c68063802a01065c183870045004e00986f080372f5c0318254802b004c22f8b8707b2004e5c3810f0046006c009897d09ee20d415e84470275004e00d80cd03c2008c59b80050312170c33c8ae30082006c06685c3019600140c48ae3002a004c5c64041895607543ac880d00821c7a00ac0231706189c47640138036170c00a801315c1006e06580230cf22cdc2e1800503122e0c1c28569088e0dac08280cb023e001428e8023166e06245c1801b0b2e23643fa8c9f17da09ec1eb86330125006e2e180050a3a08140c482fd00462f3421080cf0b8e11e443c801b023904165c6800111b228a42cb80d712ee26b43fa840907ee0cf4040865503aa078c2b389a115c6041208ec3ef0239047e50e8022823b2a3c0c040cb8196091400240cb970e170c065827d0c12060c04782f8821f001412e810f03122e1a087c00504ba091400285bf04ba043c24984951342008c4f1811d171a27742448b8315c61a1c495879e823b00142df825d021e124c24a8ae082271c240b08816821f043c12e41118c82008c5c18a7504561e52087c0230b8621e4488844b070a111c1f5843e82071ac4356823081f71f6459c896b15fd03de3bf867c81e3027c04d88ea81cf02844c2407581b62e2c03a826300fe205459c880b162e2c2407387db14c2245c5c240e7962e2c1a072c0750129037e35081b1013903760e4841881b7036c5c188810fb20c2c19c81c881b71f6403a807f16720a243ec88810d5a202c06cc9b904c61562028ceb509ce01442fc406985be1f1430e82ed00d20ac206ac1d50ebe1372063c8bf031a03ba062c4571716044c356876b065d030e1848b9509c6379440740c180fe09ac2b781ec816b008c5a288d917061a844bc87d70cee0b7413081d68103008c4bb8b37170622c433b8081135a10241de40a78d422e0a04ac02302dd024e0118b83143a19ba042c023064501d603a8b8680d306143f440598406080442a404d80fe04bc2b68c86808f2a3c4b3403f971a008c002800101ae0fb41504023800a01345c682f500b211d45c3851d115604ac59c8047009a3b2c0348f05000a2e3417a805908ea2e1c28e812b11562e840428df91a3a1cdc0498de5101e16246d184df0dd6224c0118b3902220a4c025827d01be231c5378a7d170a0a1c6da84cd17be17345ac86c508163c6418482d90ec204b41228f4313520b9c0c4843903e619041b18f9309ce2e0c01f893f15760c9479083f917ae219c1dc8bda8127008c4434085967201345c6805908ea001417a8b870a3a04ac4558047170600140268b8d05ea016423a8b870a3a008c59c81110526012c14180df118e29bc5c281a70312024c16580c10a4e10e4218820312a207cc0da825b0d0a19044658b2b0f720212023cb8b0fb2042445d82890756007c0238b84810b28dc51d84d080b3016401180a680b32e0c1568d331a3a1cdc11787d51b461d0c05a8e2718060b6402687611d962e2c5c68023110e0b5461b83ff1f0601a47828b590d8a0b5c6f28005170e147434a8b8505ea139c78c8a2d1b6a01647a189a9010a172416484c7012a37146e385bb0b5e13cc0de80c311562e34169815d0cb22a3c26540c39f2600fc17b8143074a06bc095889b050e2c34105409580b23d0c0118b85171601345c680691e0a221c0028b870a3a2e0c34a8e27055a34cc2738f191a3a09d43d286610e3e2354132809505ee280c2ee8601112e1ba41ef409597162e1c13a804d1d9634cc5c182ad1c4e34745c68023110e0b5439b822f0faa368c3a18c0300d23c145ac86c500b23d0c4d48b851b6a05cc05a82d90ec230dc1ff8f8305ae00140c4844505ea00fc60a8f9300e205740878153082e253c12783df023e2f0c48688f305920e62042c04d1d9634cc5c182ad1c4e34745c68023110e0b5439b822f0faa368c3a18c0300d23c145ac86c500b23d0c4d48b8502e602d416c8761186e0ffc7c182d7000a2e1c28e86950816111417a84e71e322f6c5eb8f21127e00fc60a8f9300e20b4c20b824f1786280c1d2860102be18a41ef405980462e140268b8d1b6a2e0c1568d331a3a1cdc11787d51b461d0c05a8e2718060b643b08ecb110e0b5461b83ff1f0601a47828b590d8a0b5c6f28005170e147417a88ab0816139c78c81b306f2111c5d08059000a2e2c2e28205088e0de40268b8d08d2008c5c28069170e062428e8b8304ea0a1425f85e3137e0fec57082bd05261a3c231894f07bd01666fc85c917b62f5c7908273010a2e2c02c80050b8a111c1bc804d171a11a40c4851d05ea22ac45c82d309161e8c0b18ae1151e053c2e384830ada1c42042cf93007e0b7c3318bc304ce134c1438711162e082a034c02311d101660268b8d000a1714548404d809a2e2c653404d800a01341228b830d2a01645c2404d804601345c24063843a055413b821e809b2ce45c18ad7120e05cc0cd843d0836013457f87290eae1fdc0ad405f95ae0d1a02cca2115ae)) (q (ReplayFast.packedGroup 6 0x11ea073c397193101b628181c680432e1401080150db22092010c021031e0402010cb3901ca00845c287d9110203ec1718aff01b202fc1c089811306112403f80310512202c3974021889200843e4807f0fb204045c5806d002a098c59c89e10d56039c32988df022a21dc58b8bb101462af2073c6b10d5a1a545c582630ff5008659c86ad171600544f08afe803f03e438780ee8033006400f80210fa1028600a825c8137028404d81ac80a7241c02940038b76068c1e48002818706240c5407193062604023806b920e2e14029c37f15ad011e4bb8b8500d62e3406d8b3900a614740c4898313020394011881f00fe098c6f288eb03d203c4073835d04262c5c6998df90ca61aac11786eb008e3ad447f81ad129e0aa433e404780d625ac0848b8d01b6389c4e280e50046098c47582131bf23794029818906ba34cc05e880f0b12300c7658af91e863e0c78c840b1e0a030c16c8761025a181c40f8983167201fc0f48b170ca611142b78229044a2e1428e8981158e2d0439986c51352011c01186ab01ca01fc13180e701e223fc0d6894f01ed011e273845705ea2f5c0748c1514c20a24470837f00e21cb45088f93187e09fc1698995008d01ae0358b8481c706a400b406b81ca008c03f826303e204740118b8d04c625ac03f898300a626041c082f500d62ce40c4826308ae0c3c1ab835513260c1c113856f05121e7430885bb01c501ae48782a9171a147444e894f08061aac08f895900d600dc22b80ec823f243c4a7804312b219f40ec80370576115c196411d804603944c0881f023a2c5c07e411d804601fc13180e503d1014e4b5811b1306008c03f838100a6244447e89af08ae298408e802300fe2e342038365132e0c3c5c288ab11221ddc47b411d822e2e1208dc02300e9045e4c183810d6a0f8419a410b81d20a8a084c023171a03244ef805394c22a9449d40398072014c07c40ff911622042ca40fd967212ac58340d38c5a0852026c04d170d02e60e780ff01f9022e2b681ed01720ef203cc4d90ff101365c2808b050e29f40dc804d15760394002826301a60134002808b037201e40f9810881a70a6c1bb8b170a9d022e0268b8505de042c5c28a81009a2aec0028dc701a61e1c04540d3822e042c5c28a8100421cc40268869171a0b1455d80d3000a37146e387bb037a070c3cd84d3154a183c6318aab122205a456a8a8f113a11dc56f81990342047403f8457023620041c0872111c10476486891115760ddc3a289af0ebe09042cf82af137a08241d684a48213013459c80e5000a098c5c2891d09a6136c22b836500de2aec3208173122e0202069c015009a001405f80e504c62e1408e807f0892034c3bf877708362ce4329805f162e16f42d8843502120ef2069c11d009a00545c28abb000a2a944ef837901a5047600a88e8821324bc0d240cf851204241de40cd8fb2210408481ce80df15a41be83bc809b01344b5804d12ee008c26d84d306ca0e045c28457109e12c44df8287057a2c8a026c4d309b6013401180cd002a22bc14e8b17088e01ba066c04d00462e0c26984db143a26c43528329117e24340ca837d056d01be1bc8710809b01bc5c680c900de2e146e38dc5009a1ac406688cb16722bfc47089e513ce0a5c511829f161a18e2026c04d09a6136c02f87ab1176175a066cb8d001e02dc05d851d009a06245c2891d1b8e37140de84d30d8611e445181a1067e0bd427f889d15760c3c3ce831303e6158c24683ba80df01342c0804d002a02fc02fc98b0f55013603785c50b82013427284fb0b7616bc02f88e9120e03345e08dc51b8e2e143dd81bd03861e6c269807f08ae033c0dc82bb10120da415f8800819f033422b80e500fe098c01080cf162e2c4458682a70c9222fa069c4db09a60d9442780cf96722c22026c5c500de241c06685bb0b5e2e146e38dc5037a070c26984db070225ac4c0898305520d9402682bd109e236c3a2879701a903365c183930045024e5c1807f04c616b4153406f812601bc1e485c50b8203345c18023117e256c47040cd81ca098c049806f171a139427d85bb0b5e371c6e281bd0386136c2328b9b167203342dd85af0386371c6e281bd171a01bc2328b9b0412024c2e28b8511fa16144fa8a010c7228b2066c4570b5a1a3408a409380de2e342dd85af1b8e37140de81c309a6136c1c0897712d6008c232807f173615b40d4406f971a13bc27d85bb0b5e371c6e281bd0386134c037834f01260e044bb896b004601345f5879d060e0c3a049c4fb171a01bc6e284ef069e16ec2d785c50b82371c0de84d30e9a1e74187820916722e140728a2d11962bfc58b88e10b0a0a7c03e889b12ba27dc5c1406f8b8a17045c2829300de0b4c162828714fa2ce457f8b0914de29d45888b0d032e2a7456a88c911361d7c14b4081961221dc10380d280df16ec2d78b851b8e37140de81c309a6136c1c0897712d6008c162804d06ca0a1c15e86b51645017e2e285c100be2604037405f8b822e1402f8137024a10f2037c8fd0b0a37146e38b850f7628044fa8a211672232c586889b187a1e4200dcde5003500fe4918093171a241c5c68ad7002a008c4bb8b830d2a236450c806f13da11642b487f506fa020401f40939246142449187f50126098c5c68a21124617040008b870312000c59c8105019a) (ReplayFast.packedGroup 6 0xbe03f8b391196045458b8082804b00946538b8d005e2e0c0188b850ef603241e14031804a00c458b8175121e24344ef891e8063039445d8025005e2e0c03f844d06f205d4487890d0a1603742d4844a805f1fc46538025170a2e34011898b130626044ef85ef019214e2012cb87170a0094002807f194e2e3401880430ef6143c55d84571316045c0174031931600940028b850ef6329c5c6807f08ae143c55d8031022e0d64017c365005d0096012802300ba25dc50e8810804b329c0318b8d117601fc59c87d901b60a24012804307460762012cca7171a018c06d851d171a0bd4012406380fe115c2038b39019901764ad802280b70e0400a884f1481015e09486c901d9012e14e80a1170627f40b34009864e0744004404581ca0a9a007c00f171501064ba80d4807f01fc05c403d8436001200ac381002900be0028074804f03944ae4015857a26344df401381ca192a007c00503160d72000c001000a003c5c280e50002001403f856904861d1440f8b8b16ca243c486858d04da142c197400f88ae003c4b58027001e00045898b8511b6001460e82bd01ca25ac03f8569002a098c40a80131222241c5c680b2804f2e2c3de401395762c4c3db803d12422a9407a89e6801f00bc0728001000a15a41be807f001e004c24f83bd170a2d94487890d0a16009c06285fb00022e145b2890f121a142c00286ad01b9009e03f8569004d00be0728001000a15a41be807f001e004c24f83bd1716009e131881501620caa009c00108ae0012007c001000a115c0078b8d14420004483837d01ca001403f8569170a0d04287877f0eee2e2c009841b11e6098c40a88bf004d003e1be800101ca0014017881f0486003c57b84570ff2180a007c001000a115c000800501ca15a41be802f04c601fc40a8041093e0ef449781d9006a003c0218b86801f0394017856900020014131807f06fa0ef44978815061e052c3fc82bd103e090c5c288db15e22bd455d88f5093e07640f38015123601140728001000a00bc131807f102a15a41be83bd125e379469980bd101e003c7138da30c420ad400a87f9057a207c1218b8511b62bd448d83611d960c3c0a5863718062bc455d88f5093e07641b6808b1e8601347828f83077e3ad457c8c39007e3c64362830d05ae26a40188401170e36d40068c3b02ca1ccc5eb80e9182a012c05b847b00e62a0418a8f930a42034a025c26301f2013c1318223170e094c1c188b70b561844288821711561d6c03983730122166a022c4d901da11ec0278073011a000455d8031042e2e1c5db8529111609d463c8641021d010607286b10d2a009a018cabb0a1e00c201fcb85000a238c04b890d0dae1b4436a88210de9003e0728001000a15a41be807f093e00bc1318815077a24bc0ec800f006a0c3c07c801d170a0d0455d8b650ef600c663182aa805f2e2c000817517161ab4017837d01ca0004002807f0ad22444483890f121a142c5c384570cd6037424f892f03b229845c28b8b033a22aa017cb8b01ca0004002807f0ad2202c5c289b901ba2d9430f86b8804f01fc03c4001804e000401787d9008200fc5c38569005e01fc01880db06fa038a020cb83004602840538717032625dc50e8c6d13d61afc18e403181ca01fc01f8569005e22043ec804101b2115c1be87ff008a260c4c08b85136a00c4405800f09b101165c3802f004218aa020c6ad005d00fe589896b105200be5c380e5167226445c58013031200bc01187ab017602dc23c881f048601044b5803f14422e3428e82f509fe2c4c2828b0b124223842c24041805e008c22b8b8701ca2e2c0178023132206240008b851576098c6288c2b00fe207c0828b3900de1ffc1d78365057a2bdc0f388f50c8219b44168812807f25ac4c88b87171600bc011801309f22ce44f288e10a45001e4678006805f2e2c3fa8b8b0026009c0178b870a3a2e2c0778013126e287433c8189167226445c28abb02e600fc07387ab114613e422b807f03ee02ec05b88f304fe11e448888e109fe0cfc280834b019d00fe0138b8b002624dc50e89770cf22ce45c1836b117e025c35188e1153a2a8416d848502221b3c089402f971a032c0204027970a00fc5c38991004e05c4630808f008a1f6445d81d30bee15a41be807f018a06a2013c02705ea00fc23a8b87009626445c18023014200bc01180a112ee2e0c01382f5170a11d45c3804b0a3a1f6445d86670b6e20a406f8b1706fa015c011897710522c5c5c180b50635015e00b80eb076100be2ce8495070e0df401783dc807f009c2498032805f14745c581890d8606ac188871c804f00fc460400180022302012c30f113900060548001007e00bc00a8991170e062413a80850a3a190c03d8495004e02740318076800303c4054802303c200044c880a9004600bc0128b870f4a09942c3827500ba17c40c4805b002a0924042851d068a0732000cb8d0002035c0ea875915ae0a82017c991005e1c7c5c3402f815200540118a1d12ee2e0c34a89910a5e0df402b84590962190c2b4845308f200fc01783ab01b502a64c880a904c6129c5c340a9801e2a645c3400f801e02a2078c99109121f02077c015126e19141fe4093854e024c15d85010641039e4c8801504c625dc50e888b020627ac22c80e701de00945c381890c1103be11888a30322))) (q (q (ReplayFast.packedGroup 6 0x2c48d800500422e1c00f800b00ba098c0728b39171a147400682f5000200240038017162e01fc4f28115101609bc11f8066802f002c0254001800a0174072807f08ae002c59c80310fba2e140f180170b5e16ec5c682f5170e1474010801f04c60024470801b15762794405802704de1d340f9802f00021dbc15e864108c63192000c0010101005e0028b8d05ea2e1c02e851d0312008400f8013001603941318023001200f44518b1700fe048c00b827f1016009c22b874d004a001422b837b13e5009623d808709fe012c28089e5079209bc095822d080e00a43084021800a007c358805d04c61aac024807f0d2a002c010858501e6039458b8b13185a031c01683a300a100860028b8700ba098c00e810304e21aac00580130d62095c59c803109561a9c0248b1701ca01fc4058b130b5e16ec3ed8695122223e44ba8b8d08ae024a00bc00f0b5e005a00fc021003b0024007401b80162ce458b8006802f0014007826300d9002e5c38b85130626040298005002e0174072807f04c62ce400d80051f06017c7a189771e3225ac782840b0026389c6fc805d01ca379400b89c5060a003c0c480471b46018460182910ec204b43038b8d0a3a3b2c5c2898313020e043ed84ab0d3234cc3af86210dd62b1c5ac86c51352002c083804301d20aa44d784b70bfa026a005c00512d6004c02e800f0312011c072801713021f6c3af80a30182098c1c0807f08ae022c255813d171a0bd428e8b8513062a4c23d8a25001616542dd82710f3a22744a7810d003e00dc154895880370a244054017800a25ac22b8b8500ba005c1b2801d000a017c009805d12d6003c0c4801b0d32013422b807f13021f6c3af84ab170a260c1318a211212189c4f4881700ae00dc1548040803b011c1218abb00b5005e002805f1302006c3ed805d12d6003c0c480130d321d7c255804d08ae01fc1318035002e28844848062803725ac1c08b3900aa0a24002805d00be25ac0078189002600ec34c82630702039403f845701160134071866b0ab606a40f48a210802265c032801b01fe011412b801f0072007402786950e0213ac0d6867b00e6009201cc00500fe009c0c4801308ae098c00d8595008a00e404c827f0a9a05aa032c00500be288402e804d08ae01fc4c182630d6211ec0f1841b12ea018e31389e900ae205a01dc00500ba25ac007818901ca01fc4c0838104c62ce40ef80bb09560a2440583010075018600280e51bca093440786370c421a64699405f804225ac0074021800a00845c3405d80262e2a02ac00500fe115c14489f280a3202c032404d800a115c1c0896b0961004e0008012805f0004017404b800202ba024c0010bc1010e0008048807b000402f403180022bfa011c0011195002600088e8800f0004584400597061a54003802306060012003c023143a25dc00388d910321024000802301ae23640258977166e2e0c57f8b09070e12ac58b839b0cfd001e0008b830d2a008c4bb8b37000e21fc4448aff161223843ee87f7161a2c4400483cd187a2e145678a7711ae0dfa003c023170e28745c186950cf2001c3808001000a008c3f880ad143a2e0c34a8977166e2bfc49b87dd0fb61a8a003c001170e2e0c34a8b8d004619e40fb8043000a14743f88b8b031228744bb8095000e000401e8b11161a2e0c3868b8d170e1a54011867903ee010c1ad87f1171600140c4820d04fe05b41d48b850c720462003c007000200f404a807d162e2e0c3878b8d170e1a54011867903ee010c1aa87f1171600140188001007a2c4c03e8b1717061c3c5c68b870d2a008c33c81f700860d541ab87f11716097c20e80ab07d219aa018c06103da02ac113874d090616bc22a8574800f0c3c0fa80310136027424c88eb046e08d44678007152224dc23180d080872e340028b870a3a227201ec001004625dc4574031814a027c0d6402988ca048424340258dbe074a00dc07f08ae03e2007cb8515760004012800f01ca00f451a801b000a01fc01888ad00521c9c52788f503d100c60188b8480530b0c5c2401b962e003c0008b851576004c5c5801b004b23f4007401b954a1dfc00d88ad01f9006e5c38b170d22090c03888ca801f00040078b8b00271ab4012400f801e2e3427380051d96014475a80e51bca004c6da80011b460934782804d0c7e18dc00d81e5017e02c46018f431a662be43588c3b1872059439985ff17ae1a5c4d482e700520a8c07488e3015d00a600089770215006e00d89770236010a00dc01b00022e1c06180ae8037006c072800112ee00141318b8515762ce41f988cb01021f7447087db147230bc0a4401b8002003c5c68b870236010c07280051f063c6476580511e0a102c09680131bca36d46d1824d009a18fc31b826309ce3ad403f8b8515762ce44c588cb15fe02047138b170d320e0c3ee88e10fb628e460183a31a6609d46178a350af62be461d8df902fe30fc1348c3900522f7c16786c50e66173c16b801b17863c84139866300d1010e5c3800508ae003c5c28abb008e245c4c089830486016c3bb85ef06ca318c209400f970a2aec25c8b850efe1ddc5c3800106822e2c55d800504c6039403f8907122e178421e8a35001e1d9c5e087bf162e2b6c4058a2100aa0e6c49983a3008a1a541604031967223f42f782c30fba2bfa007c98b001d) (ReplayFast.packedGroup 3 0x5c0028001001a2e340098b8b170e011c004801d0a3a001c35880bf0702000c13187a50b5e09d40c484bf170a090c1e489e91576116400580151481005e04481d9125207cc58b8abb18ca1faa007c0050002004c5c58009000e007435880bf11c60e040068b8d170e000c28e82630f4a16bc13a8189097e0b2c1fd83c913d2116415c8998801b260c4c0806a801700140008b87031209d413180e501c201fc58b803f039e00640138401042207ec4778ac4801300040028013003a2e2c1318769170d001e009804b12d6003c4c18907135e2e340f18b87000200145c5847d04c61e9454984f30065000600e8021003e)) (q (ReplayFast.packedGroup 2 0x1efc07282630f4a16bc00580bb047e055c0c4851d0056000c00082c507ca0f8c1074003800612fc59c83f503fa0452005c00b004500360028001000e004c00e80090d622e2c05f88e301ca01fc13183811302260c0068b8d170e09d43d281890006011c28e85af1422090c25f805900562e14007847b03c6) (ReplayFast.packedGroup 1 0x60098b8b001a000c00080051672098c07281ff0229000e000800500262e2c003801d00121ac405f800d13ca28845c68b8704ea))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 8, ReplayFast.get4 done.1 0] = [0x40408a40800000000804000800000000000001000a020000024100000000000, 0x40808a40800000000804000800000000000001000a020000024100000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40408a40800000000804000800000000000001000a020000024100000000000, 0x40808a40800000000804000800000000000001000a020000024100000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 8
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408a40800000000804000800000000000001000a020000024100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40408a40800000000804000800000000000001000a020000024100000000000 (by simp)
  refine peel_all [44, 50, 53, 77, 85, 87, 100, 159, 174, 183, 219, 226, 229, 231, 235, 242, 250] 0x40408a40800000000804000800000000000001000a020000024100000000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808a40800000000804000800000000000001000a020000024100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40808a40800000000804000800000000000001000a020000024100000000000 (by simp)
  refine peel_all [44, 50, 53, 77, 85, 87, 100, 159, 174, 183, 219, 226, 229, 231, 235, 243, 250] 0x40808a40800000000804000800000000000001000a020000024100000000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
