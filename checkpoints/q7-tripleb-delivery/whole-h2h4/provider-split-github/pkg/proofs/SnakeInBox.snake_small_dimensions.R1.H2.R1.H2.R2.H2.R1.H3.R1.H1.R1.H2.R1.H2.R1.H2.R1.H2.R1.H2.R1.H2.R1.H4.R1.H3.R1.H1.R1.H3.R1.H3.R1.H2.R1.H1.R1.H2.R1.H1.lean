import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x159eac556)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a453889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be2844f89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1656c3584)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122894))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x63e)) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1822844f821) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(finish h)⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1606b9296)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15687c)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f8ee)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x14624c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c45782f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15d6b3564)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0x1021e43a869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x112a23)) (.fork (leaf 0x1e22c4578a9) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f861) (leaf 0x123896))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x107145) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2d452895) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1626bd578)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121812))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18ff1862e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x173ee02a0)) (leaf 0x19631461883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233448851)) (.fork (leaf 0x1922a444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121cb)) (.fork (leaf 0xfa1d439855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14a864)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722c454889) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1538f6)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10f1e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1686c929a)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1cc31853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x10d1b3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1616bb574)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x15787e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x150870)) (leaf 0x2023045e8a1)) (.fork (leaf 0x104169) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1c234466891)) (.fork (leaf 0x15224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15e6b5568)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x10915f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b45582b) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1558fa)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4781f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc48831) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0x20220430841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1662ac51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1722dc598a7) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1646c1580)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a163) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b9)) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437869) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4c821) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee65ca)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae35469893)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a23346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1722dc5a899) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15aeae292)) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17aeee2a4)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x17e2844f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0x15a2444688b) (leaf 0x12689c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x165ec4586)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021fc3d83f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1131e9)) (.fork (leaf 0x1c22844e899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c63897)) (.fork (leaf 0x340580a012223846010) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x1e62cc49833) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x160eba572)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x16fed829e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x18628c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa25449815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15deb4566)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10415f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e42c839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x181efc2a8)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1161f7)) (.fork (leaf 0x1822c457891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14c8e8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45582d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b5)) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1518f2)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x10e195) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6704e)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15ceb2294)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56831) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x161ebc576)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3446788f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114a27)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18bf102ae)) (leaf 0x1101c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4e891) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x172ede2a0)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 62 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15eeb656a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1857032aa)) (leaf 0x1111c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea35469895)) (.fork (leaf 0x15e2444788b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x1722dc59837) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x164ec2582)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c31847) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bd)) (leaf 0x1d232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1776e75cc)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15229c52889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 56 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15a6ad292)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a6ed2a4)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x165ec4298)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x160eba296)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10218428821) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17a2844e81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0x18624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15deb4294)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021e43a859) (leaf 0x11f80e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1141f7)) (.fork (leaf 0x1622bc54831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d44a835) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14c868)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2b3)) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x151872)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646b859)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14a8e4)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2781f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17def42a6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1686c9590)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227448821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x161ebc296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1578fe)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128820))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1508f0)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c234466851)) (.fork (leaf 0x19224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x1ee2dc59837) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15eeb6294)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3983b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x184f022aa)) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1aa34c62895)) (.fork (leaf 0x13e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4568a9) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2844e88d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x164ec2298)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6388f)) (.fork (leaf 0x104a07) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1da2c45688d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2bb)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f891) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1776e72a2)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d639471863)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ae35469853)) (.fork (leaf 0x15626c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a839) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15b6af292)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1be2844f88f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d86a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1161e9)) (.fork (leaf 0x1422744c821) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110a1f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1616bb296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x188f0a2ac)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1706d929e)) (leaf 0x2023045e8b1)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233464851)) (.fork (leaf 0x13224444809) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15e6b5294)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10815f) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15587a)) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c457891) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220438841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5382f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe618c29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c629c51883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1646c1298)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b7)) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x176ee62a2)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a23346588d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15d6b3294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6985b)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718a5)) (.fork (leaf 0x17e27c4d897) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1822c4578a9) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca592)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346584b)) (.fork (leaf 0xee1cc31853) (leaf 0x11a804))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16629451883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1626bd296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3446788f)) (.fork (leaf 0xf61cc2d83b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x18c7112ae)) (leaf 0x1151c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844f89d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1736df2a0)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234466851)) (.fork (leaf 0x19226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1cb)) (.fork (leaf 0xf21d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14b8e6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1021842f821) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746d89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b45588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x185703604)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e2444788b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456891) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14f86e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422744681d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467891)) (.fork (leaf 0x18622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1656c3298)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122814))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17a2b45282d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bf)) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16228448889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b839) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3421e6c279037a09a21e3c2ad0dca1c7436e43c5836209b21e1c83f108a30221e0c67917e10efe21383bd8a12137a1ddca4514a230221d9c9df07650ee61f983d9076f0e441c9825a876b0e844da83b393c609fa1d8c67d17e10eb6564877a875703a4075825e875331443ea43a79702139a1d2c97512f20972115c22b1876089a1d1c3f317e10e864d881f713690e765f883fd010e03321cdc50917f50e3e1c7838d04b50e661ad836104bd0e5e85890c085df0bbc773438b85de3b921c4c2ef1dc50e161778ee087070bbc76f42bd857a37f21c0c2bd1bf50dfe15e8df886fb0af46fb437b857a37d216dc2db1bdd0de616d8dec86ef0b6c6f5437585b637a21acc2db1bcd0b7616e8dcc86970b746e5434985ba37221a2c2dd1b8d0d0e16e8dc4867f002c6de42e785ce35b219ec2e71ad50cde1738d6886670b9c6b342d185a2351a16fc2df1a6d0c9e16f8d3485c30b8469442c985c2349a15fcd19057e0b24685431f857e341a18ecbef11550b2e5f482ca82332fa408c40a797da029a18dc89717f10c461f583d8861f2fc402480cc861b1e14375874a860b1aec35e8c0880bf017c02d885f0d390c06038825a85ff0a942f189810bad0bbe76d80011db90bb64b4896d18110bae043807c85d31d2c63c874885c734fc6a085ee85bb37041568dc285b7378c6f2812f825e2fea166cdcf186e3742163cdff0e32380215ecdf1056237ca15dcdad1b56360c6188d84801735c400582e505ce369c15d8d5d1ada35f400582e705a2369c15d8da91b22364c6c18d851af235ac1748d58857736646a78c2f1aa1002e17582ed05ce35bc1728d6105c6353416f8d3d05ba0af416382cd05b60aec00590bf217a3332005c00b19b50aee15d8ce885b70b6c67942cd859a3402163c2c71a210af615e8d2085bb0b7469742ed9ae23602175c2e705ca0b446ca8d971b0636146b88d7d1ada357c174cd471a7e30a46a042bf857e33d41428cf6857f0afc67c42e79ac60abc6b242e585a20b8c6a542d185ca0b9c16882c9057e346c68e8d151a12342c6828cf9021233da173c2e11a550b9616f8d3885c70b8c17082dd1a590b8e16f8d3a85c3348c0018d2485bf34c41528d3285bb0af41688d1e857b0b1c15e8d0e858f0b341638cfe859b0b6c1668cf085b70b6c16e90bd2176332a16ec00b19b10b6e15d8ce685a30af41648d0c857b0b1c15e8cfc858f0b341638cee859b0b3416890bb21723322168c00b19ad0b3615d8ce485930af415f8cfa857b0b1c15e8cec858f0b1c16490b9216e331a164c00b19a90b1e15d8ce2857f0af467582bf058e42d48598cc2858f002c66842bf8576337a15ec2bd057e42dc85a8cc4857f002c66942bd99c20aee5f68cdc80172fa46674009801231dc00542b9801231d400542b7801231cc00542b5801231c400542b3801231ac0054007801231540054005800a306400342b1800a305c00342af800a30540034003800a304c00340018002304400142ad8002303c00142a58002303400142858002302c001427f97de2fac602425f97da2fa4601425d97d62fbc600425b97d22fb45ff425980162f9c004425580162f94004425380162f84004425180162f6c004424d97a6002a11fcbcd001508f65cd800a84772e5c005422d94e2002a10eca6f00150866534800a842b230c00342139182001a102c8bf000d080e45e800683ef22ec00341ef916e001a0f5c8b5000d078e459800683c322c400341df90fa000a0eec87b0005076e43b800283b321cc00141d790de000a0e6c86b0015070e434800a835b1c2c00341a78e12001a0d2c707000d068e3828006832f1c0c00341958dfe001a0c9c6fd000d064636d8002831f1b54001418d8d9e000a0c4c6cd0005061e30e80068303186c003417f8c32001a0bbc617000d05d630a800682e3184c003416f8c22001a0b5c60f000d0586306800682af182c00341458baa000a0a1c5cd000505062e58002827f1724001413d8b8e000a09dc5c3000d04e62e08006826f16fc00341358b7a001a099c5bb000d04c62dc8006824716dc003411d8b6a001a08dc5b3000d043e2d88006821b15dc001410b8aea000a084c5730005041e0038571000903e6003856f0009039e003856d0009038e003856b0009038600385690009037e00385670009037600185650001036e00185630001036600185610001030e001855f000102f6001855d000102ee001855b000102e62a68008816f144400440b5897e0022059c4bd001102c62118008815f107c00440ad85d60012054c2e700090296171800481370b84002409985ba001204bc2db0009025615e8000811f0ad4000408d855e0022044c2ad0011020e0a1800480f704fc0024079827a001203bc139000901d609b800480e704d40024071821e0002037c10d000101b6085800080d704240004069817a0012033c0b90009019605b800480c702cc002405381620012027c0af000901360568004809701ec000404580ea0012020c071000900be0368004805b01ac002402b80d20012014c02f0001009e0168000804b00ac000402380520002010c0270001007e0028025000d00760028023000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa9403e40cb81962fc206ac0d517e103360668bf0819f033c5f840d381a62fc2194c32917e5171e14280308b8711345fd445588aa2fea229c45317f511462288bfa89830ad426045c1855a1b721a7c34f17e90cc61988bf2865f0cbc5f9432b86562fca2dfcaa917f116f65558bf88b7724545f945b9955a2fe22dbc91717e516d615c8bd08b67246c5f9435786ae2fd21a6c34d17e916c60048bd68b5b2a8c5fc44e189c22ff22d5c2a50bad1666004854e88bb115c22e8c0686931c5c5848748866f2fe458884ed097d0126024859917e50b861a483371b6a36dc6d68dab05760b8419b8db51b561acc6d642e197e203c46cc8d9d1b1235c41704337866e16ac2d683371ae20b846c58d730666150c17183270592155418f8d03183e34122d6c3371b0a36246b882e08b57360c6c48d7105c116a60d885a5853209ba019cfa300663e922d1c3f914420f6a2cfce330f1a38d2293c0090a4e153a2c8c9f713f630222aac5551a2d151e2a390848b07151c8414337866e368a171c2e31a85150e2a18d528b03224c51d89b08aff24645f9457da0be41842588bfa8af712b424f8c068af30fcc1fc8bf3112626e22bbcf5306c63d522bace850ff63a1a2b9cfa313ca3e922b8c85b0b421e020d7c799035e09fc002825e8adf3b0414e8ebe8adb3a4c74a8e851d0e39e46298e70865b0cb45f943a3825a114a187c3a3061d15ae297826e8ad30f7462d83d680ab2fd4179840b00a9159e4f089dd181115964bd83bd877a2ff22b1cbf101aa30740684561845e08a20a6c4ab029a121a2afc8d90b1a245a2aec71d0e4609722adc27d04c907560ea81d304b51036205840d0ab3181c34e447388e62ff22abc40103bd113e5f98131027224521a9c5af067f0d4c5fa42e5889e2fea16ec2850b010b6e396872704b90b464c0897d04b90b365808a7b09f90af67a983731ea9002e1668557057a0b6c16f8de105ba002c6b882d11af20cfc15d8d8c80170cfc15d82e51b2236940058dbe8aaf0b1c70542cd9c3e38742ab82cd1c19155e16f8ddd06f20e041a5c2c71c110b7e1a58557066e369416f82e51b25155e6dd83371b4236646dc8dad186636aa19bc2df1b1e35c4170c2bf1ae90b7e15f82d11af50afe19b85570ab20b7c1708555057d15661718d448aaf150c6aa45559a2a16bc68945539d9a001c76745519e160014786454d97ea3c641858f1a8a973f745308fde8a932fe482a8b1520ad151e84084ed20fd0cf685082b921450b9e854800921550b961688d7f05ce150c1728d5c85a30cf42a382e305a1151e2a18d5885c734fc1718bf1012635022a2cbf51dfe3bf416c8bfa8a87353c3048d508a83162433a453d8b1e1d320f0cbf903de0784551453981e6097a291ca3714623022290cb0315e1147e31185890b01147653388ae8a371884311825c8a2b2c045784513a066116c81a45118ef6065409d827e83032fe45548ca9155505be0b781810d3d06563bb81950ef5140e42f86fb0eed12f609284bc89fb2bb464d8af489cb13945fe44fb8c7613e642d869c80ab2fd41cc825f00aa0d5227bca7714f20972278c3f317e513b627b8bfc89d31a840b084dd8d5a09fa26dc40b07b513660d981b504b5135e244848d180d135633d8bf089a720dc06844d182560882267c2310366044c10044cd8916123c60344cb92ce25c413f44c7936a32a44db41618d42058434e407597f601d40418450898b0e6419544bf954a2fe225ec231045112ee110822700ea11b6119825e882f20dc41d8bf107fa0244066435193f227f413f41ff84fe17741d989b683ef2c044698aec83bf07ec61381fe83b3178433a41d78f421e7c6044021804214bc5fe414390021ff460440418efe31fc3be403393ea27bc13f402586a22fd2010c02100660094020835517f500e671c8e4e806f3a1411b8e86806b276464389d2806700d401b8bf300662fc401c800300460a145fe8b09083e050c38b8448828729845f98bfd16122fc451c841703ee107c20981d703b20974301814308da275a0ecc6e717f1075e0fb8bf303b2234c48b888303ae09fc0ab89d683b32fcc0ec81df122d12e64ec8c8913ad12de37386dc896b1d743b287468967055c0b886a2894f41a415a906a8943313c1324421852e108220fc837083d127613f888d1371126e1ed8c6507ad126638b8af0890b3ddc7c544839fd60acc7f6447da11611f2240cc6709cd11fe5fa84ab06a111b623685d904fd0ade15b909488fb0adc849447b8c4e19da23cc8d5122d11de42d8865084111ce2748c4d09bd11ae23586a288e32fcc1018213122911be1338c4b04c511b65f981e103c62452235cc7f0d4911263a381a30e8907de0bb81f704fd105e20b8bf0888f18842eb4417947210a420f841683ef2fcc0fb8205122910fe27a84e483ef05dc0fb44398f0e1e2c60442b7a11e0adc848443798d20f7a219c69d19161a7a20bc41717e110a65f888370c4a19d2211c72115e510860e58262883f212c20ec1bd04c910663bb8c970ef1105e33a8c8b0ce510560c0827e88271d1464b874283ef07dc13f440f842a09fa1aacbf506aa31641a8435586aa2fd2203c40b17e910063798bf887ff0a7c13643ed906e1c841f643fb910e245a1f6c59516121d121f5c2f705e2096a0f5c9cf03d627521f2c12d08950f465f88279010a)) (q (ReplayFast.packedGroup 6 0x1d9657e8b0718110d261a48763991e1d1a3acd02b207d1d5e342854b056e18641a5847d07011d4659185b08e871fe413f474187ba317c1ec47118e221c5412e473f9cca39e22bfc57f194a16ca20ac5e30b55085610a89d683d7181c4ea81eb082a1a8a39ec5eb13751cee2c6825c834b12fc0d285b88e73098c61e82688e6f09742c3c58705b91cd63538c870d411ca65f98b01112604d62db81350b9d12761da83b30bd6127238fc3b304fe22344db471d8d5617f4351471b89ea1382387c89316fe26c2386cbf30b2a2c442db46fd906e1bf22e9c139026a174a385cb7f0b011c2648489070b711c1e5f98491008e0ca2382c2251872089a36ec25d0dba0b72381c6ef157e16b2380c1cb0d251bfe41886fd8e2620a2379c10101fe301a370cbfd09da06dc27246df8b160b7236ec7290e4a097236dc29704dd1b6638f871b04b91b5e39b873b097d1b562c682dc88632ff42188bfa8da70a74304869c8da30454367c12908491b362f18b7f0d911b2e38d84b68d93224c34646c797e217a435583c08d8b2fe42dc85bd111e1bbc13f42038b7a080c25f46bd90621c8441446bb84f206c4137411184b6136408845ef8bde2fc2348c2fb0d21052e01d814b0b8d1a660e881cf04b51a5e5f88287010a03320cfc42f085a096a0cec19d033e097a349c29704fa05241374691807a058c2e3468f8c6616aa346ca2113611a261b18bf28c3f403c81143859ffe3f4c1c2461b9f523ef230bcf7f1f3118567bf8f928c273d647b74327864e3d0a308cf2d1e85154e7968f488a9b154c2a6460f9d163a7a306ce8b1d49182e1bd8e748adf398473a45519cc239ea1acc3591c9d06be0d78e2a8a9338447154545835e38921c1ce111c490dd61ba856f1eb50dd619385511e890c9e2a2832706ea0e0c77845458a8a3cba193c53b064e185475b453b88d2184c7504469871e1844746438f86f6183c73b437b86f61834731437b86b2182c728435985d60dec71d42eb835e0d6471342c7854a004c1c782ea835f0d0c1638e128063003c006828500b60fac01841ab8f2606ac0d7441b978e22b2082c41b020902ae20d80aa872f14ec23442bf857e187a171c2bf1b3a0b8c2a48db286870afc1a183971b3d151e30b8546894f129c30d46858c2e186a341d02f208919f681890428cf740bc8214679a00e407233bd007203519d67e4838a8ce73e7c7db46719f423ed2336cf9f1f69198e7bb8f8c8cc33d3c7b2465f9ea23d9a32dc37f1e710bbe75582ee8caf3ab417746559d063a5a326ce811d2d192e7418e988c8b3964736400b8016391a317c00b1c89187e6ce8342857f187c15f8d768c3f35cc6c542e7a1320b9a1c0d09705cd0de684c909c8697425c84e42df85be38ba18fc2df1c59002e16f800b1c610b8618f8e1485bf187c1a5838106f20b8416f8dde8c3f0c7c70d461d863e385a173d09b05cd0ade84682b68a8f41f42a3461ba0f6151a2c1d0790b05186683b8582894f414c2534617a0a2129a2aad04f0aa9152e82685548a8741242a1438b9fb60e2a1c4cfd90711120e7eb84830a963f92241c4831fe515be7a085518a8a3caa1bfcef906fd0df677a837c86ef3bcc1bb454d9dde0dd22a2c3830a9a154477685451e0115462a88f0e8a9b153478e42ef9d7a0bba1a2cebb06890cce75c83328aa73ad419343838c2a0e0c2a98eb30ade3b0a2a9c5531da1185674e86139d121846739860f9cbe1836726860b9c6e0dee7118359858e383a1a1cdb105c50b1e2a482c706f60d646e98daf06850b1e1638e028a93366c1cbcd731b0d0b2668282c8867b340c16442e7872e0b9c19e90a685cf0b9c8574397872e152419e90a48a930b9c85644a7894e419c2a4905c894f129c83845558aaa41942a4905a8aab129c83745438a86418c2a490588a87129c836438b8716152c7f4438b89063fda1c4c3890a963f9a1c4c4831fe90e161c2854b1fc50e162418ff086ff0dfc1c285451e110e162a88f1686ff1534792437d86fa0dfc2a28f0686ff154478a437d8a9a3c8a1bbc37706fa1514782437d8aa23c4a1bbc54d1e410dd61ba83770a8a3c0a1bbc5511e210dd62a68f1e85df0bbc1ba856f1d950dd62a98ed8868b0e2c1a2856f1d910d162a98ed686670e24199856f1d8d0cce2a98ed4864f0e14193856f1d890c9e2a98ed2863f0c7c1bf82e11bb20dda18fc2c71c0d0b8e171837d06ea0d146ea42e3858e3812164c3330a860b8c19382c9063e15522cbc59700922fc2203cfcf07ea3f32093c8d511b6101c1eb4111855a056c09381108af30fbc2bc45d7854a17742eb45e5854a17942eb407d854a021403e45f795e612c45fa453d8f1214f22fac2a5014601f22f9cb030de61d2a28fc2850a3d12de15684b68a9f0ab40ac8129022107665f8862903b1111e1528446878b09e41e243bf877e2ff217fc63d0f5a0bfa004c4a900121024292854e87632fc433b8c850761029e1328c4104d1012e0258609014d139e2f582af101227ec30f44e397fa139c63484e2817f0abc05f45e789ce2ff226fc4df17f9112e2258bfa8bb7001c43645d98002220215ac2b5166914fe5538bf885730ae429f40d181a22fc22eac67517e1174e33b8bf08ba30abc30f42c180020b022e2c0030b89173e48f8bf28b9b24745f94425855a0442159c2b30849172e158870e8b93) (q (ReplayFast.packedGroup 6 0x23ac474825c91e3224c58085b691cf0b0412d48e597fa14b427048e391262fca470cfc50711237e02e85c685b7097416d86fb0f4a236a194c5950b2e0ca246ec5890ce9236e37485c08dbf169c36f48d197fa14bc272422b853208aa467cb7d0b6923360de88cb84f207f2456cbf9115a19d439184f6919322b45fc48c788160f8a462c8930e19230e27b84fc880f101c33b48c1809203521b6c36d06e2301a026c04d00a607f245fcbf10116158a45ecfad117721d47e084829173007400b846d01421c12034cab520690196032806903f9018e031806703f922de00e8017053212ea45acbf1078231e426a42e38f120b8a459c7b90f6e0972458c1ad04fd18ae5bc85b486e33d4c1b88f548c3713dc44585d886db3d547a9836d17e90dc61b88bf4870b186c1c245df8c56177c3d382f0915f053c0a9825a915b1bc458184be86170c2c5fa40f197e2361407848ab8056033a236c23108d922a61c384f509d5026e225809b08a5229e5fc86ed097d1dfe3c286f90efd229658e8b230acd228e5fe8509036e138a1c6c98713160972178c98b0c0a16aa162c38d058a0bc43e1445d81da03bc22e83aa913f171c12d489d8e2a162416e489b88c2301a28fc7150a3d201e74288071d0d0b6616c8bfa913321cc80b40c98192031c0fc48978fca2fec44ac12b05c9223e2f4827e910f118c5fd463f8c7e18f412e48838122024c34646cf82b61b3a440c4010b5921f62f0888b04b917be43e8bf88127024c2f7487f8fca000c12f487d8a7e32442dc487b845230b41124855851a07e23e3c7130e9508162e78135040a09fa3d9ca3b01a628e23c1c0cd00c6033a15fc855057d137635584dc80f307e403c81fc8eaf03b40778c068243044c09084248ceb1bc458187448c3b216c37f42d985b22fd2078c2bb068603c46cc457d8f8e26ca2a2c57d1c422fc43d98d850a8a167c01c433d867a1d5a2a3c33d0a8d101e2038674870b1e0c20383848a870cf42a14483880e120a2a6c57d0c3911a63b5854c86ef1dac1bb42c98afa0b242348ea486fb1dac1be465b8ed6196a18fc57d063d0b862be82e0835f0b242be81ae85bf15f416f4327859215f43b583268c1715f4164860a871f15f4164838e86eb0b242be876b06ea3dba43cc2c90afa151229dc57d059214ea43bc2c90afa11a474f43598afa0b241ac42eb8afa0b2417543438afa0b241a142bb8afa0b2415d437b8afa0b241bd8e7a8c8b002c3224685867a1a12253c33d094d155619e85548a970cf42a546798f0619e233bc7830ced0e2620383888717101c7e5838a90eb1e0c80148738f064012438c6290c5a0972437c12b08492176419885c82bb05640ae825a90db2fc41f9802e90d704b411446df8c461cb436f486982ca059c12d4867806e3a4a432caf915fe3022423c0e30b4213a2405c53d0b1e1e2442348079016201c13f42b386ba0acc603485d90b61cac4144851936632944da484f8e9a211e6488746907b2fc41f9803d019920ee5f882790ac520d65f9836100860cba2fbc5f717f50be617c82fd04b520be2ff89d29057053c2ad48259b5a1acc6d540f588021bc410040f381ea03cc26b481d90b61e0240dc89104fd20662c488430e89205e81987e52069203614c826886bf0b242be82eb0b3e00e21aec35d06be301a404c39905aa0d5a402c091012626c2069cbf1019e309c06945858b36161416e4803811608cc10048018aee3d1c7938f308ffb09e429780a68feb11945fd405f80be171a317c88b097d002e2be862f0ffa38840d087f500151ff618f800a8343068470647839ff210c47fd457d9b9e10046e8433d8afa2fd2164c2c90b2e0cf2203c4070f062fca3fdca3f17e11fd617082de8fe318d430085aa809f013c02680d08fdf054c3e647ed82aa1fa625184868c7318e436ac5a70da91f9e0a987ca8043014401085c68fcb2afc55e827e8fc3097416d87d88e071c0c5fc47d98c72169c16e40f19b5a03c46d547d797f22fcc44785cf042616b23e9c6350c7209723a8cbb10ea11f3e3c483498e2e0d223e6c05b0f9700ec2e34137823a04dc34f410b8216042434e411b8d46046c34e421583de0852362cbf917e609fc362888f0426173a3e4c31b0bda26c23e3cc85137117ee35585fb0d4512962528486888f180422347c596262fe23e1c2d705811f0610281e313a51efe01f85c68f7b181c21946b58d6e1ad460447bb8f0a1be43c047798ef2173a1b4c36904bd027e3c286eb061a31f43a6407f813e01fa0b5c16b02fe1a7a171c78504fd0afe3c3877a82af05c40ab869e85770afc15d82e28f6b01242ca80cc8f670cf402482c88f633d743d7cf311e8d1ea68198abf206900be068802f0199068671981a11c691d963b2874685cb2fec1728c5908a51e864f185fd13a91e7e80990268ec71d8c3a443519cba39920c3cfa306a23e920bac18702ea26d23cecb0915d91e6e4dc817713611e564498b0103490a0e141827d16120c320e3c3090606096a0ddc1c70392096a0dcc1b90376096a3c1cfcd14763f3a3bec893155d147628e8b948ef331f42e6423f8bc609720e1c1c3047e30222f8c5f10bda03323b9cdad1b5603dc07e825e8ee33e6c7d8407f80fe1722091c0e301be048c288476b9dd20c6c775414b80ba052a087c131021e1a7a3b4c3ef07b11d9e3a281330e95) (ReplayFast.packedGroup 6 0x2c045bf84be864f0c9c1ba856d146f15dc79345018a0228d627785e6945b18442b64a2b93c62142044c26301120992514c5af0b8d1d9621c8764944f0a6413143b18b1e1ab41d84a1f8bc215722e0c6fb0b81287638b8b031211286e5308a5307ad09ae148827104d5284e26e83b09423224c4d7482f93c620ba4fbc7b913ed28265e088571051281e3c4858f0e8d27f627685e693d338844f443c182620f024fdc3b313ad1ec679f8bf517e63ca42bb87b093f328fc51283d88e4f1c9c37d895083ab075426f49f78c0a02fa4fac29f0ad527a643c89e893e30ecc2f484c693df28fc51283da93db0a3c13749c98bda27224f4c59f0071279e38e827e888f178422349db91fe24e23ccc88b13611e4e3c9879904fd091e74282471d0d1c6e26e86df0b421a9e64386a68c3323cc309ca531431109608a84248b9b2ff41c3871a8a8b186423e41bf9ae206fc2a2435f837e35c41af433d8b9a0cf22b6c56d0c250b266b881bf0591198e2b68662890b15b424241af9ae206ba193cd71037e0c9a305cd71037e182a1c7cd71037e0e3a43ccd7110f114ee6b881bf0a7521de6b881bf10ed0d666b881bf06b10bae6b882ea857735c415d4039837e00e21bdc1bf1ae20dea322c1bf0c89002e0df800b1cb239ba15bc5cd056d11f62e6847c93b315b47b949d1837e39524e6c1bf1ca5272e2b68f74939328e438747f788160f5a3a1c7f70e85270e01f80308e0f2f0431888288da72fcc1f9870686eb06fc2b68d711e7e0dd2118c887055e1f920c8c125046212f43698224831b06340c884be8b372c0c3908aec8b0f166c2c3460d8c1a0cca4e0c401085526fe0cf84ea937b2c0c4b449bb90b21e8c35e49ad8b2609fa46bc89311ad26ae218844a8b9b2fec843850f211115b67b4897b1ed5113e73f856c84972fcc227813919621732123c24b048e097a4d3c973144a26d20dfce49037e392a433ce711cfa219a0a2c145028226ca4d1c3f307b1268651d8bf287bf0fcc1ef499f913240aa24ccb090931265e3078468932b0a6439c4993850e200a4c8c80304bd263e6d68dab0d861b04604498d88160f6a3a8ca570ea10f7e20583de871b09741c685d893170e541eb498997ea12ac17a834c868735c46cc882505d503c66b8834301e125367338e791299261e4238f4a930b28e42f689ae9307234c46c825c92ff024c0fc497d97f22c042dc49778f561eb412e42438732090c1ae4343904a0d0a46bca21137118e646b863892e31d5c37986a092df024c04889b292db0ecc4e089c7023525a65798cb515e121f62be887d098d195629786548a9f067c2a747318e6217024b3c401097d25960ad8163076d0fa620283e907b5258e5fe8427114523f61f388fc92c30ccc7478ea28ed706f4297826484db06c413643338ed60cca234c76b08d10d163b583448caf1dac32b42ef8ed60bba193c76b064d0dd63b5837492bf071c44f495d8e56216c3bd495b852e098a4acc0590b8d255e13b86da92ab2fc451c85950ba9254e31288331051254653c88da86a33a4c2b6857506a105de0bb89a313420812443c8870fea097a4a7c4930301253601b8e8e90ff1fd443f48b18ece22c43a546418c861904427494b89e60ae24a4c2e305d11f164d289a30b59124e24987c517e50af67a98f55057a0da24a3cc7d0e95251607180f90e3d250e0cb8180928320b441c8c0887771e1c3c583ba927f162412e493d85c61bc4174487f910e21fa031c063117d24ee04580d680ef01dc22a4939911e0ed247fc9df11fd22de3c28748846b028445b422f846a08bc60345f98bf2175a49bc231024a21ea2fbc4a30bed24d65fa835718460cfa499c29d04d124c67a984cb1ea924be37587f70f0a172a496cbf5095e01841a6492b853a215c1e6492997f612bc1f242338466022c466492796062fe2363cbf109aa31e4363476b9d620a3475742df8ed60b7c4928e2885bf0b7c72049259c6638d46238e20896312c45fd49238d721afc13f491f97e628842e7491d97e209e43c142d38c0e046a160c2d30581246e418867487cb2fec28483e48a7f2fe429f8ca70b792466319863704b9245e5fa806108160d3205fc5e10b5501964e78cb713a101360318065009a02fa48acaf519322baa250c27d04cf1284133490f87ea2fca36dc1b10db524363128828823b163c08e49098f0a1bb43a5490794a629841ed490590a61abc35348ff912215f208ec11d109d23f61f88c068cab09e413244d597e217a435584d48c9719543258e851d0e39f46298e7091f723ac576489b84f221d60de826e90e7072c406423d897e08f42df485d89da228a33ccd991ae20aea33bcf531eaa15dc4b78bf287170e2c33c4377871619da199c33306ed0c7e18f8e408ed70b7c721467990e619e2241c87320310dfe2418fa91f850df61be876b06fe3cea425c37d1e6d211e1be8f348907120c43a43899f8e0e22258c4b117e90a36146884b17e10b6e27b82da8c37036c30d47158c4a2172380c53304f2057c36d46398e2a18e236fc0e1108d1b4629787008d9f1eb42f1868e828f051c368455f8abe2fca1d1cbfb0a120e8a163c00d058d15fe46c86de858b10b4162451f8b4e147a289d033206a144c44d442b88561b3a226c57f17e502665fd8099015a113247cc53109da1392165c31b059515262a6854891e7)))) (q (q (ReplayFast.packedGroup 6 0x7160eb874680d301a4819407d838a01f2167c50509fe135a165c08b01a902ce5bf87c8811f2cec1cf8395011e1c045f88625106e0ec44b280b3084e2fea059c1b70a5612ac18384870a022fe418d8bfb0746217405480b30afa0b2c4f183b3059e1f94158839708cd27061428589076e27043a24b3d842a09fc37688b094332f044798a1896772cec2138bfa96772fec295850908e52ce620483da826f043c09b8748966f157c27b40a5812e029419f404d8116013259ac58504b92cce285803496631424096822090d71424435414d89220532145c48d05152cbe2a4859f14d92cb637384be965721642ac4b1b8a5a2c6a594c40b07ad2c9e5fc80e7020e1bb445885ac964b15f445383b29643056c12d4b1f97e6165458489830b6d1a4602e86909637057c14f889a8a6314c45fe48db96fe1ba446d85ed106604bc1d48228868b3a3c1a246ef81c21bbc270454381e2150a58cc04707e6033a4c2ccb71309198e7b086628aeb265c2ba84ba8a87152453640078a86001c1b648e391c616da490c89312412c5e15e82af1261294614e8738911b181c4ea42e785ce24e228ac9830a291e5e1d987970acd218642b872b162d16c65288b8d10c216c232bc3030cad0b9e446857c856f0adc1734b1790661c1a58acbc10c761c2a540c6010d3922a60db88a894572dfc51542c98c1a2a041644a2b8bd628aa0b7c16f02ae2142102c79b040a26e2589c9e30bba214238dc0e10e350e267d6838884db0a5c1364a8390963d2a2faca83126107460e885f48e7b278c39e4b0d82aa195255ac4f315692c1614283b6954717a45514aff8dd212fa57ec1cf077d1b4e5f982fb0da513863d187430fa90e0627684e086970d2c1c04afb8bc226c257bc1ad0b5925fe2f280cc8f2336b44918daa8f1f1e3c3c88c088b9313b44bf4207840e172257ac5eb0bfe1742575c5cd18da10fa574cc6d09c12b9e17988c695c7228413f40b18162301a56bc2bb07052b3649180ce95973d844a248e7876e239a563c391072629f2562c3b7077910fe1c3843e95872dfc4ed4ac1808e0fcc0664ab589de1d5a51acdad0de636aa37bc4ff14691b8e53c87b70dc61bdc3984a9d8f46254a543c14f153927d60a489f48c3f402430f47cd9cba39942a887cc94cf3e747d844bb9cba0e3c01b8996848713fc27784e28483090c120835c8143028425d49f781ce037c49c49d18c5227da4e6c39906a906ae0d58e328367053c0d9487fa06621fc81a439d858a0e7412d47939c661e4c71a49cb8b421dea3e1c5af0d39195e1c887c28a9f09fc1d985d087eb28941fa41d383a6004c2a74655837a19521bec65706f90bbe177837c8cb7195c32d437985de196a15bc2b706f10d2e15b834a8cc7272c33149c393963e224a2c9cb1f0d0c7e18f89d085bf0b7c4e843459d520d12476ce3f13991f8647987e089a70a3426941b38366299a1d8c3b117e114062808bfc90c7041c4a2461b8186186a380c1b10e011fc62188a868f4b0c2c476449793021fc2144c49705111c9e3d287268ea3218c3a8424b8262092a08cc40102310c7616c831c8c17054c4e144698c1611a2557c1cb15252ab60e2808503f12aae04285f494ff36b46d58a7f0ee5255e2008aa68c0b13b42c08bf8882b0e1c1f78740813b181420a4081813a0202315ca3d0c5521de0a48956886f21dc23443df85e60fcc1ef8c691319014e110805304510fd61fa843713dd2a36747860c929b2a344a6471b81c61c6a199c00508d90c461c3831085930b241994aa983960a642b54aa797f22c0444984be84db09dc136470b94a61c2a552c5fd0ba11a9e26e86a709d12a8e4f189b6954300e42a84a9f85e6136a54ec153076d183e14c81cb0e71182e30580370c1d186651286270c312a5e37986a2952b180c23549d99ebe2762549c8af0b4918f631e88f294131cac5044a8d95023a3a0ddc25b037621ba3dfc2f90f7d298e6d68dab14c61dca545c8eb11d20b6a542c5af0fcd02fe05f825c95070ac415e4a818aea39c253aca7508d129fe002892294fb22bc1324a7b890640aa139c27304dd29d62c1860e945b3ca45f98bf51e7e15dc51643c187821752539c2f317e929c66d681011b5506e614981b904dd1f3601b8e8e8cf319e407887cd1b05158618487ee852b0a542b045199d4e0d121f8d033110e40d2144c51907e20a22537c19f1145064649b819094db38f44e64a6b95de32f45754a6983721092533c11510dd06ae0d58e348fe3178c3f84a659eba2762531c2b1124529667478a5894bb0e0c01c4a5b8382071412d4207840e08023f8c7a70fe129667a38ea306663cc2223c7b9088d295e5788c9d15e925ae15289828447312411146778072399a2c1c0390add150e7a98f550cee25ac604447d8a86160c23e4a5590ca2bca527cf331e8d293645d8f311f5a3d1c524cf97148f3d744ec8f8292fb224c4be4a45a04e3e0c8098f971179290e7518332948300e47338e78810302042e447598eb22fca4a5cbf305e623f41ae832e85130a244a547b18f6227623acc33118420cba29dc53b08d10cf633d88990eb20cf24fac277037a27d23b5c2770ed528fe81982312069100e3c286ed0e910a2e1458403129516a613c85a88e17288446a8a1882ef0fcc5808b7f0e1615e42f1898302ed1b3e12e856d8c061b3a1bacbf91126) (q (ReplayFast.packedGroup 6 0x2bca366c401022a104a2dac8490b6918de146883704d111565fd84551876114227cc5a70c6e13e2299c5330ed11a461838bf48d13210c33a465792e62c52315c83d04b5187e41b87131015186e3898908881f229c20785b88c271c843ce44cb81be038426586888c1b2c0427e45fb8b3e29b22f2ce211c1a167c52e407780ee112a161cbfb0a122252160c2c30581174e5f8804301d6033a2e6c37b1485149e30483a90faa1f7c382451797ea24dc283c25f07320b5449a436586ca08ba26cc09300f10db604d825e84730af411c836c88f32fcc4498bf3160211e2255c4f716590fae12d83eb08fd12462188915193610dc5fc447f82ba237a1a8ce6510ce39fc1a844718e3226f2230ca6114a60f7222dca3b121d114e4be8bf886f703c42a68e2914da399c1bd894d0071027e389809e888f1654588874e886f2c0c576423f8dd208fa164c38f059110ae7388436885310e438984291282251a214c713087217ea1fcc431154d0fb64c086cc87cb0fe43fd43ab94a62232114c25b09b204ac114437384f206c4406403981e215347148a6d070600e43e68e5d071e00dc306436989221fb2198c0170032006c02a431994c2102c38e43139306186c12e42b38c3e40f214ac593109d0026183800885232fcc58888e28517216c37e42878b2a1d1a120c37306d107b6516861483b325cc30941638812141c293415b876e2ca20a6c63b1375044644586d68153294c0f5400980122ff2047c4dd116901965f8828715810176242866c80af2c3c31540098012109c5fd400983b2017425580a90912123414b81b717f60f9443582d5001203cc236822f00ae101423f405d8a5601742138bfa80bb023c5f8862500ba215c0ad405d90b204440478bf1106e076431284ab0e4206f45fc8b03029a20a405487b90fd60194530816300ae01745fd83bf0aca27041db84f708a5058e054847f06260f6a032c60700ca0b64494415b92e6274441b81110e4220a43db86188253145c145412187e60edc46340f386b60d8412040cb8632034a047c08f084e2fea047c08f03b2056c06581bd0c0625e415283f3106a14ac145869109562fec32b825b02c604a42438489072e0a4452980f30c6614ac42c87b9088e09e42f28b1b113603441508a9681e70f94284800915fa0b640908295079e275c07981ec852314ac1528bfb0cae058c1cb829083db2794159415b8662023c0ec80cb17f60eac348865714b612ac29583f3106a04441cb83ed055a056c2158619090e0f9400488a3024207b407988be87db14ac348865714b60edc1df4331811e032c0ec8bfb0d22195c52d84710a56056c1cb82918a560a2c1f9889b07d20a441508330875714ac1f9839512e60f62065c0cb084e2fea065c52b03b20534255842917f22c44449869107e6023c5fd865714b6253c23883ab02b604a4215856d0c06121c200832507da17341d185090012217414a888108b6118439e896303e607b406543ab97f61c845fc885d0ba614ac5fc83ab055a10ac48c840114ee2a9a2e9c471055a10ac2008983154e13dc2c685a705b9173631987b904f225fa238c52b075507ae08d81ea885307641f9852b072a25cc1ec41d997fa07642138bfa83b31c040ec8bf10a561c8431281bd106e2fcc51c8bf91622224c2ca85bb0ba61734214885d17f510a65fc88ff054e24e20eccbf30e022fc451c88370b2a18945fc8b11112607644ba84290db20a9c3e48471166e17ba1b5c46d06d608ba0cec19d0335253e4b98b14929720c4378874a848b17ac3ea4241848a0902462c97316e6278446b48878f5227c440b474d9b5a1b046d5470d8f121d22088c11117f917ee4a0874c838b27840e2444997e628e4224450b943a276a224c8c517e50446088842717f510a64ce899908510eae18386910771044638085310e1a221c5728add09560c1c5fc8b0317e220dc0a68721036e14042e685fb072225941c98487091a122408884ab060e25942438489091a06dc2e6850117f22c0c5f888370c4a0ec40a687210a1611245fd4111876e044415684010e8a16241d5825d088e11245fd45fb836e0efc5fd43ab8756186a224c1b717f22fc441b86250762023c42e8509001204b459288ff052a224c22485971295142e255830712ca121c4e8860710b22fe45818625106e0534390828500ba142c530898908fe0b6418c861b04ba0ab42e383b68a170a145fc85fb0dda1b9c1d9825d13aa222c28589fd164917ee5fc87450302165c59e89590bf511265f88625106e11243e4445397f610ac09484010be6253c3b381ad04620ecc228845305b22cca090c121121b0b5412f48b185b21152386cbf317f2224c3808bf114722b9438648878a620e54239850917f5206640c825c86630d7426b83308b7b22c42de47c997e220dc509404d88da013412f46a58d4a323434f4217906e24320fdc1df03f6024c4aa4211842e08440ef40a982be14cc243408f811e2ff204bc0a9012d1de602b80248e7b03cc07d888688b7123424484d708b608bc05b85570b59116e230845b180d07164ee83b30b26071204bc0970b850a9e1538bf88d9f22ec5248fac854f1bb42d681ad0e9d002628682a70011119e4b9873c87570b64494439f874a1b3a0b1c163164109263bc8bf2848b0924122825e872f109c37b41d781060eaa0a3c1c1028d) (ReplayFast.packedGroup 6 0x2b40aa81491c420c7c005814b1c1a053c15d8d9904c204845fe414b9d360de432582991cd2397401b89d10c9a39c40df8bc3029506fe1ef8bfc829703c46c28bf90bbe2c0c28f40ad85ee02b4170854d1c1a054c33c40ad801a0bdc4dd8379015a388474d865b0fde052c1f982851c5210ac2b081530fce36642d7885b0bf639ac1a88867089e39743d18e670e2a06fc6d687130f7614c413e83f30b5e1c5442489230d7e1e8c319867f0d022b1c35d83d907b6087c10d8341068e0ecc4bd89ab13ae2284278453193ca14c430e442b801a0bdc4dd8379015a3a6c32d87ef02960fcc2158a7d0e260aec0788e6b06a2219c6cc8d851cba1f2429b8a9e958f14bc5fe47158f46216c31289e50a621c524f2c40d07b526ee0a5800b05ee00343258e6b137602b453e49bb80220034170854d1c1a22bc33c414b85be0c7c170814b1c411fbe17b87ef13761fbc2a682df00160bdc215800d1d3602b43f3860b1c4216bc714863b0bf639ac325865b04a6219a4ddc3790a9a0b7c005800d0c9639ac0568a7c8fdf0bdc4dd82bb0fde36624ddc9e505ee003470682e105be26ec16f800b05ee00343258e6b015a29f24ddc3790cb63a6c5e080ad14fa39ac1a8886713763972215c54d05be002c0068e0d165e39ac325865b089e02b42f28e66883b09dc20e438f871e10aa4d0cdad0d8636aa45cc563134203423bcc8b90ef10946426825090ab0fcc17d83da8aeb184c5f9442b8aea10aa3e8c2fb0771020e04181de8b33100404987d110a903de07b80e915291436286859894232dfc50846d38636224c3694525860e149459c4aa58092011c3a249d9954a2ff20eac1d517f9254e5fe81bd09c5231e2d3885b0e6906b60d181ad030122260d2820489e3097437284f089d713d4295842709d518464ec8f3f0c211c961f988c6882310441f5c4ad0b31096639289528297052c7064255800221a2129ca530ab100fe12d803f07d5094612c825504a609443c389410bb517be5fc86e70bde222412e443585f614ac2434425886a1092453c0c301762c442c688a6958b0a3441882688a6b0d2c29a82b695832c0c1744ab98a5e21da555c19f12c52a962138964953b3cfc5fa865f0cc228dc42344d18a121342120c24106a90d9e1b3836491e323c45f94a9797e62fe458088e292770fcc179898c87ff05241ff492d97ea102c49647d981d224ea396c72d11d61f62540c15504cd29f6710859f14251ade1a885188ba31adc2e84a5d84ee29f24adc15d12b5296e1f2874094931a641de4273852609ca398c7b70e6127a64f4856e948725dc37f46ef8b12213a0a3c42f028d197e32f8f3f1e950e0e07883828c5b20cc2f68b7f0ddd18a6316862905b528ee5e08998942738a453649fd92322a0412e49f788622bb42138bfa93cb03c43138d8491a32ff41c388d082b714b40ad48df9372116c46f447b97e2137423d428f851e0a6c60349c197f611544e049d1836209e413449c189462fd24dec97313711f8654588c28217030c42f87e114a6042a442c5890ff90e364508885071917163c485c48a3f2a2c28f88c2936739f474949ad95662ae4604428796120a1a4cec4f7086d266646a860c925f1be4497455990be15624c4ce5d006e14ea211cb03084524b65fa82d712591c1e41b87068153216430380a88e0f1c84383497f880204543a2497d8cba194c263496597fa14242404963958a2ff24acc6ed088d1de65fa8399095e1de42ad495787320b5419f47578bd21d5a0fec1fd040213b44ab495596061624453494f963a2be44b4494d97ea3cfc15e86608d631ac452586a28ffb1bc43a743fb94720fea3b1c5950e891d5e35589e315491c4628785e68b17162c478445f962216b222ec45d08b2117c3ab41a78346069c3ea453982c21a8409c827e89e31c442e042918b1a0a42254c0e301be0b8c503874717e2164c2784163853612a40b1447f935a1d8a058c74307662bd413f40ad807a11fa022c045015a14e405842b98c0e294c42c863b0d4502d60de87fc816302d4058428185020ae2250c15309411d8e38b82e30ec5251e5fc86f11606243c2ae85bc92730bec4d1491597e62884471490f97f21bc4581820291bf26cc2be80930199236e5f8827901a1202630486070449156e404825e844722bc2ad422184460882085c607021513965fe8ae909c922d651c859516222482453c6d90e8921d613b8874811f2fc451285e1011d22560d882791005143e2878bfa911b03e4073879090df189c529846a8dbb09742d386dc863f0c7c71982df05c238346228e3482d31c640b4461997f6143c5c742078f56236a0e4c1c9040d0b26164803882430bcc09042e794720b9a1bdc9730c3106e613881b886b30d641bd447f802211fa2e6c3590b991bbe08386ee90c331a4563470b92e61c2a145c62505150e5e1cb8bfc90932c645f847fb95822fc204ec979013910fe21f8bfc8fbf2bac5fe46f78dee2ff23e6c7a310c11f2642c8a9c8487090c5fe479d81f227da302c4f50c09137e21781cf10dd12065fe848109bd052e184814a80af212402b41b5836a2aaa3b4c97913a115b64bc856c83a7003c0e943a387f20e8a290c7170a410c0602480cc812b02540148300805b0d5c016834c814324dc19880a100a91cf641b861a8e0b1bb417446fd96e62de460446d78962))) (q (ReplayFast.packedGroup 6 0xe8c51584d087bf2dfc5fd84af0de20f7c5f98775074613463f284d088e72ff45fd850916fe2fd4378874107e62fcc1fc84728eb71c043ad8bfd082a2fd20bfc3e507e60a4208ec5eb0bfa1f540bf86a480a7014c08e477593c617ac5158a1112f6296a3afc139021e1132155c505055610423adc72b17822c0c4a587610eb625a45358a7714f223ac31e8a42847718ec59541a78476148a034c069108e0c140d34465a06640d43d4846514fd0b465f98bf907da224c5bf8a21160213dc168888883ef29dc0fb469380d2211c60445278a4e11a22f1c31b0eb1149e19e801d14c5007e74382371d09007600f801d0579120606f80e110590cf607c810710590cb600b8019057902661d98098823b2ff40de811c834f40cc81a8069102e2aec35a419d91c2066e83a833c8307224446f411d830604720c2c83117821eb42f182ff0a4e1af20c1c69317e1047641886f116061d7a088c30b0b4502ae21884808133178c4bc885080a7072c14b8ab900a5025e3df819e80a72fe402987a317f620cc39086f1158219d408e88dd0fbe069c2f68b7f074a1f543f1895080a7014c5fd81cb01562fe45808097084e1eb43d5898308621dd452b409792ca1912029cbf30156072c5fd812d0a1216bc5fa84af05e62fe45bf811102920a5c3e3819b00a606140c18099012e0cb2029c053033904463d687ab10661c8458186f10cea23744a586d909ee0442435cbc106f516f65fc872116061bc448785bc815720cc5fd886b17f1012e055804a90d70a5c4354925954222e2308c6111f051f1e0e587c6903339c440c47c7852e09ba3afc75f0f8d23c633b86ba8c3b299430e486b96fe17b437883a9036e21aa476ca830c991fe679887f891771c941dc48198cee22ea32ec6771541069e37888ed0bda2dfc32e83a9034e23fc05881b710d51b6636c881891db2b0c2f68b7f034d1ade73286b691c70c1c2ba47f98bf61fe2168cbf916fe260416884f715fd09165378bfc82eb05d4122436b817a030c1b547978d0238846cc8bf11b06209443c87968ae31e242b848019ce200dc53a46dd8dba404a326cacb1002193245dce79117300dc4b0484d9cba1c523e7c5930f9d212e4b9849c89ff141427f8c06852b2c4448482e3052a09fa165cbf101d20b2a113c29d10ae089a06acbf10ac6035445c804911c519ae4c188f08bdf3cc42f7445f88be2fe22e1c0930cd622e2131c52f04c5027e418809e894b057c25245539e66154a228cbfb0b8631b422842d390b20b4a274c62509d1211e8198abb206920b64988bf30aee2fd215ec2bd17e9190617186408b07167c56b85828ff3193479f8f46869f25bc0d283b2867f0cfc62f834e8fdf055413b826e8f932fc431286c68f4f0a3441882648f2f167c33b478f85a2131a2bac30b05e615d2078c0f114da23b4492838284c70a7c131477d83e207d4066472585e62fd238acaa1006e258236ec8bb0ae63eb22a0cd99104a21e2136c14904d911565fd84a308a91346588877c85230a445f9436f93c21e3c3cb41cf839e13421b5c871106e15021b2c36506de11b21b2c36506d516462c882e289d714240db84ea8db70e0c2c146bb9ce200dc35bce7906890aee15d8a6d11da249456b46b396fe13dc5534681829629f22a1ce0d0b3e150a33cc58d09ed197e2cf86768c8b224c5bf8985139105663228158836b15442ef864b10ce06d20d7c14b035d19367b189448c3b3d8c4e146019096197a2fdc84b1e9917e6423865e8bdf211c7a6431f863e39a22f2c31f1cd5002e18f800a85bf0b7c73445df85be39aa2a8c2df00150d7e1af85508adf0d7c2b7454986be399a078c0f10a911536078854c85770aec2a4417787de05da130c0e704c10e361c6825c8b6b02ec4aa455b8ab62fd212cc7ab04b115865248bfc8a7f17bc29f408f8c6a023a1acc9190db90b261ac82c88a631c4c426882d10511096179872482a3054421243fb87f62fca28fc9790bf113c62d7829d01ca1a82215cb07175228bc2da43d58c021ee4347409d8f4e02721a3c9df114212e217bc6b301ad0bbe38982e30ff9098617186eb0e9d05663258158843f09f454041b58a320bba0acc6b705dd052e15d854c8243057436d40ad82962fd409080ad17f904567388037136502b617982e105be02b41ef852f1b320ee415d8b2f068e39ac32d844f1cce09e40a685e5029e045426f8bfa829b056436d4121836a052c10f8bf502960b8416f80ad04f209845fa814b05c20b7c00580ad024205340da41219cba39a4325865b17fa0b7c72e8e6906a209e45fa81bd05320482130ce7108560a640d880370cb63a4c73e8e6b02422ff210fcd9905762cbc17082df1cd60d1c32d886706a2053472e41218a5e15ac090815914f905365e0814c837f1fe43ab41b582960b8416f8bf5015a3a6c1bc8347165e0aec6cc821f17ea0bcc15d8d9914fa06fc0ac82bb1b320dcc1ea81b504b624b45fd414b97ea0bcc5fa80ad0296153416f800b04c20bdc53e8e6b0c96196c43383511cba38345fe84f10f4620c431d8a0889e314bc1dc814f022a137c5fd442b9ce2002c01b864c878b1824359886e868f002c735864a85ef2ff43688e0c84c3052c2a682df0016383474d83790c9639ac53e814904d9052e5fe8bf502960aec6cc8e0d04fa2aa210fc2990789052e15d8d991c1a) (q (ReplayFast.packedGroup 6 0x28fc21e83190059171645080348b830a3413286370e320a74201871b13cd132e35684cb0b89162e0fa8e788abb272c1d941f189ca2fea09ac13503e1146e20081d2827714bc09d8bf317f22fc432287df17f504ee297813a87f71ccc46c8aec82772fd45f88bf30b9228e45fc889317f6146c09d8bf307f6157418588d50b4915765fd813b07f62fc45fc85c90b160e4c1c887be8a3710c428d885d0aca2bea1fdcbfb17e22fe409d855d0b9240245f98a3911263de401b8b011b06153472e88a705be3c9c1fd86250cae113c7dc865b0f2e216c38d888f072a3e3c44385c11ce21aec73c85f9090a175443b813a8bab1eb454685d5208e109c42e87628bab407c2ea488f97e21574312885b0e362fcc3cb88d90b922fec2848bf91472224c58086e1154e06944ed86e707491e5e5f8844917f117265fd87de8b8328e44498aa30afe1cac3b488d3130622cc37182770b820b9c2e4871e8b172fcc4498b0109ca13b40d2858b08a5068e0d18af68bd3278c2f445a58fee2a1c2d24763834a0b9a2eacf270ff215cc0ce44478f0a1bb438984468b9f1e144ac45c9880217222d2c2770b49157609d8bf317f22fc4580855d02a62fec4498a3904ee218427284ed0fbe0ef4218819f12ce1ce40e48093135e32dc4d8458b97e628e44498b010e52173c1d98213111e26ba2aec41d0275146e5f98a3914ee29e412e89830b150fee5f888251b32360c73281a10f2d0d0e529871c827714bc5f8834317f62fe45f98b110b2a17544498a3907f616ec310851b0aba1b9c3b187490c8604ec20183b3135e131c276839509c917565fd87de86872fe45f88343106e17521a1cf271b06153472e88a705be383407883510cb62fe45f98b1117e2165474d85190bf224c47bc8a3908f217542428f3f1f723e3c2b9866d06862fc45fc8bfb0baa109c1de8393072221a420f4343a08e25141a184d5124a3cc47a385130e2e24b24a2cbf1053218da498cbfb0fbd24b65328403105917565f88bf30b2a2c441fd8a390baa287c5f88bf31472224c58885950baa1d8c2f086e7163d17a62f489ae82b70c1c0ad426387220e4c0ae8262924b39746c18e0d01e239942cf871484f70d8419f427184e209ea487cbf512ae097a283c50717e923ee72e8e0d038223b2143cbf10c4a0a1c3e448ed806e2582467c6270e150fee5f988d307f522b672e88ac87ff09dc1ff48ad95421eaa453c2df07bd22662d7878090a70dac0fc4841837a1f7a24dc40b093519362fe846a865b10141ed415b82ca059c0ad41ed83da0dfa143c31913dd09ee13d835c848f1c5c4208787050d0076565864d003a0cb412389608db7388436d47ad9b061eb45f845419b0615045f84847825e2022422ca1d103f27c413f481597fa0efc51383930fc70e4443447c7910e06723dfc27715251eb66cc882513d11eae01b83448db738342cf86da8f470a8c26b42e787660b9a3b3c4f50a120e1c4df47618b3e24923adcb030e2e2bca36ed01f0d051b662a68a7c8a531794433405380a62ff2286c4090a521432367cbf91192222c4a344fd9612260c27e46c5933e15d682385748c7b2ea431e4699865a1b3a342c8530bb50c16182827e8cfb411c2a5464b91e615743254555a07e15522d5cbf916fe224c2d5462f97f229dc31746798aaa159a0cdd009033519ce804879e8b57232433c88ac8acf0e8c2d5455192e630242b38b850755144e7c7839f0ee223841c58f830aa103ee1f880fb0a25192e3e98b348c7b288c42288ce8aa340247c7901f1f2e1344470899f0d0618f42a8405380a602d231ed01f2082409c36e405380a62fe22dac36f056d15461ee85508b570dbc1a542f18c7a0bc447941af9f2e120452341a1857606840d7419d8cda1dc4203819c8aeb0f7481f85518696152c1b74545a02615121bfcfad06fd120e241867c8a93226433e4545913240b2268cf9d1f65129e7cd867288e73e6c7d943df8aa2192a005c00b0c950f7683a8684874741d4253436fa0ea15121b5c0930b550d9e1f2853714060f72177c83105dd003e0078a6886cb27741b74261820e0982061c0c30b6909661b383648217216c12c40bb817602f4085435f86d62fc20e0c1f506bd05460e08150873f23b45fa41f581e215220d7c1af14d9014e02986d117f907c60d286c4830b1214338411d8c0e1a92029cbfd0a5e2dfc5fd87211236012458186f117fa1424029811d086229dc53c863f039606142f383bd0db20f2c3be411d8e02014c5e089730eb62dfc3908b0310621bc447d8437140223a44bb81750b79014e380872112362c0c4a581f100a629dc53c839f021a1d84535405383e22dfc380872112362c0c3788437021a07d43808bfd160620c437887210ece2fd45fd84af0eb607c41ef81cb00a62dfc5fd86f107f215941d1405397e60fcc2ba805316fe04741ed41f592ee222c25f41f197f62ff4284872112362c0c378847307221e8c2188a7714f213445f9856d073e1b6414286990bce07c40fa830e8f4711cc4bd8bfb17fa014c3ad8b7f17ea12bc3908b0310621bc43b383df07461e8c40a881f17e60bcc1f9883107b629840b085bc8f472fd45fe8b0310621bc4390876717f612bc3ad847312f60e8c5f982f307e60f7c0298b7f023a0f6a268ca7914ee1bc441888a7073d04764188a61023a16f21d1cb7f0de2) (ReplayFast.packedGroup 6 0x13b4030819d208e109c251815b072e179c243850509ae0c8401881b881033a6c05381bd0a32388419683830186411c21384a302b60e5c24380890f4611ba030c1bd17ea0bcc20582ab00c20a7c0ae83550ad60c5413885c7033e090a02cc13b17f601645fc851701422ff45f88bc117522ec465a8a0b037a1c5c02a8081102a411c2b98f8f00b22f0474d8d830a9a397416f813b17f62ff428b80a70db20d4428c8f3f1ef2388402a8e0d070639942cf8aa111da0e7c3b88bf50aee056433084850cda06f450b82f308160cc45fc87b11f063e5c1c4838b0a2e2fd480f8bfb076228fc0cd4081960625cc51288c5048e165445a840305da207c1d981e3097101560de8bf505e60a243b587390c16053c14982a3076e2b9c27283e709de0d7447e857b126a125416b82d514ba020402a845903521302061cf8f0cda144c2cf884c814f06f4053408fa03e40548139041056619e202cc13b17ea0bcc2058bf10a2e27bc0b9871717fa06f45fc8bfb011e1fdc54f832d13160e4402c84270946056c243841f0642202c50e803113b606e427682cf0bcd01665fe8bf502760bcc28b808f0fee0e4c205898b153e2fc44f78bfb02e61c5c5fc80591e52224c0fb831715460d542d7805b033e0edc156885d16061c5c2ca840311fe0b9c2c082950bc2190c4c1873680b3411c0478fb91b06153472e82df02e6150c1a88e650b3e38345fe81bd114e145c2b98f8f02762fd42bb8f3f1ef22fec32d8661090a19b40ea813b17ea0bcc2058bf10a2e27bc0478bfd1316411c0ec8fb917f60cc46c1854d1cba0b7c0b9854306a239945fc859f0ae615dc79f8f790c3e28fc0ce8bf1051604ec5fa82f30816145c4f78bfd1316187c581873d103e0ecc41b80a10ed21fdc5fd84af122e030c02c82d909ee0d1c01a84230d16292c52f87db163a094437e41d98ae63e3c7bc8f3f02762fd42bb8d830a9a397416f81730a860d44453865b0cc212143368fb91cca2fe4581859f0e2e38345f88bfd037a145c27083ff1d36388428c83830e2a144a0eace9b014e14647108513070621320cecf8f0a9a3974453865b0cc21214706901f1c420e0c4568987159640240ce408f97f22fc45fe81bd02e604ec5fd833117ea102c17985731f1e3de479f85771b06150c2a68e5d05be028402b851713de075474d81590cc2121433680a71cca167c7068e2107061c541a88519073e1dc44b98bf10a2e27bc38b85731f1e2fd40508f7917fa407c5fd808f10be189c1d881d9119e13b451f87b11f063e5c1c4838b0cf640244cf903f0ace152c823842715b21c443bf83b30755029e5fa82f308160aac03080a704c60d5427284ef04e107564b98b030e2e1da442b86310c3e1c1c41b873d09c21edc40f8b7311e628641dd86ef071905ce09d8bfd05122fd4179840b17f6145c4fa8277037a0284103813b17f62ff428b8bf505e608ac2058bf113de0a2430581bd17f202840b98b030e2e25cc3b488570c621c1c41b87b711e6166c4ce8a6b0b1222742ce875d0e9e1bb454889da82e71ce43b58293054605f40b9814f076e139457384ef07ce23f42bd835d098224d4220843d05ae0752103c7f7040e2a7c1968391072610bc0a78a5d0e561bdc13988570ad6003c2bd82a3025e23f41ae849506aa24d42d784430f021e3426042178e421da443588590f6e085a28bc52f17f9138641b880b0c36276a24fc7170dda1dfc3c2829d0e722b021fac7170dda1dfc3c28a5115810166581872117e220dc5fe8bfb02760e441c9815d0186097415686e7076e0be43a280590b2e171a061c2850186146c1db437b83620972186c4270d750b061d98b7f11fe25f405842078c160edc3fb40a197fa14bc05040a390fe037c44340a197fa028c0e58bf50e2e2fe414c8bfb0a1204ec5f889950142102c1798005040e0fd431b880b1089081e4b9898a8147028c5fa40bf874a21c405f40f196062dfc18640a381462fec09d8bfd08160bcc28481b709c1028e5fc82c101461c4c205813b05e62fc441b8bfd17f6142430f829903960fd45818a1d088a10c407886ad16fe081c1d2830c81e32fec5fe8bf10582028c30f81cb02760bcc20583f5106e28742228427208e40242188d830a9a383407885df10ce0f7c2cf8e21070623c41be8e710cee39e42b985091ef2407c72e8037126e08d436d8a8d0c02121424d837b17823ee44c58f8f0f8d111642e856513b50da639e89da858314bc5fe422b884e0da2051c40b02760bcc5fd8bfd0e46142414481b70c160a6443a83eb0142053c1988517076e127c57383e7045e21ec115844501460b043df47238a5e2ff2285c61f106e1c4c2e782e689c324dc3bc44cb8322097a254c8ff09c10c362f6830d140e0ed2196c2f307ce0cb224dc39f1e7d0ec65f8858f07621684265863701ca0d521ffc717160604ec1798bf1153e102c24d829f07fe27bc31b84a90a150dee1798b030e2e17dc1988506811f2fc447f8717144a1e741718ac10dda1b9c047837a8d5b210c3564517846a145a2c8c7870f1616420d0c1a10db11aee17a836888f72fc481990350f52205c55e858f08f51ab639188dc8cd715cc45e42618b2a210c584871704c1144e7988f4714ca144a1c6c4f7071917566c18bf11b3220942b741b18df612da09dc1b102762ff22e4c66b17e500b65fa9033102e))))) (q (q (q (ReplayFast.packedGroup 6 0xfc09d8bf505e6189c1eb8a610f7a16845fe8625037a2fec27284ed201227e47c78fb91d362c0c38b8f3f0ae63de42bb809d17f600c45f8803f0c4a40243138fb90ae62fd41768f8f1ef23cfc09d85771d36360c2a688251b3206842ef8e5d02b2198402e840706a2146442f82f307ae29843de85a117fa06f427284ed0c42188c27b8c8b16061c5c303901f074a052437d86e71e5212dc10184bf130e266c565877111c2267c341820706960dbc12887a90fba153a04ec88711fe1e744ed82e30dda0c5c174403f96062fc438b803110be2ff438d8143072a00fc5bf809d108606fc47f82e30ffa162416d84f71116085a01fc03f1d3606c47dc803117e2050c7c7885f0e363cfc2b98f7905da04ec5fa85771b0615344128d990342177c80f8e5d06a2056428c866100ba030c5f88bfd072a00c442f871b02762fd417982ed064d030e40b80c317fa050c01f81bd04ee2182061c8fb073e1dc4470838b0cf6081c1a5836f04a240244cf403f97fa050c1ca8bf10062217c38d8837007e17b45bf86f1095100fe5f8803110be1c6c09d8bf505e60bb41438817036220dc3b48bfd037a3ee40a18f8f072a0e441c986070d622c0c38b859f1e7e15cc5fd81d309ee0c8415a84ed16e632a45bc803f01ba030c5718312807f3ca41278f79027615dc6c1854d17e200c44128d990342177c72e835107be196c330805d17fa407c5fd9009080e19ec103834b06de09444cf88e10ee22b2c4c3803f1c4215040a3424f8e7a0ecc13f83471142298452f89d313de10e438889b70e8e17cc0cf80930ca6165c0fc8735049e28a2190cb030e2e23fc10b82e304fe222c19041478cba1eaa01fc147007d074e5f8883717fa06f41ca803110be1c6c30386b116061c5c09d8bf505e60bb45fd82850b4e162427c83b7081a241452f897f03a627bc3dd835f13b6024c2768b7316f207e413b8764856b22cc1bd4217881e15f20d8cbfd02860e540188bf107220e4c42f871b0c0e1ac4581871702762fd417982ed17f60d0c437806104a60f3c0de86af0b5e0d541b181b11782085a0d8ca5d03622dcc5bc86fd08722c744a782b5151e0ba20d8c061144a2c0c21588ff13b6154417189ad163a0ad20a1cbf10062217c38d8b030e2e3cfc09d8bf50ae63de4176857717fa2fec05d8fb90286205c1c68bf10062217c38d8bf505da02ec0a188171f723cfc09d85731ef215dc6c1854d104a36640d085df07be2ff480f8bfb1f1e0cfc4ba89790e2e181c74d856914c213e41d284f7116606c219fc1bd09ca402427681491e520de4330805d080e19ec103834b06de09444cf88e10ee22b2c4c3851906a23974393833e871b06f427290091f1e13b447f82e304fe1bb4174862f06423a6c18b809d1086221416d43218dda2c0c3b488370dc624fc3a743179b0615345f88031104a36640d085df1cba0d4480f81590a32198402e84070cf6081c1a5836f04a2267c470877115960e7c4c380811e5221e4061826d1c4105264bc8b030afe224c25583a4828704ec1798bf10d8e0c6419040bb97e200c442f871b0c0e1ac4581871705da2ff45fd8a2512e60d0c43780bb00c206f435784e5062e13b421588ff13b626b417186f90dda172c174814302922c741fa405b8e4e17b416d83a500b50cfe42f83a50b4e10342b4432781ce03e418c89ef103d0c8622d83e0862f1da427b84e509da276c371825d10fa222c4f0886503490c564c38acb0ee20ddc33d820706960dbc128899f11c20e247dc8f971782291c74d8a58861b3e5c33d83890d890b3e3418574848f091c565877111c20e2c5278a471f2e22f4167414982920bb420e8bfc859f29ec3418207059e0d2a180ca4705250bb62978bfc8567101c47082b285cf267c12842d794f61a0c10382b7059f0dbc339827081033974040402da06610ec01642b3933e152413182510b690aae33d8771040e23841a582a3933e0a7e128836e85273e5c26888e1133e1b74103834b06de09c4335879e84e712b414d850c801f00540a7800e84e3410433e4263a07e0e8a128d03f0cf9091e79985fa8457411c23e4207a08e0f720fad0470a8d076624284a683ab198c33641b98cc619c20d4c1f5089d067633b844e83370c045f84199853a066444c4173864e2fd2040c0810ec1025e217809682b706dc3b340e58a5a0c32061c837088d01865d88060814f0cfc5fa40a1960e18f2040c1a10cbd018659185b0806301840188bfd17f606f43ef40618a5e2ff202aca790df61cc2018cbf917fa145c5fa840b02760bcc02c8bf113de00c402a88430e2e03c202cc9731315015609d8bfb17fa145c02a80a100622fc428b813b17ea2ff402c840b05e627bc4c58bf917e220cc2f68b7f0c5a016c4ed86290781016e5bf879880b300c405087cd17e100c65fc851702762fd45fe8bfb17e2102c17980590062016409d8bf505e6145c5fe81bd0b4900c638b8b03006228e42ca8403037a1fdc54f8393062e0d5402d819f17f22fc4030880b01ca18da030cbf9088a2fc2018cd830a9a397416f854306a239947068fb902762fd417988a70ae615dc79f8f7917fa2fec794865b0cc212140408f291b06153472e82df0a860d44732859f1f7204ec5fa82f308162fec1988bf90ae615dc79f8f7917fa2fc430f8a3f037a1fdc54f89ef13160cb41c8839309c2) (ReplayFast.packedGroup 6 0x2247dc8f3f02762fd42bb8d830a9a2fc401888251b3206842ef803910ce0f7c02d809d0c8a3ca432d86610ae63de45fe901f1d3614bc28c8f8f130e0174565877111c20e2c0df82971c4215040e08683040e0d2c1b782710b3e206480487af14ca29120e0d009133d06fe29781cb0e7106e602d803117e21ab4581871710861bc43a587870f1606e442d86250ada13dc0df85fd0d56139c3e4871d0d6228f40db41bf90862dfc2de41b982762fd42bb8bf100b602743228f291e7e360c2a68031104a36640d085df0072219c2cf8e0d05d623c44c3857307be196c3308f79159606e45fe80891f72407c74d852f10323e3c3d78771148e23841c59009052506de52f8c088113016c5f8810b02762ff401c8bf517e2016c04e8645006225cc5bf8a250f3a17b41d081b12012072c3c9852f0c4e3cfc2bb8d830a9a20946cc81a10bbe219c1ef8f290cb619842b98f791ce2407c74d87390a320a7414b89870e3638845658887100e3e3c2a081b914822064044410b978215b4085886a81130c5404441b196061c5c49e41a98a5e0c4204ecbfd03962fec284852f087d016e5fe852f00b604ec5fa82f3007239c46c18bf1006220946cc81a11cba1cfc2a685df10ce00dc1a283df06fa2a7479f8bfd036e2fec284843f0ae63de4804809d0c4a216c38d8bf9203e21dc4f48a8d073e06140d480391ce2360c5f88031104a36640d08e5d0e7e15342ef8867006e0d141ef837d153a2ff40db8bfb0a1210fc2b98f791e7e016c04e887713d22a341cf818517ea04ec2bb90090c4a216c38d8bf9203e2f045128973110e3e3c04441a99f72101c7c7877111c2267c341820706960dbc1288287102d016e5fa80391ce2360c5f88031104a36640d08e5d0e7e15342ef8867006e0d141ef837d153a3cfc5fe81b717f6142421f85731ef238342ea8a8d073e06145f88031013a189442d871b17fa00e40db8bfb0a1210fc5fc80371ce2360c4128d990342397439f8e0d0baa2a3409d82f30aee15cc804854d0bbe219c1a2901f050e205c02d8f790c4a2f047c7808880b73ee402d409d97fa14bc5fe8039036e2fec284843f0ae63de48048d830a9a2fc401888251b3206842ef886707be39c472e873f006e0d141be8e9b12c218045fc901f02762fd479f8577073e06140d4826d13d2265c5278a4714ce0ddc0d88277036e142421f85731ef240243138a2512e61ce420e829d029e054c38d886112c6221c37084310cf6276c1038795069628b41b78617013906a66c1854d17e200c44128d990342177c01c886707be39c472e873f006e0d141be8e9b12c218045fe81b717f6142421f85731ef23cfc1cf818502762fd42bb901f1c1a167c1758801149e291c0d88d830a9a2fc401888251b3206842ef803910ce0f7c7388e5d0e7e00dc1a2837d1d3625843008bfd036e2fec284843f0ae63de41cf81852012299c1bb8bf91606407c3138a250d8e06a433d820706960dbc128899f07123e3c7cb41b19f723e3c12341a994a62fc43139033206a11ec55e8c790b8105264f089dd114a2952061cb03010102ee7bc8300813b0e2417340898ae61c2c79487f91e7e1dc43d78377148e0c32040c2e30e0a09fa01fc99f1f2e094445e81f50f3e0d2c81d822a80732ff45fd82ed10822fe41768bf5007e2fec5fe842702761aec5f88b030072210c37881bf082500e65f8803105da2fec05d8bfd007e109c5fa813b0d763cfc2cf85731f1e06f41218f791b0615344128d990342177c70681a905d63ee4251857707be407c72e81c10f560df454e805d0072189474d832d01020e7c3b888e1071602240de82f5084e057c252809d03610226710838f149e291c7cb88bd14f61a0c04783850c2a28b4044816502ce0edc38b88931472109c0de88e507021d040a485e90c0a23fc3204089865a10d404483230a4a135a01cc2ed17f602ec5fe803f084e2fd409d86bb17e215cc7bc8f8f0062360c2a688251b3206842ef8e0d03520f7c2cf8e5d03821eac1be8a9d00ba3cfc0618e2100720e7c3b88fb911c20e2c42f871b0aee407c10b82ed17ea00fc5fd8bfd084e04ec35d871717e200c442f80bb0e3606f458182f50ed21cf414383b304fe093c1ca81d311fe13dc27682b50e221712127cbf10ed21c5c303813b070215a447f8a6112ea13e40a142179d360e3c5278a471f2e22f453d8683011e0e1430a8a2d0b2a28e426a881704c614d41b78555207640243cf41bf8b1e16244218727143a0e9416041b184d6135a0a1c4f70569030e5fe80bb17f600fc21381bd048604ec1768bf505ea1294244809d0012057c135848d065a301a05dcbfb17fa02ec176884081772fe41768bfb17ea00fc5fe842702761aec581897317e200c431382530b5e217c38d8a530c0e0bd425180bb0e2e0e4c1c883cf10d2107c1a6890905b227ea01fcbfb17fa00fc1768840813b0a84282840907d500fe01f8bf880b7101c7c782aa807f0bb45fe8bf10e2e2c0c01f8625037a016c1c98391072a297404e8b7f0de206fc47f8948813b15cc5fa82ed007e3e3c7bc8d830a9a2fc401888251b3206842ef862517fa06f402d83910726297470681a907be3a6c28c837d153a01743138fb90b3e3cfc09d8577203e23ec12384bb12b6388202dcbf1007e188c310813b17ea0bcc17689f900b600c45f8885f05da)) (q (ReplayFast.packedGroup 6 0x181c584801f17ea2fe439386f10eea224c5bf817708fe16b41ed8a61042904f60e68b7f17f104365fd884117f903c65fd8bf317ea04345fe842707e61c5c17a81cb0a120ba44b984e307260e4443487a717f219d407880490ef904364208bfc803f2fd45fd82fb003e2c243e788d517fa072c20a802d076602644c182ad0dca0fe42b28963093a32944808413051a1e9c01188de803f2ff45f983f305f60c2c5fa871717f22c0c378801f17f21bc45fd8bfd0a12072c5fa8bf30aee0bec7c780531c1a0b8453e87170b3e388447588e9141a2804176810d17fa21045fd410d9ef2089c2b98b7f1b0a085c418813d12ee05d406c8a790d9d007e7dc841505ea268c26d83db072a366401c8a6116fe18bc6c2801f1062252c48d856d10b6043427b825d12ee16f41e3875302ad007e80485731f1e3de47948bf3015a014c70682e114fa3884294859f15ae23c42fc805d080e39c40db8bf9203e2fec74d801f0ff20a4c3b8813b11c211a44cf8465059d0bee17d8b090f9e2fec5fe850903962fd45fc86f105fe00b444983f906ea073404c85ad077a13dc3ba889716090bfe4208bfa85f72ff45fd850903960bfc0168bf317ea0bcc1f982fb0e2e2fe458186f106020bfc5fc8b0317fa2fec28481cb0de215cc7bc8bf517e615dc1f982fb1f1e014c70682e114fa1c5c2cf8e21044e361410b883117822a94248877d09c50c0649d874107b60e5453080391b0a0c04418894b10b62a94182843104ca12442de875d1046055a182c77d09c50c067bc8f8f0ae62fcc0298e0d05c229f4710859f0aee085e79f8f2917e602b4294838311e217e402e9009203e2fec7388e9b10321fe43b883770f5e291c7cb8389133e1a0c103834b06de09441389033206a1e7c3fa846306fe1dcc30a8217145907b68048bf91e52407c5fd8e711e7e1ebc5238f970712267c341820706960dbc128827108ca1e7c23481ec85ff2fec5fe884085f72fd45fd82fb17f62ff40e58509084e0bb44ec84e309da073217dcbfd0396142421384150aca0e9c17a8b090f9e026424e8a5b07260e4443487a70b550bd65fd84270a12072c18383e9094609cc38b8bf310aa24e42718393072221a45fc87a7086a09d458186f109ae2a9405b845505860d0444f427584ea27b2176cbfb084e14240e5871717e60fcc4ec83bf09c60e4c1c8886917f21e9c58186f1044e2a943be42eb868a0c52174c1cb07790b9e4b98b7f05ae29aa078c7170cea19bc07842d78766280c1da89bd0bd6206a168c04902d70ecc46f415782d6055c3ea422792e62dfc3788843044d0b1e6cc8e71148e149c30842c588ba0b92160c5d30f06141a159c6b506090aae24b8a8a824b2fec1728455024a2432150c0690c9a205a14fc0930cce066a14bcb0b0f161d22148c85f0fe61062113ca250a7a276a0a7ce0d0b0504f65fc8b0316fe1bc4317863f10622f0447588f312ee0bfc09e86ff0c120ea41134087858a011c13e83fd029e054c457839d010e0b1c1e280d680673e8c7d2803313d627cc4978ab307862872143c7170efe09e449942778f12272a136c6f107da18e435941cd96121f3c0e6426b880e3de41cf8a4f148e0a4a132c4310a422fe200fc01f12c1076642f877f0ab906be37588b6830f3de43fc818703b20aca0c3cf790ff21ebc7bc877108e606bc0c3426397e623545108bf905220b420d8cad70361094e3b984571469093e5fe81cb13b1090e5f98b0111aa2dfc5f98a21112604d2115c05d062902263d7849b0ee2022210bc46906e636620e9c5930e190736510884a83832dfc510889308cd02761c7809c837f06f413241b78d023884706859f15ae2902005c31f001506c632e88b880af2ea402b41a191c205ca047cfb9130e2b2c3b888e1071629342418207056e4024047417387160b5a0afc6ab0c9904ee2a98610811f151414f403996fe23fc0b94031948e19ec3b8803e805b2dfc5fc4009805a2ff4295800917f62ff401684270a1222a2004cbfb17fa00e4284802d084e072c29685e709da0ef41ca8f791b0615345f88031104a36640d085df10ce39c41ef901f02760bec1c983911f1e21a42b98bf51e7e15dc35d87e91c1a2fe480484930b3e1c5c175858b11fe23c41be8a9d00ba05cc72e8037001227a47108a8d0a760e7c5278771148e0ddc7cb8389133e1a0c0478bfd005a14b45fd842702762fd435d8e0d006236646c180390b3e2fc40e583bd072a2fe428485e709da23fc0b98e5d006e39c441280091c4214ec79f815e811f18541bf808f070a3ee451284770c4e2fc4363871b010105ce38b88430de206c434480f1158217f43558757147a28cc32481cd0f16139c0db846a82bf28b40b9850b1d350026004815f084106e642d89770d79027645e85530c223e5a044c8e1133e1a0c103834b06de09441388a3f0d321e7a016c02d17f100fe7dc88e11f1e00fa02dc1cb052e2cc2016cbf1006206fc42d86250e362ff429781cb013a04ec5fa82f317f6016c01688170aca0c9a02dc09d0ae63cfc09d8bf50aee360c2a68bf1006220946cc81a10bbe00e443383df00b61914794865b0cc23de45fe80890a5e3e3c02e8fb9203e4024203867b040e0d2c1b78251133e23843b88acb130e360c2a68bf1006220946cc81a10bbe00e44338bfd0a5e06e42cf88f110f221dc71041bf8372) (q (ReplayFast.packedGroup 6 0xe7c79f40ab9c42053a054c2a9082102861bf8172813f0e247c78f96813319ec4cf8039840e094401c40618cf61dc410388e100a70a8c016403986de00b61a58537056d0096527813b146e291a00fc01f0a5e2ff200fc02517fa018401680390ada2fd45fc8b011126007c3ca8703086213dc1618b04803f2fe45fe8061070e007c1c8827d072600e4012865717f600b42b688af072a2fd4015837508021ba426f81c700a62fd45fe8061003e0e4413e83930072009432b8bfb115e0dd420084df038e0fa40e5826f053609d4530809917f614242518427090e179c26680b7058627041db83410f9502660128bfd00c20e1c5fc889317f600b401c801f072209f41c98aaf0ada22bc1ca809906ea100437484df13060edc306828500761f2c413831311be16bc4e2869c80a705dc1ed402b91261cac53c8a7709ee260c48c83590b0e0b42012c01f04fa2fcc1f98bfd00c20e1c02385f117ea2fec072803905e600b41c88393155e15b445783950132014c3958bf900560f6c012809f01ce03841ed8bf917e62fec28488af086232f427b82850b4e0ee40dd81950256225c258844b11020cd42f1409f97f2014c00f827d17ea2ff401c809900c20e541c38393072222bc55781cb04ea2fec284802d17e60fcc02380e50be200ac17983db065a009408380e714c209bc14d80650f06189404f8097067613c43ac86650165027e5fc82f30bce0a242778b0311920bbc603831b092a0ca2012ca6117f62fcc28481cb0e56027c07185a109d2212435f86a5004a20240978570813f2fcc1798bfb0766237c18d8891065e09fc19d8339066a0abc04b8077073100ae5fc8bf305e615b439583cf178218ec043809f0562042c424878300ca0e6453c835511e600ac53584b10ab5027e31d8bc107660ed44d388df1402212444889271186248c46340878b421c6c043873480c32fec5fc8bf500c21d041f98bf301421dd45bf8a5b17fa072c0548975196e159404f8a1107f20a1411f40a997f22dfc5fa80610e820fcc5f98bfd05d210c41fc87950dd205da03fc05d05d501864b980390cae2fe45fd80a117fa00b401c8bc101321cac5fa801f04fa2fcc1f9804705e6109407285f107c6018403f82e902a61f2c218833b00ca10dc3ac8783140202ca030cbf305e60f8c5308bfb00c210c417440a58c7602a2050c03917ea2ff420a8bc103962fec28480a117f22354055824f0c1902865fa8bfd082a00e45e08bf90a12072c31d801f17e6039405088eb11d206e2050cbfd17ea00e420a8bc10156166a04cc85b0071021e35f884880732fe45fe8bf5003e09f40e5860f0942087c415826910c20a7404c8bfd0396007c13e82670c1e2fe45fa8415007207045fd8509010e02ac12140998142026452d88bb0eea027c5fd40a197fa2fcc45d807f17f5027e5fc8b0111262dfc174843107f2067c09a86e912d502665fc864516fe25cc0e086c917f6024c17487fb0862090a03fcbf307e62fd4179801f04fa011c2f8846117fa072c38b8bf916fe0ba4218819f00fe0184032cbf305620e643ac831b124e0692030c94f12e62dfc0308437142a28041da83a10b421b7c566873480c325cc5bf8bb11406285c5d482d7074226d42d089e105661cd201cc41504fa099c30781cb17e6021c5fd4033a03e0c52012c1e900c9007e5fe81cb003e009404f8bf900721c5c141826917f62ff44978abf17ea1bac284821b05ca10c41ba402597fa06f40298bfd17e62fd400f87850e2e2fe4581894b007209e40df82f307e606bc02482b101ce041c07080c30f060e6419584751e5202b474d8e211c1a0b8453e85e50b3e36141c1819d0a3217e419780cf203e2fec50e90091f1e15dc37c8ac5050e0a740cc84b116461eec01280a51e7e243c1608033021229843b9898701fa36640ea86070b9a1a8c3d7813d0c3a3ee40d48407017500e60298717003e1e145fe81cb00c2027c141880d17f63e3c79f901f1c1a0b8453e8e9b036a388429485190b3e09846c283831032180401c858d04ce1bac5fc900901322fe45fe801f0e2e072c030828317f614243c28bf500721bac1f9891312220a7c05088d101560cda050c26d0e1e0e543a040999e4e1ebc04c82ff17f902667bc826306ea15cc1cf82c71f7210c427b805d080e0ba415287e3052501865fe8bf317ea3e3c2bb82f317f614241f981cb003e014c3c282b1020e039c0708e0d05c229f438b859f1c422fe458180c3143a252c13c81af1b0a1e9c18780490f060e64195832f08ea01841d788d080c33de42b9821680732c241a4401f821a00e458487cf0766018400f8bfd17ea2fe439386f10eea224c5bf8aa708fe16b404c84f703c22ac455b8213130616ac2c6817f124220fc3a08523072a2e3401a403980c2043400f8bfd17ea2fcc1f982f31276268c1ed839514c2181c42f83f30e2e2fe458186f100722dfc09b83b3097227540f08b8d170a09fc3a180b10bd6174435c8279019e0124552829707850186086801f01e2125c529860710be02844b980610e2e2fe43938b030de22dfc155862f0c961f4c16d83b305ce169c1d584b9163a1aa45c281e1056504f631a8a170fc104365fe8bfb108103c60788bfd021a04f45fa801f02ae0e544bc8a5b12722c245fc87270de21dd45bf89830fae11fa0abcbf5060e03c4086813d003e) (ReplayFast.packedGroup 6 0x40d406b8e5d1c420c7c70682e10b3e284c1a885191d36204c1ea84fc81af261c565877106ee19ec103802d06de09444cf88e101ae3ee201ac3871ef23e3c2b98f3f1cba388418f8e0d05c2167c509835100163c9c32d882d0cc201745fa840b17e62c241ca8817076603547dc84070cf6081c016836f04a2267c47087711596261c28c8e9b0c0e00d44ea82d914961a2c34a869b14be10e44ae84b1163a05cc4a08c0900d61a143ff81fa81af235448a40d597e623540bb40c3a03e0e1c03a8bf3003a14bc1c88393027a05744958bf51e7e22bc79388690e323e3c1ca827901d23ee400f8e210186261c4498b0904f24024076882d01aa0692061ce5d063e3834170859f14260d4406b4061a03e0074297801f07220e4c09e815d12563cfc5fa80751e4e2fcc72e8e21063e22bc70682e10b3e284c1a8871910d23e3c1c38395037a09e4804806108621c4427680d501d23ee407680d7130d018600f9009203e0e1c03a8bf31126007479f8391072604f443488af16123c9c72e815d1c420c7c70682e10b3e284c1a88f8f1ef20e540618bfb003e06f42979009203e007479f8bf51cba0e441c9813d02ba388418f88af1c1a0b842cf8a1306a2002c03a8f270cb62fcc43483870ae63e3c7bc827909da1c44038819f050a008c06e80e714761da47dc8d8505960e0c2fa887f0cba1eac330898700ba2b2c203806081cf14bc13c887281bb2fd42058bf30e32039c449839501ba234c2ec851505b212c40b940e7828621ca061c4bf0f2a100441680c31f72039c56589870a323a6c2858d85070603aa06bc51901de3a6c06b865c81df397418f8e0d05c2167c50983510f5503a65f9889316120f2c46a88830f6a245206acb0909020cf42fa882d0102022c074877f15a20352076c01f1cba388418f8e0d05c2167c50983510016196c58485731ef2198402e840715961dc407388e10802267c0e98683102e00e206bc0d7070503ae32e87aa81cf3de42b9801f1cba388418f8e0d05c2167c50983510016196c330805d0ee20ddc470899f0d06081c016836f04a2225443f40d78a163612061cbf311aa030a00ec52f027a2fd4205807517e61c641c3839504f2039c06f80f9003a0c2c46c88d30b462fe444981ff028621ca00ec38713c60abc0738bf508163cfc00f8e5d07220e4c09e815d1c420c7c4578e0d05c2167c5098351001601d4793865b10d22fcc58485731f1e3de41ca81bd04f214bc5fd901f01ae12c40ba850f17f240242248d85070619743d58a9d130e01740bb8fb9080e03b404980d501d60fc433d8207005a0dbc128899f11c21dc4565801d06e22c5c74d807904ae104455a40ed90a2131c27685a3012a1c4206bc5ff070e278c07c892b17e62c2438c839515e22bbc13280d70092163408989d5105e09340ee831d08362a2434d877b0eee1e1c3c586fb04ba1fc42ee8b13029e131a06bcbfb0dee17fc1c389e301f224ac5fa8bf316121c641ca844d01ae2fec2058bf3070e0e4c1ca84ed09e6130c54b88510b46024c2e181c701da03bc037806b0af60b94100809b03ad035e38889d5105e08640ee831d08362a2412680d70d360afa06bc9e30d2a1a6c281877b05ba1fc43c5825d11261bf406b417797e6224c1e58a21122a0a7c4db417597f62fd42058395105e0b640b9807100de1424225417397ea0e4c1db81c7004e0d320a7ca310df9044e38884ed17f2224c46f40d7828a147a03ac07517f62fe41f9801f04f204f403883b700461f640138393012a1324218839110d20e541c381bd0a5e2fd42058a9f06aa11c41cc84b100f205cc1a6809305b2035c00f81bd00ea132413c8bf507e604f403883b700461f641c98095004e2fec2058355073201e4049817305622fe42978a9f07221c640ae8869076605dc0ba40d7897227fc263407597f609e4297887317f205fc089813d07a60f3c03a8719003e06f413c8b0317ea035c0898391072604f45fa88af1606095c03a8387072a14bc27684f3098610440a78a250c3e0da206bc1f9080201ac06b83b701d2009c4e6417f82260e441c9813d04ae01d44578387072a007c0de82790a5e0ac403c8bf909da13cc2618bf50822053c512861f13b5053e13c862b107601bc16241138a5e24ec5fa40758a5e007c1c88393027a05740de814f02e62fe44348b030562024c1f98719070e0e545fa840b05e62a7c0ba81770766131c0a389ff096212e416c807500ee0d34261802703be044c1db4177872a2f042b8863b07aa1bec4798585133905d6297827910e502865168f97013e185405041738a1224da0a7c14f05e62fd20abc3930722142445181e70451053e04583f307220e4c09e815d10d214bc14c83cd029e102c5fa414f87260e440ab809310ae1c641c38395029e2c0c5fc4157914614240f38229004e27345fa414f87b62fd41988507073212c41aa877f0b5e1dec3c483b3028e131c5fc414794062804577413d8a5e16a206bc3f304f2134c55280d6826b10c42df4109806e39c472e814b05be0454084410d97e63ca42bb80ad0cc1042e15d8e210b3e06c200bc01717ea0e6402183f311560d52084c2bb0d6d03c61f283ef0175030e51080bb97f22fcc4498888816f39740a582df0d020d447108e0d0b3e2b5c0a340838e9a26844c789ad15621e4203dc07b010502ce23688088163)))) (q (q (ReplayFast.packedGroup 6 0xac1ec8003203e2fec027859f001636643408e5d1c42383456b865d1d36052c16f83510a3205640858601079a0f8c05c801d1d0a005c7bc81bd0e2e195413c80a90126022c03a8023019e0234057852f08620ba2057cbf51e7e15dc7c7857312e6017427284ed09e613bc36480fb06ba3ca418a832f086e0c6c5008804815320f40cf83bc80eb14bc5fd819f05d1013e297800907e600ac1ec83e3003a000c00f81bd016a1c5c1e6865504f2002c0068013054a021403e83d102d2232c100802f0336013c04680af02da2fe427684011606100c396810509ee040c101892280570bcc5fa401d8012007c2978bfb079a06f413c84e503ce079441e81c90a5e067c174401797f606f429787de8007000c5fd84270a5e0ba2001cbf517f6000c5f980090252128c213830700ea00740de82790a5e0e441c988690caa1fa4244850902c609d400b8bf502c6000c5f9852f060e2fec2138391072621a43f484890012195444d812907e600740de800b072e0a3c202802a802f005c5f9840509ae0e5a00bc85514a618ec1cb835d06ae0d5416a85af032225c400b88bf04bd00ae244885514a608ec15c85af0de6032c1aa400397f22fd45fd84270a5e2c041838003003a002400f81bd04f202cc1c8839310d219543f480a910ba00aa059c52f17f6109c174402b8cae0e541c38bf911260c1c05983b312de15e446f802f01a20f6c0cd832514c2035c0158adf1626180c2d9827f03c6275a06bc5b9097e07f4118840100ce07e42618124818722c44eb40b3834606945708ad30082065c0c985ac81531c0400440a38dfa15e204dc57909da254a01dc96f09da179a001c0090e021c5c00585a1000601d40de80c30f1209dc3c08bfb096204bc213809b0a5e00ec3c48075001616841d680a30f02002400e80e101c609dc061867f0262248c09b87470312204432a816502ce0edc05483f312720f4412a87d281532b643af40a380ea002c01d82770f12030c2d080030d4204c40058009003e09e40de807509622fec2138781025e0eb43a484010ab2028a04dc69f17f6142404d80b28147200c284809b099500ee061800b0b42038c070807517ea1e243bd83ad17f6039456c80d717ea01d42d0878917f603945f983070a5e109c3f6848f091600243c0812f02a21dec2588b0d02aa028c00e82790c760fa4054845b0b46296c1db87cb00760d04067844b011a13fa06bc7350a7204c422640c3801229842978a5317ea215418383db07ca02a65f985a100ea2fe4580872911262b64091877b026616ea051c075001206f429783cd11361fbc0b281670e320edc13b8571025e2fec05180c314c202a2061c789001601d408d810f10222b243a340a994a61a441eb40a38c12181c2848220812b046c0878811109d01d6004852f00b100765fc800b003a002429780590e36193c3128655161a1c64405401d803a2fe201ac85d0f290076297800900b200745fd842700ea189404a80a310ba030c1ca8b03015209fc3488034818714bc5fd81bd077d02a641b86ed0f0a1cf43a786d30cde199c4d840a3870e13aa04acbfb012a0e1c275409597ea0c1c2978bfb084e02544fc839510ba23fa04ac52f17f6109c08381bd088901d603a830717e901d6004865502ca059c1db8bfb09d601d408380090caa05940b383b70a5e2fec21381bd070227e42b289da80eb002432a816502ce0edc586852f00162fec213801d037a2fd41838b0301021aac2fe886f0a661f4452d8bf30702224c2f44059853a216c1e6403597ea0c9c18c8058801700240058035010a074201ac1bd0a5e002c5fd803508620ef201ac52f00162fe403a8035037a049c5fd84e509da02544498b010c1a2fd4212840b06ce222402c83090606067c2b04095837a14bc3ef40758a5e002c5f9842517e900d600581bd0a5e0efc5fd40298a5e13cc1fb8280803b1cbc38986548017007404a829917ea01d409e82790a5e2fe4014801f04f20e541c38391072604f443480750a5e0dcc5fc800b17e623540748bc117f60b3442e400b97e6224c5fa840b037a168c0308bf50a5e26341fb83871ef23e3c2b9801f1cba0e441c9813d02ba388418f88af1c1a0b842cf8a1306a2002c03a8f270cb6007401b8e710e7e0d1454e805d1f722fcc20585a317f2224c79f837310d22c2438c839517f6142405480a31766204c5d58a1d038a26dc4dc809309da233412282590069028e2b98e21063e3834170859f14260d4439f8345130e3de4565877111c240242038bf9203e06844cf88bd0d063e5c1038a47005a1ebc1b78a8d04a21b6c0518d84812b007c0de8235098608ca014c39306160f2404a8029038e11241618bfb0a1202a4451815709e6117406840618bea0af44f1879b136e13b426c4035804e0d5200ecbf9070e01d45f98893003a14bc00f8391072604f40ae892b1e7e3974710831f115e3834170859f14260d440058f270cb621a458487190ae63e3c7bc8395037a09e45fd901f00c2030c2768b7916e6402401a8bf508163cfc72e8e21063e3834170859f14260d440058f270cb62fcc58480e1020e0ac43d487bb080602042d780491b0a0b2c1c185f5129a19743d5805d130e2b2c3b883770cf6081c016836f04a2267c4708fb907a62354120891e806b20b4330805d006a038c0e98593052a1b9c5488a990b32) (q (ReplayFast.packedGroup 6 0x1ea455e8bf5003a2984529801b1436262c4f783910726207c111871b0c9e202a00ec7a9206a40cc55e84dd0e2e00742d085a7102e17f43ab815f10de08dc3288621103e13dc1ca874107e6031c0fe8bf2803b40d48198abd0f5210cc35385fd0c9e205c43f880b02f2264a00dc30b05e6112200cc0171ef23a6c004801f0016366405a8003037a14bc13c801d07220e541c982231c1a2fe4804801900361bb40118f791f1e15cc72e814b05be1a041a8851902b2042c300805d0b3e361471080df01c612043c88bf51e7e407c1c7839f004a293c3b8809f1f2e0ddc4cf86dd004e164c1358fb9144200e423c8067117d009e516861506fe1e7c13881f5005a0dba011c3b300461bb41d986e720123de47c785731cba36640a582df0d020d4428c81590216180402e83951b0a3884449803f203e3de45fa8f3f073e1dc41bb80990b3e3de472e88e1013e3ee401286391442235c1c7878f09da136453f4023809e3e3c2b98e5d02960b7c34083510a320564085860100ba3ca43fc877106ee2fcc5fa8f3f0aee1ebc523809f0a92407c4cf825103ea00b41b7401b8a5e002c6cc8009003e09e40de80031d3602d41e680171ef200741c8839304462fe400c8e5d0036008c013404fa06a2a6c01f404b9496028c483403fa06a28fc54c857912de00ba013c5731b0a39747c7814b05be1a041a8851902b23834085860100ba402479487f90ee20ddc2cf8e2117ea15dc10581ec804714bc00580090006007c05a83cd037a1c5c00e839507220e4c1118bf91cba09e474d80171b0a006c1f9901f011a00648048b031ef23e3c2b98d9902960b7c34083510a320564706810b0c0201747108ad70b3e195444981d3004608242188b0303a6224c4a984ed03ce117c436862b046201bc1728bf480470cdc24d8181154e08f4031877117ea3cfc5bc85770046143c4a980710c56024c0138893160628844a78969133226dc4318b23142e278c4ee89c7052a070c23540279f7209ac400838f171a020a011cf8f0ae636640a582df0d020d4428c81591c1a042c300805d06ee167c71087a1004600e47dc8a4f0ea2020c1c740239f1e15cc6cc814b05be1a041a8851902b23834085860100ba101c3d088170cf6081c016836f04a2267c47087710161006e8048b031ef23e3c2b98d9902960b7c34083510a320564706810b0c02017438b8bf31e4e074c3fc877106ee407c2b98f8f1ef23c9c3fc877117e64024581839517ea3cfc3d780891f720f2c06a8a2113c611e401c808b0f690066001801d072214bc004801f037a0e4c1118bf9002e3a6c72e800b1b3202d47068d8504f202748048bf900163664004801f016a388400e83910a5e06f41c982231c1a2b5c2cf85731f1e0e546c2801700060f3474d82791cba0fcc01f80190a122fea00cc52f0016002400e83f30726007c32a806b05f2241c0de8003016a0f3414e8717072a0e441118279076e008c0678bf50aee3cfc31581f30116024c01384011d0a40245fc8b03002e3de47c785731d3639746cc814b05be1a041a8851902b23834085860100ba167c7108ad70cba3614025801b203e013c00c807b00e60fc440481370766131c4eb82d917f60b942288431096217dc290831512063ca2027d01f0ae63e3c79f8bf50aee29fc1cc804f1f720f3c1aa8bfa809f39741c78246807f077c10084ed099213cc27784c30126022c0468bf5009e20041c786071b5a36ac5388bfb203e03fc35f803f0af60a3c1d98a7f08b2030a027cf791f1e15cc6cc814b05be1a041a8851902b2042c300805d20123cfc1cf877106ee2fd4012809f17f6013c4f1887f0a92081c016836f04a2407c4cf404f9f1e3de479f8d9902960b7c34083510a320e7c3b881590c02017427683951c42131c4288f291ef204ec04f83771f1e366480f804f1f72280c050409d813a232c7bc8f8f0ae636640a582df0d020d4428c81590216180402e90091e4e1fe43b883771606167c6c28e21203e2fec0458f2717e615cc7bc8bf51e7e1ebc01c8f3f17ea3c9c2b98f8f072a3de444689e3071e03540128fb9013e013a01cc87f0bea19ec523809f133e00e204ecf791f1e15cc0a582df0d020d4428c81590216180402e90091e4e1fe43b88377072a388427680e91f7223845fd901f009d02365398906807f3de40a582df0d020d4428c81590216180402e82b10f520af479f839f0ee20ddc33d8207005a0dbc128899f11c2027c7dc808d0d923ca200dcf8f02960b7c34083510a320564085860100ba3cfc1cf877106ee2fd42cf8e21020e0ac43d48785073201045fd901f09620d5433d890f079e006c01f8a63071e0092025c08b08022c0c7068395025e202409b809d025e0ac437c8119044a012c08f409d81263de41d984c7160615cc7c7809d1122085409a803a813b407c2cf8d9912461e44235838f140a3ee4123408d8216291c3d78f3e803b2fe400e8bf3002e06f42978717160202345fd84e509da0ba45f988d5144210c44fb8a0f01750236004852f001606f400b801d17f61394276802b05d1013e4cf86dd040e00b41b7825104e2167c232809d0f3d00ae5f98893160210c41fc87950dce2fd43a08a5b0abe0e944d880f10af20c2c4c183b3143604fc1258a94803b002432a83f3003a011c34b815300e900765fc90090012007c05a852f07e6) (ReplayFast.packedGroup 6 0x945fa841517f2007c0de87170046204c5d58bb31126016413c8a6114960074343804f0092015c004852f0e2e01645fc8a1d0da21eea02bc3b30096237c5b9843900ae0c2c56a8a1b0ef60e441c9812080af224c1248bfb14b6168c42e8393085e071a027c52f0016002400e8f270d0e298401f80170006195c0128bf5082a3cfc5fc801f037a1c5c01188131f72224c58080591f1e09e46cc8045009e005c5fc80090a5e1c5c0118607004a209c411805904f20c2c46c88d315aa286c0a183910726175c09082910f821442027c5b717f6407c52d85a304e60e441c98309038e40240908245033e25fc3dd84ed09e613bc0d988030766104c05b896f10a203d44c38171047203b2025c893160223dc4858bfb040a131c276885d012605c40fc843104fe10041098180808b113408885ba807f005c012882710262fe458080090a5e1c5c005805901be038c16985a10f12164c14a801d0e6a1b4409c877b15aa1132011c97912ea050c05e80228073224c21883f9034a10041d981f90af213243a040298cc201fa012cbfb004a10c442e8028806322941b281d88053402400b80030012007c0de852f0e2e002c5fc81f7004a29e448c805917f62fd42188023005220a441c828b1b0a25e4301868f06d614c432b841516260a9437b8f3f203e167c7dc8b011f1e36640a58e5d05be0f7c13c850904e6228c17484f3072200fc52f8a4b003a1a4c79381211c421a041a8865b007200c404d829f120e071c0d982c3099e383405b840304a60b2454e8186807f2fd45fd82730c0625e454a811b0d3a16bc018809b13ae236c16c80ff020215ec06180a700ee011201cc2770b42164c568873502721132018cbfb13be22941d982e30dda1f143f2819705ca04b4020402992f214bc00480170016195c20a8b130c060a945fc88930e2e01644078141028a16044ef82e9052a0e440d988af038e096c3e589070f850096297801700062fe45fd889316020fec012850900520e541d286e1031900a6004801f0a5e2fe40018bfb0016005c0de87170cae2fd420a8b0107f607dc01288b32012142401b8d990296397416f81151ce22084407875b163a2c8c4718f791e7e407c7dc889300b215cc7c783df04f200c4004852f17f2002c00b865717ea105458080251042238c44980590c06050401c80250282002c30182a50012007c2978bf900062fec00b81bd0e2e195c5fa841516022084407875b163a2c8c30988e300b213b45bc8b73048a00a40c086ed0aae08dc01f845b146224044838439109e2a1434e403f898e218c0a485910566176a01cc145034a16041d98907023500c601182ad0dce06340c78337030208f45bc86e10466263c1db8029012626940fe823700620024297871700b2005c5258c09085210e42ed86d10d0e2072018c4b3006221fc304805b0d021cfc1a2837d153a0174203867b040e00b41b78251133e23843b8839f151a27a40558d8500331f9c2d780188063275c4ea8215063a147430c402b82360854259827e80532fe45b98b7900062c0400b80090a5e1c5c0128821101e1d6c58e8b230c262fd4471800b0cae105402c8a9900521d543b681970e9e1cd42c989010d6a1c7a014c0291462240421c874e8053002438b8bf9002e131c43189e30b220a5436887e70b5e2072012c00317f22c0400b83fb0052002c00b828b1b0a000c5fc8009003e06f429787170cae2fd420a875b16462c041fd88e31ef23cfc80f8bfb03ee167c7dc88930ae63e3c6cc814b1cba0b7c1ef80d9055a1b9c36581430ede39c408a8e210d0200dc39f9009066e2a9c0c0823d068a13941198b7901060df454e839107260edc4f4805d151a101c24d877111c206844cf88bd0dba3e5c1038025005a26241b78e0d04a222bc01083f080530e9400b828b00062fe4004852f0e2e195c5fa84150eb62c74591861311c62fec0fb80591232260c41485310c060dac3478839029200ac1528bf911262c04004801f037a09e4005852f0a1e00a427686fd135207e42728953149601b41c88a950c5608b436188c10b7500ae02589d4805326e40d384528047260c0114027872a25cc3a040238e760d6200ec3f30119006e5fc879509da07c200bc01717f1006632386590e69005e00b8e0d2012007200bc52f0012007c1e681bd0e2e005c00c80230036195413c815302f205ec0be8861005227e45fa802b004e0fcc1f180b900622fec4b9889309ca13b434689db0cd2173a018c32b01e608040428074805714bc00580090032007c0de8017003619540bc827910c22fd43a089a3019213b45fd802b0779006e00d8bf4804f2fcc2ca8478803b407c297800b0012007c13c81bd0006005c00c801d0ae63a6c72e8d9902960b7c05a868106a214640ac810b0c023de45fa8f3f073e06140138a2514723ee45f98f291f1e101c2bb87af0061009e2b98e9b0012007c72e800b1b32052c16f80b50d020d4428c81590216180400b8f790a5e000c0de801900463cfc1cf818517ea09e400e8e2115ae167c7c7877106ee19ec103802d06de09444cf88e107123ee47cb805712e60094400860710de196435784c7114a127c1d940239606006400481bd0a5e1c5c1e6829d0caa002c2c7871b0f122fd432786510c42189c3a7884f00361b9c41581530772172200ec717079a0a7432a9033206a))) (q (ReplayFast.packedGroup 6 0xbe2007c5a10f7a047435f80d2800f00145fd901f000e38342978009003e06f42728391072622bc44d8bf3008e0fcc119824504160bf40ef8bf5022e062c26240078012002c2978003002e2fe40de8717000a2fcc5fd84e5072a007430384f9001e3ee41e983cf09f616bc5fa835506c20d6c5e0801f04f2001c026846d056201e42ab80a5012601544ce87eb05e1003e004801f1cba002c6cc814b05be0aec1a8852f0006005c0de800517e62fec272839307221f7c7bc8607003a0fcc79485731f1e09e401b82331146067c80481210e4a00f47108ad717ea3cfc2bb810d00ba101c007867b040e00b41b78251133e23843b88acb130e02dc1a288af0fce197402f85af0356189408e86b901a5003e5fa903307e210ec21e805104f5001e3038279054a25e431987b90ed20dac41e824517f500165fc8893160206f438b8017004a209c0118005074a0e543738a79073623e425f400597f6002c6cc814b0012007c72e82df001e04547388037002e0094413800317562ecc32b8fb917f22c040de852f0e2e01642b98f8f07be09e43ef85091ef2402400380290542006c276885d11f210c4217842d07260edc0908bf51e7e0c24340873f068a0df454e805d080e00ac45787e7004216bc0c88161009a001413f82e30dda250c40e402b8d021cfc80486571f7215cc7c780ab151a0e7c3b888e10a92081c016836f04a2407c4cf401b800e00a4004801f0a5e005c01281bd0fbe002c38b88270046204c5d58bb317f2224c580865700b209e401885af17ea006c1748391072600ac593850b038a237c2bc896f10a2012401784b308260a5419980f48063224c580869d02de180c27b853f034a2a9c13f86e703de0c4a015c1b3115e258c0e387ca8053005c012882710262fe458080090a5e1c5c005805904f2038406f80e30b42164c14a85390da2021c2268ad504ed001e00580090a5e1c5c00b8025104e008c5fc889316020164530801d000e002c6cc814b0012007c72e82df001e04541ef852f003a3c9c32d8f3f17ea29840018017004a40240de87df1ef214247388037104e2eac5d98bf9112601642b98f8f04f213b442e88f9005608cc217842d072616bc0e381210e6a168c340806900c21cfc80f802880572fd41398a4b14c2142400b881317562ecc004801f037a14bc38b8bf909da2dcc42e88f9087210bc01a4007800e16842c9873502720112003c00b1b32052c004801f1cba0b7c007811507be14bc00e8f270cb62fd41398f3f190e29840de8003002e00943ef8f791ce200dc413882310262eac5d98bf911262c0432b87170ae63e3c13c801b0a02228c17484f307220e4c09086810e7e0d1454e805d005640242b989e313c2205c00380328057237c4dc857912de15f402485a3005e011401881c70e1208c4161402391b21b5200dc89308620d3c01c400f802e0094413881317562ecc5fc88930016195c004801f037a14bc38b805904f2181c0118bf5082a00ac39a846b0b5e2984525800f00920104004800f0092005c0128827001614bc02c802b0e6a16bc01f83b300362fea020c8df09da2dcc21c8bfb04e6217421784e5006b0edc18489070fce0d541fb85f304b2077a007c52f001600243038017004a209c015846b149600fc32b8bf517f2007c0de87170046204c5d58bb311262c0413c8035001e010400b881317562ecc004801f037a14bc38b8bf904f213b45b98439109e1d3c200855704222ab410588f911360e44457404192de00e2007c00f10ba2fea007c52f0012007c13c81bd0006005c5fc8717004a204c41188270016181c0118bf5007e00ac463846b14c200740188b01112601145d98bab006a016439a8657082a26e44b78a5b0b4623d40fe8393038e1264106800f096900c64498b01086229dc53c8adb09ee2fec05f85b7054a0dac2eb885d08b6168c01782a7038e09fc4bf84cf000a2642015c03f0a5e002400b800b0cae00944138bf5082a2fe400f81bd0e2e008c303881317562ecc4498b0100b209e40278031006a27544eb87f305b200ac027800b0006005c5fc8009003e06f429787170046181c580802517662eac409803f006200d44ea87f30a1e2fec02c88270d3a16bc5fa882304f213b442e8431085e12dc02088f9076e0c243f340419602104c25a840110a61452015c851170a0a9c4dc896f005628c401c8453087224a45678040806b277c2c883b30dda1d3a018c52f0012005c32b802517ea10545fc871700462eac5d982790092165401a83f3061e244c3a0829f01a602141c884c70d820484018403580120124005852f003e016400b8025104e181c027869d0b5e00fc32b8bf5082a2fe40de8717004609e401a8bfb00360ecc02540359e4e013c00b802517562ecc5fc8069007e14bc004865717ea105438b80231026167c44980591eaa00d43768a1d0df21e143688041163a2b3c56a824914621ecc55386c10df900d60058017104e181c34e85af1ef23cfc5fa8009003e00dc00185731f1e36640a58e5d05be0f7c0de82790a5e0ecc0f588df0a1e2fec80f84ed11f2179c8048391072610bc1228121038e1f9c71086811c1a02dc1a88ad706fa2a7432e822a803700242978017004a2fd44098bf9037a1c5c50e86f90f0a1b440208acf003600d41c88393085e22bc4af404f807e14bc00480170cae) (q (ReplayFast.packedGroup 6 0x1cfc1a285f90bfa0044416898703aa14bc1f9802705e62fe413f88910766205c80f800f001a000c0de871700b209e43ef90091ef2237c565831509da21743b8824513ee0ddc33d8207005a0dbc128899f11c2027c7dc8a4714021ebc2638a8d012602ac00c883c802300145f98bf505e62fe400580070bfa205c0028f2900122fcc0568d990296007c72e82df0002045401b8e710c122fec02d86810e7e0d142fc901f001e000c2b98f8f002e15dc00a8bfb001a06f42978011050a067c0d989628023004c003860317f2005c00184f711862f0400840158156287454684170bde3de479f81d515961ebc8048771148e0ddc7cb867b0712267c12881f5005a0dba009c0130002001c3048bfb00b6180c0068009037a14bc38b801715a2004447982ad0dea06b440e85af0fce2aaa009c001000e18245fd805b0c0600340028bf300060024297871700b22fe40ca85af0b4e1f9c27b819f12d206cc45d4011800a2fcc004828900022fec13980070c12016c284800f07e606f42978717002e0f6c4d1832d072200442d7833b065612540d6822f108e2072008c00d115e2fec007800517e6227c04b81b2800f2fe45818bfb000a2fcc0068017001614bc004801d09f2006c007805917f206f401080070042277c4f18bfb000a2fcc0068017001614bc004801d09f2006c00783f300061c5c02c8bf904f2004417e8013024202440458f7910fe2fd479f80150116277c27c8bf30e2e0b6401280230c4a209c408863301a613dc360892315e6229450e8b7900c900564e7802902361a74351802312da16bc16a82b10fce097c04080fd01a5001e0cf8007001a067c297800b001200145f9801d0e2e01645fc80170c76204445d81b3143a0052003cbf517e60bcc42e801d09f20fcc08d86a30766001c158808b07320cbc18d81a509ee258c1b581b3101e2872014cf8f0ae600145f98577001636640a58009003e397416f8001022a00dc73886810e7e0d14794898715961dc4086805d203e000c00b863b1f7223841c5867b2012267c12881f5005a0dba011c08b09f2046c34e83b30b5e0ac43f38399143a0d4c407881306d613dc36b402180022fec284800517e6003400b800b0a5e002400e84f90036003c00181bd00b22fe42b98f8f04f2275c010801102422fd438b8bf305fa00941f9801f0026024404984c70cca034c35f80fd147e1b0410e8f29015a36640a58e5d05be045401b8e710d021cfc1a285f91ef20174045901f17f613e413c8577004618ec4138633118613dc0ed87a515e623bc5918b1d08361bf40c1831c80471a742d787e70b8e3cfc0558257151a12f448784b12012051c18a808e804300145f9800d002e002c2978009003a13e400d89d705b200045fd8509001e007c01b8e711e5202b41f980030e2e01645fc85731f1e09e472e8d9902b6067c7bc885d11be0c6c4458023055a06cc0a6891917ea02dc05581b702361a8c17985f9151a001c41a805d012628fc01084c6804b13e423586a51042209c31988c309ee076c57989190eda12da009c3f304f220f4003862508d5003e0068009003e000401b8e71000a2fcc79480ad0a5e002c00e8003037a1c5c02c8bf90ae63e3c00b8e5d1b3201245818047007a010c2018e0d0576042439f85f90026024c048808b018203147bc83f11b56361402e856f151a003c27c801b002a27544eb84c70a1e0b645fd819f00760c6c445802100471c94473402197f613e4156812b17ea097422585770d1e12c441181471e7e023a00ac9df0041004e00780051e5200245f980ad003e002c6cc8001008e383408485f900062fe458181bd0a5e1c5c0248403008600f40068e71003a016400b82791cba13e400d80130c76209c408863311761b3427b84cf17f6200c36b8509033e04ac1b640139b32383415d873f006e15cc7c7811b147e0ecc4eb8bf51e7e0b645fd901f0aee261c0ad819f03aa3de44948acb01561dc454687af148e3e5c1c4838b0cf6081c8048052801f00145f98009007a003429781bd17f6067c4b18009000a2fcc01e800d17f6067c00085090c12005c0de80150256073c404825703760794122400d8a5e002c004800517e600741f980030e2e01645fc8017001a004c1528085072601f439283b90c1218ec27d84f90d4613dc0078003054a2fe400b800b0a5e00240028bf3003a0e4c03e860909f213dc0098725001a0ee45e0871711d210da007c25d160625a43ae80070092011c3738748800f09e417b80cc800314bc0058009000a2fcc00e81bd0e2e2fe400b82790c0e13e400384ed00020a94042839300fa083c07a8b030c5e050a000c52f001600240018bf900b206f438b800517e6001c27a84ed002e007430384f907e6006c80f8001000a2fcc00b800b0a5e002400e860709f2006c00f8059037a2fec00384ef09e609e406c80db0c661ee43b48a9506d627f44368563107a16bc5fa80f7020203fc0cf82f30af6258c267890e800313dc00082b517e6011c13c888b001e249c0d240018c0e13e427b801f006e40247bc8f2917e61c5c2b98f8f04f239746cc8e0d1606167c15d81430002222c1a3862f024206945fa8f3f0042100471080b7001e15dc08684b910062b5c021805d03b60fc432e83150b3500864f183b305c60252007c00f02d5006e004852f072a25cc1d289a3055a) (ReplayFast.packedGroup 2 0xbfd17f22c0c00080070c122fec02d800b0bfa003c2978009000a2fcc00e83f300b22fe400b82790006038407185a109d2247406680d310fe02444918f790e6a2fd479f802880072fd479f8f8f0ae60014794800917e602b40058d990296007c72e82df0002045401b8e71000e18245fd805b0d02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084000a040000000a00080000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084000a040000000a00080000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000a040000000a00080000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 159, 173, 175, 206, 213, 215, 230, 235, 242] 0x4084000a040000000a00080000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
