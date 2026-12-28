import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce19431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11b806)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622b454831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda14426845) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc758730c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea35462895)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2bc5382f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x17a2744d81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102a03) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4578a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21c434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x103145) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb355f2bc)) (leaf 0x1762cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x120890)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1a432825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578ad) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de37c678cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11e88c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb155b2b4)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x10d1ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b435865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5702e)) (.fork (leaf 0x1c62ac51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d89b)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda19422825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744a81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e639471863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a432849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ea1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a23346284d)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8569236)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca354648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x20220438861) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x108a0f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21bc35867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2bc1f82f)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x122894)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619c31823) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x16629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbd5732e4)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xee19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121812)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xea1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc54831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19426845)) (.fork (leaf 0x1da2c45688d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5388f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba56d236)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13625449883) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb255d2b8)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd1d9c336)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6704e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10215d) (leaf 0xce595242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb6565234)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1d432855) (leaf 0x106605408))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee19c2b847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2b44e83d)) (.fork (leaf 0xce19431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35469855)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac2582b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb7d68236)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19a32462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x10216d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1f63cc6d8d3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122814)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e27c4780f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c23827) (leaf 0x128820))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3746d85b)) (.fork (leaf 0x10ea1b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744a88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4578a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b452825) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161f7)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11a804)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x20230440841)) (.fork (leaf 0x1622b45288d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123816)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61ac32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca33462845)) (.fork (leaf 0xee1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e22c456831) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1c62cc51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb5d64234)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2342)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x102151) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c456891) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0xe21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6585b)) (.fork (leaf 0x15626c45883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x720dc1a833)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd0d9a244)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de344678c7)) (.fork (leaf 0xe21b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x1c629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1151c7)) (.fork (leaf 0xce18c23827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f89b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121892)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2844e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c457891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb4d62234)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe16c2b853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbbd702de)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19631c61883)) (.fork (leaf 0xd219422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x105139) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10d197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6a054)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xced96242)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb6d66234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e634c49853)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd55a3344)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21bc197c83911110cb654b897f0c32191a151c3fd09190a76151829d03790cae0ec830710a222ea194caa10882112402e846b03850c8e25884b30e310c862bc872b0e010c5e54d8a6b0f2d0c560ef875d0d461a72189ca97043a01d406543118e7a1d0c176430f843a05bc108421582c60852186ca7b14a227f4543430b8ff21ffc5584309954a29045b18a3c860f231445f81d8860b15e4462888c85f7192c54b42f988220bde28c84d285db24dc17642f592f225cc55842f3864a0c9c0de42f1831a246c176c93b03b10bae3278a9685d31c7420884b309210b9e28e84d285c7134c191832103790b8654d81cb15ba071a16fc40b13722a8216ec3c7152d063654f8917031a246a16dc2e705da070a16ccf4d1eb9095612a8d9485ab09546c942d384aa3642163c2551b1d0b1612a8d8c8407080c65142c18406328215dc203193d0ade1018c9c856b080c64d423d847a3252153c23d19250a6e11e8c90853308f46474297847a3232120c24118e90a561208c72852709046384291848231ba147c24118d90a360058c648517093c6084289849e303a13dc24f181909e61278c0a84eb028c5f5424984922f6a139c24917b1092e1258bcc84a3092c5e5423f977a094411f8bae84e309445d5426f952a17b2136ca910ba50446549811080872a3c021426b94b217343bc426985421242132c723165e1c82131c31d0379097e39386a90dfd096e33f8681156109566c480011b15093637f8b250df9091e5f18be5048b173c54f40938bd6024c54d424198d2077c635423d9912322c087c6bd021e2a6a11acca5194e1b6a101cc9703ce32620fdcc5518a630ac56a8c2c8017002c6208c508017095411a824f1826090c602824d17e209245f08247040608f4120824503f6002c7ad8f5916e1002e0058b7e83f707ec5c64245848a2e5a120c241174908f611e8bb48407080c5e24247848e2f4a11ac24f0486028c124824b184e30a460b8c111802300c5fa8bed17b62f3412d823f046a2eb45d78ba9173a02945cd425b977a19745dc4255849e090c0518c3d187e30ac6168253184630446018beb17c62b245f24253985a30ac60a8ad3182d09461288b9903b62e6a128c2351739093e60381e31811090e051824d17dd028e1278251048608fc11a8bbf17822ee45d68baf17522e740518b9a84a3092c5e7424f84922f72126c24d0496091c5e8424d84922f7a125cbc700062f22124cbd503ba2f5a123c20304862f0a101c23d04062eca11ec241047a2e8a120c24504822e52122c245048e3d647ab8b6e848f002c5be424583f62e2a121c203047e2ec2101c23d04062e8211ec241047a2e4a120c24104863d5c7aa8b6c8487002c5bd424183f62e2211fc203046a2e7a101c23d04062e4211ec23d047e3d547a98b6a847f002c5bc423d83f62e1a11ac203171e08d411e8f511e9e2d9a11ec00b16e908d60fd8b828407080c11a8f531ea22da211ac00b16ed080e5c281fb95262e02005ca8f16e500260048b23001507de0048b21001507d60048b1f001507ce0048b1d001507c60048b130015001e0048af3001500160028ac1000d079e0028abf000d078e0028abd000d000e0028abb000d00060008ab90005077e0008ab7000507760008ab50005076e0008ab30005076654a8a911559070e5498a8f155506fe5488a95155106f65478a93154d06e6544800a836f29d400541b59412002a0d9c9b1001506ae4358006833721a4003419790ce001a0c7c865000d0636431800683172184003418990be001a0c3c85d000d061642d800682ff2164003417d9062000a0b9c82f00050586416800282bf20ac001415d904e002a0adc82500150566368800682af1b3c00341558d9a001a0a9c6cb000d05463648006829f1b1c003414d8d8a001a0a5c6c3000d0526360800682831afc003413f8d36000a09ec697000504ce34a8002824f1a3c00141258d1a000a091c603000d04863008006823f17fc003411d8bfa001a08dc5fb000d04662fc8006822f17dc00341138bea001a086c5f3000d04062f8800681e316d400140ef8b5a000a076c5ab000503ae2d3800681d3169400340e78b46001a072c5a1000d038e2cf800681c3167400340df8b36001a062c599000d030e2cb80068157165400340a98ace000a053c565000502962b180028147158400140a1800e157c002409f800e1574002409d800e156c002409b800e15640024099800e155c0024097800e1554002409580061544000408b8006153c00040898006153400040878006152c00040858006152400040818006151c000407f8012150c005407d8a7a002203cc53b001101de295800880db0fe4004406b851a0012034c2550001019e127800080cb0924004406384820022030c23f0011017e093800480bb0484002405b823e001202cc11b0009015e08c800480ab045c002405381ce0002028c0ab0009013605480048093029c0024045814a0012020c0a1000900ce04f800480630274002402f81360012016c099000900ae0308004805300b4000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x91c54b808317c914f66d782871b5907060e08a9a8a772a841fe83288a6f34c40f58d328a6b2fcc0498bf48443356c1108d5c8a67211448f45318aea1c02297c83f112114b644588910af205fc0ec452b93162614558451b80020a94130825687b7171c3bc43c9952e0f241ed82fa88f73b5c23d8ed88a2b18242b785688a27043c049879103811446276850b8c0e18240df450995361774331811f0f39141676b84711db114060c3817f0a01140e38e814901d60762280ca9f09fa2d7c48e4121954227545aa89d6822f045c090866289fb245454f41498e32052438e443390321aec38c40579536148c2198a9b00ae023c0e144339536040c21944fb9cba397c4a78a9e89ef2a9451c8b5f1481098e18c82628397072c54d4269954612bc13444f189e213ce2798aa089b3136455244f58282053c38d44f394ae13d455244ed8cca0434274c67103b1138e24b849f155d13763268a9689af04240e0416782ce01ba267c46b08da070a266c0af016606f2265c41f083a06f2264c8d511ae0762263ca9f108e25dc47284c594a612ea261ca9f12362d5448e410d8cca043433044bb922e2a7a24ec9d1154110ce0e881c880af07040e380570367074c0e141a7929625440ec415d82ba06cc55841a383462b140d343f5893a2a8a1f0c27d08d60e6e2318adb08b90d6e28e839a85bf0b7c244434f8b86191a1a2c7470e862ac219ec7450e962ac219bc8fb066d085643b81be80773c7478f8a5b153d00e63da87af156100de79285251e4d00a625784ba804f1c84595871e804b00e401b803b0006009c014802503b6085419e8aa506b60d1454b834f08662a7a1edc5c9153d0cf60128215005200dc54b8039069e00ec013834715460e5419e83a307fa2a844238a9e867b00ec01c8029042a009401b8a97069e009c1a383951546163c1f08a9b1032076c00683f50e4e1ae423f871b0962114455086ab10760d341bd81bf0bc60f6c19e43f5804a0854014802700720d1c01b8a97069e00ec00181db07ea10cc54f43f587c22a6c0138037152e00940148003007600e410a834707ea1fcc401820d0ed60d3c1ca8aa30b1e20640ed800f001a0cf4262816105be06fc22786d50985131654f8331037e1b5435d87250de21a72261c6bb06450cf630385e30b720cf447f83aa87db268c1f644c199c233da25fcd3103ae34ca1f0c0370076009410a8029152e00e41a7802707c20d5400181db068e10cc54f44bd934225c21edc7f31006083c40f83da89770a1417243db8c6a18bc1ed84a3965a19aa1faca97069e0d541ca83f5153e20fc0ec44a195461044257844e891b247c54f43d7954610441aec4b1089d085601c8037152e00ec0138029004a076c10a8a9b07ae0d1c23f8347103226b42c78aa307ca2c3c1e7835d0bc60e540df815f10760d0455083fd074511fe39386d50d3e1bf223ec45115410f5e10a8039006e2a5c01d8003004e00a401283d688f31aec3cb43d7953620644d6858f161e0f3c1ae85dd03b20d1c1eb8aa286fb29941be445388fa2aba1c8c453152d054654d839102a21e7a22bc6dd08ab1a9434e43ed90420fb2228c4511545114e32c865d0c9111462438b1709150f5655184af07a9113e2438aa2865b3c240f98f0a842b00940138037007200ec01481db042a2a5c0018347161e0d742198a9e842b00dc54b8027004a0cb42278803089a0852227c025006e2a5c01d802906aa2c3c1ae43e18fe6200c226821487af0f5c5028b0f07ca0d741f08340889b2bb4106432d806e00ec0148025161e0cb21a3c3471545112e08b83428887076441f891e88832994534835688670e542e485c3066220fc21981d9037e1c9c36a86fc88670e542e48432887f28f45a78a428867170c198883f037e1a7c0ec435b86b62a8a217ce2f1c8910b674e81f11d3d0fbe79483ee881726841fdc31b07550fe620884d287ef1e8454d43f5952e172454f43f191de23dc1d5439387263cca1f7c3931e610fb653f8a8a87d3137457584d287bb0f7433343e3841e2ba410543e182fe061444343dd965619a21edc62f0c6a199a1ebc39503b2210455083d587fa121a1e9c6fb029e1be20a8c15502a21bda1e7c9ad0b1e0e021a2c345152d0de630385b886bb26544bf83ac865b2a5c1968379132a0eb21a2c34506f20d741aa43c3880a2a821e0c7270d3e1c021dfc7290e5a2ac21d9c1f307650ee676b846f1db10ece24a8467094a13321d1ca05090d0e8645e8b2f11750e7644c88a711150e6e0b484de872b22245ac888687273cb40fa8f2e872305040a486f6871f163c1bf438d8ede1db40df436991ea0da21c5c8c313e2222a1c0c661167a198a1bfc8150c1619821beca6915610dee3b48767037d0d561aa8a9686f32a5c3f9860b0c8d0dce58783ac86e31aec0df436991e606fa1afca9b0f422d343cc435d900605bc106435b93ee27fc550840509110d6638c8b470e350d5e46088c315610d563238b3d0c890d3e4ca897f075d08564018214869b1be45a386f68693298c5338ab0868f27fc1518b1909110d164c68a9e868706ac0ec4341916a2d64459432d952e1fcc19642a393ee27fc1518aa0867f211c52989d085e30bc454f433d91f61da430985b88677117c57e8460867327dc550433791f206fa19ac76515490cce0fa852e81f703ec3598aa08663) (ReplayFast.packedGroup 6 0x335214ac24919a509c6124800b19b1092e1388cba84931a3c14a82c1054e092c1248c848d1f09c4660468d84e232f2145cf3905150e4e795839280773c6c01d468b9e3200ea2cdcf170b351a2678a859a865b3bcc196454d9de20cb22a2ceed0a9914d6775853485ab3a3c16a42d39d1a0b4a216ce8b085a151474b442d885a3a8a340cdf50cbf14f46ef42bb9b520aea15bcda5056d0a6e6d1829a8a93368414d45479b3a0a6229ec2c50a8e15246cd853d1b6115262a48dc48a8f151c6e942559ad60952148cd69052109e66b382788acb359413c454b9ac209ca162c65b058a152c6af85651ae1152e2a58d7e8cb7352432ccd350cab347c329cd090c9f33d4326ccdf056b332414bc23519690a3e62c8250846b150c11a82b5052e31ec62b828e846b08d46544543988614fe60c8c2e848f2ea412342d9974e091a145c2d9051614fc7a1428b85163d2a16cc2d90a8614fc7a0454385163d22196c32d1e0e150c77e432d865a3c422a6c54d1e0a150c77d454d865a3c3a29ac5351e06150c77c4535865a3c3216ac2d50a8a3a6a16ac42d1d4d0b4e16985451d310b4e2168ea4858f0b1c2a28e94858f10b475042bb85760b1c29e8dbc858f15246e642bb8a8e376a15bc2b7057614f46dc42bb8a92372a15bc5471bb10a6e14d82b70a7a36d215bc5491b910a6e2a38dd685330a6414d853d1b650a6e2a48dc68533151c6ea425584aa0a642b28d788533152c6c3429185aa0a442b28d768523152c6c2427985a609e42b28d7484f3152c6c14273858e09cc2b28d7284e7152c6c0427184e20aec1258c81053509c611a8cac84a3094415b8299052231f2128c2351955091e13c8535048e09cc12882710a99192e77f84b31e010b8e4db86a70eba179a082caa50a3a0b8a079c1df025a0414079455f9cba397c27d855e8c932a7c52985948b7307742df85b88c8f2a7c4a1853280df077403a806e8c8b145c2ab4541935a254c1d845318e5614c228ac1db0a2911560ef8454896b0774048806e82cf07740b343ed83be04ac08380f2869f2a5c308834e801300241f6440b935a102a243c1dd06f108e60c1823885f30be455243eb890e2a8a026c4b500120fac2a0402f805e01341b74641952e192459982ea8c7f083456f82108c7b20840048a0313562a2a26dc4db154902b60f180ac8c6f136c55244d389a62a92317c79f153518b63cd8a9a8c571e7454d46298f322a6a303c001106518160f98a0a8c07274c550460183ea29e229cc1f70a71032e0658a968bff191c54b45fd8c8a2a5a2fdc649152d17e60f186048bef247454f45f592322a7a088c10f0221095e000825684df024c13745f392362a7a2d4c0030b5117c60ef80f28bdb079c36945eb83ba01ba067c0cf152d031e0638a968193032454b40cd819a2a5a01ac1db006911262248aa0888b11145504447888e2a82094c1e70251123e2478aa289131224551448b89162a8a2f3c1df0d3907160e28a9a838f071c54d41c983922a6a2f0c4911545176e4ea8aa08bb3275c55045d393b22a822e8c1f7150d173e51e8aa48b8f290455245bb80122a2a2dbca39154916d64e78aa08b67290c55245b1947e2a922d7ca3b1549135626a8aa4852707742dc427b80121502125c29304f6317462f81fb049609ec62e8c530cee3152125ca9718823114618824b0173305405c8c1684f7310413d42b185620ae40de45ad879a25dc1d745ab95060eaa2d3ccdb0e5e337219fc33f154116964d088711175168e20481bc8b4300242a0456983b621cc2c685688b3f25144a68ab08b3b123c551454d8a9a2eea13dc27b189100ee01d8f228b3700ec7904247848e2f9a29ac53517ed166654f8847131e245a2cbc1a515ae06a22caca9f079a1646423891e85df381c1778e088afb34c43d68d328adb397449e8e5e8acf20542c187228acb35bc0c18d6c8ac734fc6a08d311a6634945788d1c8ac3381c4638e088abf251c558455d812602442adc797153515661d58ad10769155e14284628aab0bcc26f45539546105425884868a5f0c1c29781d88aa30ec457f83aa890f123c58084868a9f24e449a8ab087d3237447082f785ee2a9218bcaa104ce11ac222428d952e033c56180ca8513148c0e042759536073c0e44253953617a418b42318ae622220c1c231103e2a6a0c0c183030206f2127c5e90cc1090e1f48aa4848303ec0d1423d81c203a44434203927a2a7a060c1db0ad1028e47388e3037d002e2a78551040608f41248c8704820a2413a800b0146090c1278c6518ce094c1468c17182a31546298be317ca03043158a96851b2fac601828d182e31543298bf4851b30445fe8c0f184a30e46208c4c84eb09d460f828d03f630d2144c28d03f60a2461c8c4f0016319a2a8c2351961153e6598cc2852b08d46574249852a153c13d8c4f04920a2461d454f98c609ec6208c4884f7092461b8c3504a6092e11f8c1a849308fc13a8c20847f09ec2a785510492092c2a6823e8aa3091c5f4454f8a6a2fe22a6cbb70b262ee22a5cd7b000e35f22a4cdc1000a370a2a3cdcf10ea37422a2ce91135a3a4a2a1c54315423bdc4fc8ef48a873bd41fa8ef6807700ec78f84f11e3900ee01d8aa48a7f3cf40fb8f3e85173d140048f46851309d4612828b0a6a090c6004275851214fc12382748a7f14d45fe424797c6))) (q (q (ReplayFast.packedGroup 6 0x25161dc8ede9283043c2938915850e245249fc1190202198a49ecd310f6e34ca495ce3d1ca2399a128c5e30ab508fe78988d283f708fc0fd825085b315fc2bd80c6848f0b642bf8246924737946fd402f8ffa09aa015c0cb018e00bc01581c2923f3b5c4f58ed8923b032c01580c6923739741c48e5e923331e407d8c76922f3aec7654915906e1172489c7bb03b12446153868e8e77336c39d8cdc921f341c687490389de137a0d3c9ad034e17742c789030cc5238e69887bb1a652266087828711c5069e54f830703b2226445e41239cba069c72f411b8246046c2f9490d8c56052c2ad49058bba198a481c119110923fe246811d097523f6324811d0b3123de141845891eb20e430348e38a1e11a422e417782ee05e40de48e182d605b40de48db916e2d5c45c48d78b0a22da46ac57913fe20aa469cec707721b3c7678edf10952346742873d1d0d23366cb88491b3120de23488369193211c4ed421b8446086c557469f8d3e179a427ca6b0bd2094c0a5862a8d8f1b1c38786c91cfa1b2c169884e91472a94451851709a522b641f8891032e1232455c1d90a5e20fc453cb29111d228e0b78aa4913f26b42c788b6913320fc0c3848c910b045c2f948818e4e1c8c38d86db074509e6260827890ff17140df486d98aa314c06b80dd038521ae2f381be90d3076417688511265219e72a8e6a81d703ac06f872280e301c42f548659cd639f2431caa305661f7a430c1310415217e39e83970a59217625785e081c30384055866290b72104446485993ee0c1242bc849097521565a086fa909f1b3c758884b1d7e3b3c76f484b8a9a15141c98689054e0fbc34748438d621bda13ccd0f1a4a09e241bc467155d20d606f80e90cc520ce3d481d8906308cc557482f8daa1b640df482d9a1e3492296c8c5012e02641d08587116e28142f089ff0a5920ae4458b51111920a62e28292904f2a8c25887ec904b1ea431548238ae606fa255c46709561182410c9a70bd2163c3304153893a054c2e9481f95361ae43d3862e903b05640a6862e903719ac59c866481cb2224072889088872a7c17882ed0b96110a40bc66f0bbe199a405ca9f108e298425d47df8fbe2a8a403c57b13ee22223ffc5e505251fde54b898d0af62a5c2e687fd0bfd1fb65518131089d1f7e09884b9089d1f1610d82290421141e3f987c489e7141c27943c9953e29842cc42dd85ba0f1c33783c88faf134c28e8a9a8fab02c405a81bc8fa7071456c81c68fa306fc3d880c08f97024c33047c98fde1f1636b87e88f8706dc55847bf896612bc45947bd8ede1e743cd838c8f7304dc09c82628f6b21142da44f194a62a94278816909b11ece2b880c081ff2a6c0e880ff03951ec637186e1037d1b9637284888f5f024c33047a5906e213430347a194021cb438e479f845a085a281c8b3116e0614281479d8dbe1b740df479b8ae603023ccc403080206f23cbc1070be11d1618e80b10e89023e54d81d3011e07123c3ca9f0b8a29843ba477f8226047c3334775953e211c384476b952e172433782fa8bb317640c7849c8ec320ec303475b89361d223aac21d016e058c10b45b98bae16e23a5c41707fa10445508a550b5d09161228a9683972a6c0e48acd03951d0e15480b50e851d262448ae10bc1168e20385a28e8f0a0c12b441b90222a6a20cc41b083206f23a2c09102cf01d40b34743807a04d401a47418c360a4a39ec98f153d1cd615e82bf03791c5e4bb8a9e8e2b26d44db81be8e2726d442986068e1f39b4728870b9c6638f2384ca9f12ee12ea382c49b15460ff4134430d88d2143c23141f792fa07dc3ff830c8537148c084845884f3193c34c8d3d0cb209546a782790a8e1ab4694829b1bce196c35e8d3f0a96384c340842f1aa6389c71f8291056e37a46ff8e151c5639043618e570d9239ac3658e7d0d9e0b4c2a68eb107263afc1608ecf05163b7c1f785450d111bc675c8ec8858f3ab474482c68dd7398c73a46e99c72394a348ce391c991a067068e228cbf09cc6fb465b9bc237da2a5cde11bf90a6e2a5829a8a8f152c2a346599a6e352a32acd371aa1194e15a8d208c9f342c690464d9a16349a14bc29719ed175665b8cd0846b08d4665453d996e332a162c2990d02383a14cc2730cbe37e2139c53d04e60a641628d9e8a7b14f46f142738a8609cc32d8d628a8714fc32c8d4c8a7f14a432a8d388a530ad43298d22856b0ad43278d0c856b0a5c3268cf8852f0a3c15a8ce2851f08d414b8ccc846b0a3c11a8cb885470a8c551437991ea17040ee875f0bca0de222bc1df136e1db422b43f38ffe07dc4c589fd14be2a1a196ca850ba9011e1f9804683df14a40f7423f847e1a42128c23f188a09442a18c5a851f08fc147853f188d00ee196803a8d170cb4345454d8a9a1a2a373ced51dc91b4e7698ee48da33b5477146cf9da63b8a366ceb31d891b2e7598ec28d933a0416a46c79cb639c2362ce591ce11b0e72d8e6e8d83396473746bf9c5e391a35ece031c311ade7028e188d67380c70d46af9c0a386a356c2bb1bd909566ab82548d3b356412a469b9a5e350a34ccd2d1a851a5e6978d448d2b340c68b46939a0a3462138c27119dd002e676800b19ad1a46622828e847f1a4411f8c1c8d233064619428b9e6e0a2a347cf3505150b0679b8f3a854f3cd479d42498492) (ReplayFast.packedGroup 6 0x150e4d182470a85292e12389a30a7e352a14bc9a3048e0a5a147c9a3048e0a3a0fdc9a3048e07ea15ac9a3048e0ad4693469584e21a522a6c64b0a9900ee325803a8d17192c34545458c961512366c9af0d991b2e4d786ca85a7234416942d591a23a0c16a4a43935e3aba520c9af1d6128fe3088615037d21264248a9e825f04242f8412b825604bc0de4a3d952e02dc51dca97078e247251cca9f037e281c41c84ba946704dc09c81bc945b12fc69f4a158136160c27647d78a6215d439587d694170f941d54a098bea2d442f94a0791d223ac0df49ff8e021f5e5a186fa8ee31d8c3b887d693f32a8c25c8135089d071e0c18819038d0aae69881e91a650a9615282ab037927ce10e863e8cef315433b8c528173305460b80b90c1e2a5a4f6c0fb0d6206a24ecc8150e45275e38a8993037d2756098822d0425274e7708ec71d9527462b789cf8ffa1be24e6ced711fa3b624e5c24713460a3c26085a69393122458c848a8b03020c25d40cd952e032456280cc8ad716042b580c0938b0bbc6fd8ddd1bc926fe408876304a126ee4378873037d26e605b821d0c7d26ce15489b1878e0dce1b983ae93272a84529883d093909c64d18cb3132609c24d7caa31d52105c75549a398ee03ec63c464b8c962a8a466c8cd153d265e4ca8a969327092c12449898c3a178c149407d88b2117403e883692f318842c4879a92330a14025c4af08b100960258025006923f64f589e903b123061ef83b6915b18842c480c0914720ec24e40a581de02940df485f850a0f941ba48258c3a18840df4693915a2a7a062c0c501ce198a33dc6670186198229dca6b0a4a0dd2243ca9b0bba2092240c6730cea2ac21fac66f0bba19aa1cbcb3309190d960cb818b0be90d360ec858509d90a5633785dd0ccd09e62f18486847f27e40d3422193ee1ac41a641a787ea2a820a0c88b0316222208ac28104ad04462c280378bd20e02005c8a31546069c00580370222045409b87450e69045605b821d0419044605b87c50ab20eb41ef83e707962a7c2c78a53154208743a2820d026e1b6c09c81bd0a4620dc141846308ba043c19140379546002c01b8111026e1d1439a4111816e069c10e820c8087052c38d4037816e2a8c0d3800b10c21f144c38559075a217c4d683df07ce0f1c1e58a9f0b1e1cf41be88570e4e22040878141029a148c10e820d0db6140c25985e108b211844ff8287106e1bf42da88830741002e55180b7034e228c33d82bf055204440058003118a15e408a8131026e12042418735008e010c1d88a9f0e7a294c447884909e614ea005c1110cf6069c4518e1f1546261c154856111a2377415f8a9b006e346c05b8cb31be2192c7748247182a3aa46798e731a8e045409881370db6120c662873512fa169c005804307622a7c719873d119a048c52c8a5310ae341c5508eb711c6088410e891900de01d434a83b90b2e092c14a80930f76333c6748c410c56339467f8ec703f628345098cfb1a2614f47898278808702dc1cb858f043a010a08ac0b7043a0832088c67b034e044455180b7055215e44628003153e20ac4fb8aa1022a04c409b86db09061cd42c3872b0e46043c0238070822b02dc10e820c82232a8c4c380b7034e2a6c46081310db625f466285a7001619ec09b8735055215844688ddd114600dc68d8cb31be2192c7748247182a3aa46798e731c3e351c0888aa3118204c405b81a70cf604dc39a848305520afc1cb821d0b1e010a088c3b1043a2a7c719873d1ab62334091885711c6046c48c806f04960a540498ccf19d218ac6208ce519fe149453581fb19f61a4c724853d1a2a1a642608d2904aa344469f86ad1a4a354c35e8d3b052210bc6a782b70d8215946f486c90a9237fc6f28e151bf638ac7088e411c4e395471e8e6b1ca239f473382d31cf23ac421686cd1d5e3b0447e8aa1120608fa038c4cf0675011e0468070808726b4037807501260d941b082d90cc60e0423184590626031c02c811101ba010c0238114918302dc0d3821d0419221627084de8cf72a6c55180b7034e261c4518559075a217c4d683c7153e1cf433d8a4f1492087431f820d0db6163c3d0897910ae1774284866314d219e233dc0b7075a0f1c39e8a9f0ab226b45518987034e217c54d821d0c7e163c4bc837d10ad19e633d867915610df649f8884834f058c5518987034e217c15e82bf11c1069e45181a715362a8c1be813911820af447048c1826204e405b8559075a26b41e38a9f0b1e1cf44bc885711c2045c49f8747109217da1becaa306fa0af415f88e086fb2a6c55180b70ab20eb4413844f135a0f1c2598a9f0b1e227c1a3873d149e25e446188c10a5e177428486630cf20df242fc0b70ab2217c1d649878566260e1f28558834f2a8c0d382bd057e23824c0c7270d721c8a42dc30710b607624bec72711571ae41324857860e22aa363ce271c8639543634841860e07644208890834f2a6c55180b70ab20eb44d683e5078e2a7c39e885f12fa163c0d38a050746178409c89ff11c214bc3a3893f10ad25f654d8aa3104e163c4bcc6b91101217e1e389ad10bd25d60878264914f229c4484967896622da4b0c8c511a9257e28c84de84bf1c9c354825f16521c024abc495155d2186116886092ab044c08f8662922b148c48a49538e4e07624a6c7290e39)) (q (ReplayFast.packedGroup 6 0x381c4678e0896d312fc69d4b679d6a3aea53bc47714ed208640c882096bb13ac29c4b5b8a5a215a380c70116521bfa5acc1830e452d0e5a185e696af1fac3fa8ab096ab161c395871c951b2a3454f47c995061d643e44b5191fa2a1253bc47514ed016602c84628d9b1b3429e4b4b8bca1982546ca8d05e12c1e54f8937160d2d0e087804a96831c9c37e4b3b810a022436a86a50d762cca545c10b15152c960ea81cf155d1d763ae875f037d132670384c91c111dae35487a70e4e17b21e8c3d907a1137654b84dd164a1daa466cd5d044e356a124c8cd04922b8c6674249849233a2571ccdb19ba2b8c6624b379c3e0c7c70e46158c2a1eca599c71510d52cc633e868303b12cae0b28415025d1c5e38b88908837060c10b83e302c6106a591c5e90cf52c861db83cb077a2aba13bc27704ad2176208885c808b186c30f81be808325ac43a83ac805b0104022802d01592c7e0988216963b060c2c7871c889b11341074b1b91c2083258bc8390146181a3cfc1630f3d2c4e0c1822d0c552c4630587e8961b1f4c585ce671cd215b4724869096131c9c35586fe960f21143734b05878a2aba581c21d016e083226ec4dd152d2c0605b89b289bb172433784dc95fb104c20a8738806f269c01b4acd91ca2b32578cd3103ca34ca56acaa1159b294c3da469b954a13bc55c46978d361a5c6988d331a5234745788d1a94eb132c2694a6d9542295424e45fb92ee23944b841198bf604642ff47c3843a05bc10b41b983721f0a26dc4f314a6136a520c011002e098c13f83e506d51ed655285af169a16ca3a4ca8304191bce07b83ec8d9b310405c81fa85eb2a8439687290de61c9c17a81d913c61ed2365caa30e9209a42f084b30a051a3634686cc85ab0b54366456585aa1b2a2a4c5650a9123361248cea8d9b2904366442d94823b0215dc42d1cc639ea15bc2b7119a0aec6f74a43856e37aa401c2b71bd110b62168a4285a739fc169473981762b3239bca9f02461ce439b855e844f089c4018a96942b005456a48d181162342504c21d11c208424ebc9d71541281610e80b702621e7a4dfc8e514e925e636c897891e3026450a489f954628141fe85e0909f213c54d47ff87ca227a389c8f30e251d5e3ab85c50e811d6e55182a90eb51246259849089af162426b479791e21ffa2b4c8f914d914162b9856888e73b5c76c850508e512d620a8796872f282454f417982f202ec18e84b486cb26fc54d418b83162a7c0cb839706c9100620083190506146a57dc7570bae16f43a047058e0a2a8a136c08304d917562a385d495f3060c408820e95ef29642d84af5882610540de4af38eb216ba53aca8314e92bbe2bb888e95db294c5524aeb8e2a173a574c61915cf203c3b2850695cb126c2444ae19cfa0b4a56fc58f0e312b6e027803495b3087c10c8aae95ab106408a4ad38b1a140a568c18304152b2635d8ac8959b02f40de4acb91ba2a92564c6a70bcd2b1e395871e92bf039c06187228d3f1ad434f440f82f6257a0d2c21d03491036206840f03792b1605d85ea900f211c40340318d1a1b2a016c02d00620692561ca9700f60a324f0ce670fa7290c73c842c867b278476c405199b60cf466e40498fa62a6a022c04500a20692020c04100920692560ca9705f62c9426e49538e56254a55fc8110fd12af6010801f10da19dc54b4a5d94ba174255dce5510cb219416946eb9c0e2c1c70442c78dd60b1a10ac87904292ae655284d5162218da55bc9a10b1e22da55ac9a10cc12ace4d0897b12e118b63158b450c59035641b80d501b6133a556ca9b1a3615f46928d3a939f15ec4e74aab8962117c57e8a88955302ec39a4aa794d62a6a0d9c1d1036501ae22c806b08c12a5655086ab093923b605b89f28e431c9c35c872089b72a9428c816909b50ab647688f1037d00f609c800d055a00f454a49578932255a2b1cd410ac6346c6924a9d84262b3c1054a9988261d1a54ac1bd099a00d2549c58d0db22a462b780c0927b24f447181d888e711cc55745698db215a228aca9712fe15ec2fd44d78db2145223dca9b0a46135a229ced71db211ec22943d187a22aba547ca411d7d2a362e481d8951712c422c4a8989621182543c0830e111e5e0968796950b03ec2da4a798b8620f40df46039022156a122c6031541020e041824494ef23f400181c294eb1d6452c8a448c07180c5a185d294e7000c1c281c294e32a7c41e8a53091929b64da88770ec1297e01f81c291472a840df87151145296e2b08e1081cb22440728a57832e07623ffc61d0ffd0326063804101912536406894c94a32a940bd82e689d319bc27449d38cca2cdc334405b8342016c0d249af821e117207ec58f0cc903d607a80fd0be11f2640a87c8934731040fd46df8c3e1b7c46dc58b0f35234e0f381d891a31c543b0484b9402230c46d46e7953e0e5c2fa464b8c963b4437389d310951b1e32588d1135e385c7158e110d8d1b2632588d28d1b234436442c7935e234416345358c9614d2216c8d10859151e4d1868c84e723342a342479346233412382731bf9152646685488a7f268c123853f1aa10ade46682b68d5b2334356424b9346092a124c9a304910a664d188cd048e0a6232fc2471346233432f46539346091c32945299346091c29442c5848e268c46682c51c4508d612389a30469) (ReplayFast.packedGroup 6 0x2f3a61bcc311a753056291828507ca30541578b9892070a144814c35860e2ada4acc819079d166e1be895902190fbe01d85350726166c16083ef051530ce41f894b171d1d5e2f18756911f20fc45f888e986315f468e4c27984e09ca617c005166124ae49587d2985310b47674c2798161962612c58513a5296e5e78a5a984737ec6094c21955a12fc69d4c1f954a0ffc46c4c1d934220942fd4c1b9cba397c1c1c383070e2aba363cdf10ac21b1a46cc8d91549090e55285170485051e0a38cc481b3036406a45639cd638f45708e5105aa27842b148d39aa60a42152c0bd04c60a9223aced708ea3b621c4c38911a5128e14a84e9094530666728bca8e771cec49e42a581761ce415287469733098c5cc4c1789ca137a60ac28504c604545cc47518b8a1d42609ce11179d26c614f89b083cf3154629886d1296079c59842fd85fa2c92608c53d0981262671e8e508ea31d444c44c0f89823442606c81515bd302e260864e9813397472f891b11a52cb62ee8b2c980f166c1f7440d8a3a1032602cde71bf5234e4a888d297732ee40e24c039ca230067088bcf1c792f465298bd0977f0794002893c8d8f37ec3634aad9a22346c5568d25177d2ffe6a7854897fb13046888d2497f730ac54b8c410cee194a13fc27f04ad136628684e509b1240e01982da881b103448145438a8609ca5fcc80f12f92fde4238a5311fd2fd676b81e31db12fce39386ab0df92fc62c3871c97df38fc7288b0b1c652fb602281bf0b1603025f5c31b078e02dc1db4be9879614e2340c65b0d012f9e0c3817f09192f964a1848c8e9f1d3c3a881be97c724ec1cb4bd78306002a5c3c3df170d01861058061041926564ca8b0f17ad2f8607b85f097bf15d433886408bcf1aec2f34445888a2a82173c31b05cd2f762748640932b26544bd83ac97b726b414a4bd98b1a03025ebc99512f60eba5e3c5cd178d1a2605e88e0870b00ec2cd8688869b39741c28e5e852b0a541a64bd581360d325e9c8ff060d29ce72e8e5f123629cc09142798b8609e25e8c84709752d9e5838a8c967320f438942c5902a0b12596c09f013a13a43358b2d0529079669881e51a652cde27488f10b062ce433542438636090a061c0c301ce1c72094c1030251010e0aa804295af098c1d54a0b863e2394505411b831a046c0ec49cb931a28e232fc65f0d01244672e83831cbd23362c78432917b22e459688bc8be724a42f947b38b161eca364c75104f11a261c983ef1221139e34483ee89c313842738aae8c970c6c4c345638ac610b432586c916cd1b1e59b85630d8d02e656b80b913951a0659b8680848f2b5c05c88cd048d14fe05c8ad70a7d1afe59b86be885f2cdc217465f81722b5c32f465381722b5c329452981722b5c2944235817208d22a1c0b915ae150a525c0b915ae292a14bc0b915ae0a5a147c0b9051d07ee05c81fa89832b5c26042b595ae02e415a469595ae1a52138cad704e2340c68c43938ac60e4a1f7c56307dd2f3e59b8e26979b2b5c67f4bcb95ae33ea5e4cb371c5502365828aaf07be0ed2039c08d00e62b125e3c98d101520ce2518666902f1e9c41942c58c16269c40b834c85332b5c59b80b905321a0437582c4978b12fc68d41e388ea078c47e4bc3821e2462093c127027e12725e0c007155d2efe69e8d070c9d2ef65298a9e9517148c54546a78d4e29b25ddc58f021a140a0f0c1e1155d195632a85489773043c38c4af3954a29545794bb789e610dc42385d2976b10cc3fd4bb3934203f25d8c5e30ff5072e54d810b03952ebe4238b8e95ef2a944728af68dd737c437545639e4a149479342fb9a56158a175c2fb164e0baa0f2c1e903ca070a46cc16f0d3517ce54f88d912f617ca56bccf102e233ca516ca9b1a3a34a45164449816e0f1c1d6444588922b5c2224bad8366165a5d5c51d172d2ea62d1848890fb2a3c76747fb90f621f40df451589021fec28a4ba78cb209ca549c61710fa2a4a5d2c5a3146612225d1cc5518a61a1c3428ab0974308fc2454b9f954610143ad42ad837e0ab43034b9d81ee03ca5cdc0b9188219dc14749a38172268a5b4cd111a4a2da22f7c8031bfd0cb619685ee973306f4048836a972f101418d8902972b101434d4b938b4617825c8ca9f075e0eac4c7831f09192e3e54f8977091925e643c8978971b2a8c24d84050bc11e7e098879e9717020c2fa4a79953e1b9c53c84c297132dfc54d4b87877a0eba18bcaa104ce0c5c56b8448960b0eec58248d3870a252c4694b858a9234ec6a74549919a1522139c8cd04e50a4646682908d3b233434e4255919a095214cc8cd0531197e466865e858b23341624b83850a0e82523ca4709012ace3068ab28e37053438d4b818c1a25fc4b848d391a6070a4b3c4af12cd2dfe116820a96fb02dc54b860f10412dee4d0850285c71aec171403386ea00cc1b545ff952e26342bd85fe96f32a9452c88dd0b9d2dde4dd882a96eb0acc25c845096e7182c3f887e8888f2a8407c846d088d2dc62b68e48921f34fc2b1857d121d2dbe48d81230006133a485caa50eca2a0453485b08a5f0c1c29785791055241e08e890b120e039223bc4ef0a2e0c6c0b784de88eb11d423b81c2882f105c5514b6d8b121852563c587158d048611f849b02412b3e4ea8acf10c12b4e43e8ad296d7163c40a8148919f)))) (q (q (ReplayFast.packedGroup 6 0x1fd6408876516211d0e4318417152e2a8421a803500d21fd454d841508261d0a3facacd160109fe18c827e8fbf10bc36045d1933a1fec4b8443588221f7a0cdc9f51321055e2e18ac0823322bc5d84035954227dc4238035152e26342bd88870fe60d3c305811902ae10444314157954a294c0cd89b5060e1e740ab4035954227dc01a8977108e08c40348863082e10d42088862886b2a9452988cb0b5e0e342b48c66806b2a84423843513060c6420a8034886b260c18c831d18f90b2e3fa85d0826b08ac418412d8b961a3a034cc9100d22dd409a812d04c501a664a8435154a32444fc8069082a0c741318c7b09720acc24583e5009e0a141728417152e1fcc30582cb033527e664882b3097227e4227812d04c532566488c9500d210d45528a8305660ff420a8aa1108e00d264acc91056612e44fc844f025a098a342cc550d0a314a649c72b0df9324643182b3086a2a9454183e515fa0eaa0cdcaa1108e066a221ca5908852f764238a53055e03942b9871515290d1649c8344900f263440349b1847e178221ac41110c50b7616e89ad07690f4e54b860b0fe60f4c21a44398436085a21aca970fe62f72151c9f70d620cfa0cdca97033615ec320403589721f544c189b106e60c7413183cd18f6013c01a82a30afe0e52016c1b3005a070a0d1c439086a068a5cec16517392cfe3348b3f0cc51d0e3a287430379323e4c6857b072931865528a5318c12c463f98b10991b2a844fb86a5136e0cfa645c7fb1565036e0d980db16492a260858a88892704c4249498b8e2a09122e8c98b0ba10d1649a82ed0af20d120abcaa10d5616d40ab8702833715ec4c68aa114a627dc1228a95110e066c27445d194fa293c2e8423190f208c2644c7d5078e0eda643c23f0bc10c0622182ed060131ee09a8c7a918f0b9443888c7114d1cfe39f854e990b32cc6404c839dd2151237dc5750c82039c4ff4345868a1bea19ec33d1dad05d60ba806e82b32a8435581590b6900b603d802c8ad715ac0df4159829a056431449198a2e2462120c4f3048132062ea8c190b4d093e408824e98ff27ec2f04c7983a231e263ec4b913f2113c63dc12d037931e607c81a28e87013c3a148cf87ca0eda465c8e5063e260a359cdf10d7a1acc7038e09119e37fc4658803127a31de69d829087b71ea41ed4c3d900630f2363ce490d8d31d62f4862a98e7204414a43df877a0f7c1d84c7191c22c7a637caa515062bda259c4b3154531b670a86be98d738cc3484bfb98562a5c6208bfb0cee31a2480c9011c66397c2b14c69974e15f45c746c79bba15846f28e150d7e1b1a157c847111109fe157827e98cf21c444d8890978337c42b086809753397c1c38bc0951b0ef441b4571931a15c41ca40b5951a20fc37340b193660aa405880b5175131962c78ab498c721c438b4c618e2a1ed25f4c4ff17d10b062ee83f685170b04145470990721c2262fca83097931761de88c098b7163c4d38c51104210cc0224c598bc61982618c655186214fa62bc58f0219314640a86e10f6201145a54c45988a0d0230ac58d0c291c6e2da81570e352f8e2e58be2989f045c49f8396989b23fc072848c8087010c31745498132152225ec6230979312e73382d296d32da41694c49948637fa623ce6905a5311642987b090d71ec44354ab9800e2ac249dc5c91275205e2798a5315711a3e3a688170ef1073608781cc89ab13cc52984d4854f0a9c3474bb197622ad2621c5c30975030e06181d88e6731545988c528e631cc43998ab0987f07ec29e4c3d9bfe308670a8bcc980f0c6c60342f785e60bda29acebd1d963b842a2803b054e14d434745639bfe385435f86c10ac509d6114827496e71d345b94c078a2e134a378c58f103200da2b1cdfb179a304c72a85628a6b301c29a8edb1dba0ee475a86f08c9b341c687864d184130ce72b8e6a87df3b6c1f74b8f9a0e14a45d38bc503912cd64bb8b8f06032cd42fb42fd964a0c0417e4bc981260e3a29bc09d012e2a320f0cd311a6614dc0f04b179dae29dc76c43fb87ca0fea37ac5830e390bd60ec82ed0bf1038e37a80e305e921de43b8095162d1ece43986090f652cee0b78b028de702543b38b3a8d3b100c0b586f2807b0044007803c856f1a7415b425584aa0ada356c69d0d590e4e12a86ac85830e4c16042a787260a9a35fcbc90d7d30765e48e42979b2f24720424984922f32148cd5505212f2e6738bca85d308fc1744bf790e23072206c16908192e965d28aa296f32de45524a7594ea2a923b8c76f0ee12fbe6198a9e97a32f4454f44d989b22a925efcbdf152d2ede5fb8a9e975708fc5db447782d22eaa1ffc3ff08ed2db63718b6c90bb217455147c98c461f225bacb75154528560088a14959b2b345524b1d845a2c72468c08711a128160b18a048ea3239c3a846c98b821b225e3cbc7153d0bae1758a968d3f1b5434f46df90e61b7a59bcb3715592da65f78a9e8cb32da455642738cb209ca61dc075034130be62a8c53185e21b2301ca9b0bd2180a52ec0830bd5292e408867a9323264452e41c9949609ca0cac195039130de69d865490cb395c4324b37986e2da217ec2fd0365152604d8b368a7f14fc2a4493b927617da61cc4c10c9924ae719892a8cb3194c25f865896f31d745bc43858a8a14d41c24bc192222f042af4bcf9c26) (q (ReplayFast.packedGroup 6 0x137a111c2230a710ab60df885305591eae53087ab196b25244f1c9e30c012e064d088711701083e0c1880f041d32c611f84b3091d2bce38a8af28ec3214c3b04b318de606fa482c8bf060e2cc44824caf954a23a40274cad954a237402744938552124a655c2a9089132a64fb8a6c98cf319c5524ca5821e0fda651c4a9096e2aba638c2b307f5319e20882bd057e06044004c07954a239402748d7918a235a5c1c287170501c61fe807097c7269c1d04bdd8bea1b9c04180c696ff024c2f481c491eb26ec47a403784162dfc0c18037153529b65368aa091b32a9420288d8975f1e7437c4b9d952e182c3fb4b998a462e6220acaa3082a113a5b9c79917c12b6e4d08ada96c32a94208824285d71704175488d911a224213dc3e704f5175e1fe8a8a8b7b16f42eb829296b30a1414d40579536008400c816300ad2cde4d1834a86db0a141b64ad1813e02743994ac1897e238c54d46518c1617244c6866f0af61fcc32843dd8c1a267c1ee47d1837e16243e842d7935a0b5c1a049fd849232cc125494f878e253a4c1cbdd154125fe05b8c708f3708543cd493b9306130205aca9f131a02d2180c301153d02c60588aa2852f0a5c59b4303852e0c0a371c87110ea0eaa172c2e5154503fe30580fe8c2b1b8c30a48f992762a7a43bcbe3153d20066038aa48c5b20445b94537813e14da2ffcbaf153d15a655285c716c216ba2a0c62d153510fe21f8aa4859727f4165453f88122e720cdc80103351216043887687c30f342a040d981b239721b6c52306d90e7e2bf80c685b705dc43041918a460f8209dc875194a04ec54189a10c4617ec54f413b8a462a8c1d482bf057a05dc43082b310ea163c4d08caf027632bc55189a10b1e148c15f82bd02ee0e7c1d283a903220a1c4298b9906d604dc56887ae832332940458aa30566268404a88f903220b6c1438caa85b72a8c15f82bd073e32b46554191952e0b6c53d8a7f12fe021c657858f057e0af40bb88750a7e1efc2b48aa119521cd40bc80831582120454f8a49147104ee0c88caf1546163c29183a9057e0af40bb8861073e0e9414385ff0906121409b813b146611645cc8179021e21440418745152e25fc2bd8ac106aa19bc435895316b117fe14389a10b1e05dc10581831946319a0c8c5a5117e23140c888c5117e26842c7817710c204ec51981dd012205e43cd80830bfe060c0e38193042117fe2ff8cb1021a1ad40ec45ff8422089c50485ff153d0646105844d03061ebc633810d03b232d40ee85e30e6a1054084812f0322071265ac9a10b1e25e441781bf0d6a32c60c1810d164d32a61fe8137195132be55182bf057a0e7c3068a97195e32ac1438cac995f2a8c3068a97104a077c3a28734995b214c0bb8523173204dc5814b35966a2a7a655caa31342163c65282bf057a05dc43a87bf0ad22a841fe87450e6a28cc654c109025e1674653c4290675329655182bf057a05dc1d282f899471ebc497836a9943126c2f04c9f95b2084a262c849098a2a7a64ec7f31529326e551849b17492c2e55185af06bb105c1ae4a4d8cde2b02169cb0b05a5291e5268a4699331aac1264b2792a6099256eca33089d0cb643a8c3484df0cb413741018cde0404334486b844e1fcc10846a18d6a1a84435445f88c62b7422f4203918a16a206cce5f0405035627481d90bbe19a2069c0d501b2034c26749cf8d46273a446cb27111931c610e8c70992f1fcc36b87d6952b1b5c58445d995421ac452a85d893f71c5455248b5830e065c45a4343952a0d0c2e941a793f6069a61ac23f0911304636d848889a721c461a434b998a32cc2d38c1080b3016422c43298a4a29ac26942778696397212cc25904ed099e55081c304ce0ca2181cb3717fd0bfe54f89771542294c4fb8baf176e2f7217ece690fa507460e881d305fa0bfc18181c294db1ac45364c9588ba043c4354adb90e217ea14ec8710a5d04ae0de829d02562b6a487cd0f145a34ac487479b837e20943cd4c91875615643078a9698fb26b44cf83b098f320643068c678b1e2ad2094c1c3036604a2019c3e5050a00ca59bc9a30a8e333c60c8d11056a2cdc26047d5882a104c3ea4c318506104c5454be9908e27dc64683950ae6281a5e2c46f06752ea65528a8311ca16ba577c6d704bd1c0e2bd89f70e052ae6041839693f31d14595873493eb1d1439a494f931e31321c1c9470706253c55c499797523972245c4a9091526464628aee930714a461841c99a3a0722481c9a70bbe24ca473ca97131a0d3a457caa307fa1a7439a882690632a8c1fe84b1091d1e1e6ee8bc08e872a5c2e484348c9b2a7c4738786879b0f344cb45fd82da27ca29fc8c3140222e2260c9a30a8e333c60c853d0982193468385290a7e2f1432a45278af227fa283caf1185d00d61598034897327dc1574435952e26342bd85fc809f2a94529804e85cb04c424542db842a2e02144ca9b02160a22112c6df037d00b663c802c81ff20542834069893208945f44035806a0ff4431404f8e2a16ba01ac3e5086a2a945508a5310c6105c03487430b661ed454d85270b5e05c401a84b9050a1054209810b045a023c54d80ff03820b6c04882e5009e06f23a1c8630e8610d4552803500d20c7c46e88eb11d21e743fa8a9b02c608b407f83e509720a1420a84130a462e64481804f05c9) (ReplayFast.packedGroup 6 0x2124443453d934614f2381c5e90def269c33646c7932223142bb888a8d431cd42ac469b999e3062309c04518b206fa0abca9712f6184c0ab4085810a022404a876d0d41199e25989da86eb2a7c246898f17b901260248bb886df0dd41b789ad0f5d18ce04184c68c4b12cc25886d70e39176e114822f155d130e1e58a8c88f72a2422f845d021e0c5a20fc58f1356280c1a0441d90e2317a191c163043a084218bc4b315bd0a2618b81b2841334a469f420793be279455842018d721daa0c4cdf10ac2308a0b9c24d0e560352092caa3024a2a940b9841f083a1ce20b9c207100204960b98aa315fa080414484b3154605cc57e82090912080414484b10f62189440a858f021a199405b8a97098604bc19180c30a0605fc0c4832d024a02dc54b812f154226dc56441258bb60494564437f8c662a82144c0b7152e0824144844e86471ec457e8815016e2a5c56f882705132aa40ef8ac8840302dc54b820915462bf41c780930b1e205410382010bc62a6c144847b0a462aa428983a306b105ce05b8a970402081c00087390cce03fc00087390986057c0b9812f154226d440a80b7152e082410382010c4a1f945408aa315fa163c426837f0cca13b435c8323091e0fac11f8153111a230c5234667952e1d9423d8093071d195657e84888ca7341c25f85428c77025c31d44c389862bf4551463b81322f522b1c7650b8d0fe61fc8aa48987081c40084c3154608242b183a30b1e0d02319c0fb150a2d942ed4563954621d42b1858f0f7d158e2618875074202dc54b8aa3025e2a84104820704021894247823f0c2a230c45f8aa9071e077c1bf858f102a31cc2f183410cca1c540df8a03148e20ec0a944c384121222260c5250a3a171a211c2e715490dfe23d858f01260dfa0e0c0b7152e070421182090c4a2a8c40a854909120b144d3858f013e21441a0832b10ea0e8a244caa3095e0acc22743698c7618cc26141c183822a6c5be41c1838202dc54b41c1884604bc5508209038202ec55189a70b1e20541c785e506d2209c22783a3029212bc6224369954621d439a8b6d03be06fc38a83690ec10bde2bd86f683832a9428c8423040e080405e82f716fa04244d38bc903810bde17b8aa488631aac381442395fa2a8a210c6751332199a204c653097e19521d4c42108460682097c12f1546101c2048738865f2634197412f8f3a02dc61589a30a8e09241388a970cee1a6c7748aa30772122443a8209040e18941d482a915520acc6208e731bba37c42b0858f190a345434b88e7166e205468882fb0d5a1af407b85f1025e043c54d8aad0522200c1ff8f130862331465985a70dae0d64573898109821c8c5018a7d0e6e37746f285611be237fc7638e490ac61b1c71a88071d6d10c62188a9e91cf2a8c1f688310962041c653479d954612241048207016e2aa454b86f1167e2a6a34dc2070d35180e54d87650c0512262448a9e8e7f1b744e7431186221cfa244c0b704122a8c2448c3509360f4e54b87f30af6239c4c68c8f066220fc3ce83d295cb2b945514b49850e117a59fc0f7025d2cf64fb85b484431fbc11040c396d6030a58dc09302ab20543118c64829f053c0aa8778959306fc4dd861493b71b6c227488b96a6222a074c10d0cca03a40ec45e7905e179a4dfc6b1175d2416081846092030ff42ce484196921bda233c4a508ce117a33ec67d0d06216a3e3c8750ff60dca3e0c9ad13420ec208bc117127e13f2127c9a7049d191647f848d12920762317c4af082219121fcc51707f1044e31781130ab51c7e31189a1021919662c781168ae32a8c0988b74886b07644a980df0e3d10c605b80bf0fed06d60da8aa2869708b414441b991c22c0a0dac1b511ca2c0418941b5988207ec2a3824904e206d46a388dd1c92239473988e9063e37744fb88470626261c0dc8df102e228dc3a9875d0ac23c4c54d8d1d0ae632cc567839519020d2c68a86590d2e28b4774829117fe0e4c4018de50d7a24020dcc84713ee2394474831f11d61ac405b81b9057a0a0c2098a9906e60f341ca8573140e1c546468431105e2b245998a9b021e148c22e41b9836a06e451980b711d223ac21a80b7043a113221aca9b0de606fc0ed821d16350c4e54b87f70ffa173459e843483730c7c05b884713ee23a447581b90ae2162c2b98873072a20ac4c783e1105e2fcc3e08819120a0c4a3e0c745153506e642389f714aa1ac4475871513b6281c646846f07fa239418f88e9037215644178ac90b1e0c5454d810f0a460cec22e84b3050e0b5a0dcca55036a02dc50388eb0e2a32341fe884713ee1ac44ed846f11d208744178ac9062a2a6c087844d09060cea0dac8e5063e2e744c387c111d623a43ce87590d62295405b8cab13ee211c16586df067e276c5038b3307fa11bc087814d06762aac25988151592163c3d08b55153625342918c95050e0d0416b899b07c215640dc8875036a21023e0c8eb0e2a1b7a3a1c573097106d635887ef14aa1d642e587790f82047c3e38113137e27dc423874313b606d435889f7067e1fbc52a85cb013e025c3478a9b08ee2a8a0dac4f715020b2c18f8357108e27dc47488eb0f3a06d44d68b3f0b1d06d62ac8875114e1bfc0da852a997315ec11042b195460ac42274cb78b1e269c40c85e90cc526e60b789b8957f1d9455f45398302))) (q (q (ReplayFast.packedGroup 6 0x158432f49019a661edc69844c9812e026426447ad8f5a0d7a3eac83107fa10ac544474b8ac230821cdcaa314aa1d643ab88470e2a1d8c48083fd106210ac555839b021e0a1c22b8095037d1a3e1f587d5136517d654f84b1108e2a940da86b10fde29543ac8b0b0e962bcc15e82bf0b3a07742e281bd0bea1a3c08381ab155610ac59e40df8f0e1a42055c0df0156221a4f3ced71db20cf44e689e70cf10b063d482c0998311bc5554cbf90ea16b265ec10f0675237e2e288df072d32ee32d8e3c9833347460c8a9a997332bc2be8c76995f303c60b4ca998262dca221ca9f11ba110a4e2cc491389329e6f285d49833303c60c4ca1981e30e25ffcd0f17fd17565a985d4947f392455d40b19546126c05849cf8e6a11424d2c331139e28fa20cc5170832118a389c86f0e2516ee4d285ba948b205407e44f789ee029c5224c438e56159a613ca9b1a3a12fc61340d981b23aea5e6c645077d271661089c5179930666928bf9897e2e12293c9f71612254c29381d8977315b47248e508887110c54f4af395e62a92157c4b100e10a3614680cf177215fc15742eb8fe20baa445c88b1a0e243a59fcde5167d1bf64a981d90af21bf259ecb3d15412f2e04984a296b31b5c5fc4aef8fde2bba270c23f1061103e0bd840f0f8a138241dc9f71145152e6f3854a8e2720ec38940c38b1e030c07e4ae39dae279c76c4ad9856612bc2f046e198da0fc435f46898b4e30fc60545d598422f341f8c6eb1bf50dde54f88eb18850cbe11482e38432084a036c57b12f201b2082c183102a082a036c215065e06fa026c523050a12bc1fe846716b231a418682b3020a0f942f083d50932109c3dc813904fe30540bb81bd0e720fc4048840907560ddc1e6806d083a176c02682e2820b0acc14284af154a05ec563810485c72b6410840258272009214dc3fd095e0a8465042898f721222082caa508220a6c08241d38dc20b8a0e3c1d3099e0a220cec2130d120f8a0ccc5d518322f2c571853c818f06640ce80c68093071c0244c95974e169c6054c8598722e1457487d3897e307206cc7d301b2399a640ccb303f531d64238eb698e7104c140804a98d312bc22f48c993ee232262fc29d10ae233c4ff45f5953e29842fa49bf93ee26fa2cfc59f12a531664d18a2c988b1ff465c4c238a7a302a4dfc573137d2246423897711210b5e2c782d6983b346c605455b9536203c2ad4c179536347425f8bff9a4a31da4e5c9cb153d07ee0fd8c1917962b8c61f4bed96ee239a446c6951119095632789a30d2e28b412a4bcd9c2e2f325b9ce1718391afe70b86be9487385460e46af94861aba5a9ca431c01200e40186ae967f200c70042919a7a0a42574cd3d17fd27f64fe8d12951b27f468a427193fa09c2124c2491a25268e1248d148c9f092413840b98172193a47ac0b91a2117564d185d48a8f268c2a341fb83f61752467c23f09661782204c7b9119d0a5e14b84088e9f2a0c5a946dd8dba2a322f3c74f0bcd19163228a9e855b1fec1564095812a23d249dc01316e51f4602287d0900b0a5c49d46fb8df62a5a3f5ca8315d11fa636b88050fd61fa218ac6d506291a8e3518aa285cf0b9c55245bd8c3a16f218bc4b1062d05960b28b3e972b2e54552476399522a823a0c08b195d09e64758278810b26dc04247098bc61d8c3a042d789660b5a30ac8730c29030e08680c281472a7c4bc80a30e1206fa5eec417104d26fe3f789be911b1a5c446425591a60952446c88d04a92f5654d8d1d097e1a625bbc1fb0a8d28de54d8d1d097e0822445ca9b1a3615f41044719901e11e22a1c4b309621c62053c0a707fe3232286c8010bc107262868c16814f281c47485050392281c47589bb0a0a2a8c5ea80a717b907262858a96817f14a40e440a98a861e1a053c137014e02a42b988e5063e02fc4d68bed026e23945808573144628dc475881912fa0ffc5508b77108e0c1c44589f50a112dde5508c8d13ee2dda5f6ca9b0e8a11dc39a8aa1108e222a05fcb01017e2e7425c83ff15412f7650388eb1376141405f80a90ae623a410e816f17da08325eaca070a0a187c4dc4bcf9be237ec52d468798aa1a1c6294bc98636103a5dcc73d01952ebe1e382a9075d072663481c88abb15740374b9d879a25741d84b7d860e229a1e1c4f314a60f0c26f4b758042006410e81b300f6058c2cb4a4b808a292a5b6caa511ba29ac21f4b53882e10445664adb8c462a0c56d4b45882e0faa59bc1531899240629285170b9d1a8e25889008bcf06fc35185e695bb2b745514ae78822137a32dcc13179e1bac32d4ac7954604e42504aad9536206435d82529553000451947698c3a178c63242798ed209e2420c9f710b51bf642086fc954f26b44d083b49233043c20889188207040c236845c951b1db440a8b10948f2a9c27b49ff96aa2d1456349e5810e02044fb8573175d0c5635d8314908708fc24d8aa10ffa210a3dbc7b703ae2a6a4a3ce5d128e397a4d5c58f10321c0a4ccc8e100dd26462c185a88def163c37b48fb94d631d2262c261098a2a82473ccc50b4e1a6a446c90f11a5222e472831f016e32ac1d683cd0ae627dc1ca48518cea266c3344801894a12b455745bd91f616f23ceccb30ca51dae59b864e89a3105c29284d1087d1a9e3538aa08d6f15bc4ff46af8d5e1adc3758dfe8ec3) (ReplayFast.packedGroup 6 0x271675b8b2291f32b8475b86c313c2159401d48f59d8e3adc374870311ea39242b68b228093151c68382490da2351c446890f11a61fdc719842f153e343c6628cb30b4e14f46428049017602f45508ee9138a0aa42008c9a80932a7c2a38d0704921b444878d4711a638cc44687f7085e3ba46878cc5196614f42d38c8515662a841fe8a970b1e01242c7898d1c662acc55083b907fa1d2c7398eb7103209e41ac8ec7138a1ae435d849b055226ec60884d713fe281c0df812307fe213441c86c30faa076443388f91c91012654d8163138a126c15486a30bc2304409c84a5095a148c200837319360f141dd8091164a0122559caa1138a126c154889e938b3b1c3a58df1189239cc75b8ddd09522acc71e856d0d8630cc0188ae115420ffc56c40b585da02d2206c6cf18520d1476f840d13892ace7398aa107723adc1ff8ab2956329ec53f8ab098cf211c4fb8c8e8def182c40a86f6938b27141c24c659dbe0d141c2847713891bde2ef866f0ded2ec6534863c8ebf341c2d389cd18162b045d340d99d761d3452680d90ebd2dce1df8264866f18342c78a930de631e440c8bb113020cdc2f18295852a2514598c7150f49197e6f8865e949b3b1c369494595262cc229acec70a69040654b858f0c1a2684080454593c210b201dceb700762a82080ca970202293201dcebb0e9a25142a284e700760a9a5a2cc1113fd134e26986b906b12c8e361856518962b62368c54711cd10b657082d5085a30a42a68edf0da20a9a585caa514d62c2a516ca8d14591e663cc81bc931312a44c44b0b91ba16c2571ce3318792b667638aa11d6e0ee43d6476398922692360c6c10ec52b0e27382a685771e1c15d4047816e23840de8263008d2ace6f289470e1e1f523b1c0310e961d8a547c33d13a52a2e5718dfa9513206463242959342183414a45358da614d2245caa3092e122a1f7c87d1dbe151436189e100623aec2168ecb07dd29864cf8b2294bf0d9c72440cd819a2b0c52f4a4384b607624f2ccb3033127262408c2c8303039c05b8aa302620f5c15f82bd0302087431f49c59db63ad448b48db8c42236a2b5c8250ad526fe2b08a42934b158463642bb8d220aea06ccec71dc23b2c06c47d98d8630cc2b287d892771b0c61987d491eb1b143488565188e1eb246fce51099230023bcccb303f50d16369877886230d1435483110e011d7e2a6875e8ec71b3c433854d15c221f43b14811931e0eb201dc03b07721d0239fcebb0e7d1fde6f885610d7906266ee81888fc71b1472880310d321f663678ae10a9a21f41458edf0da11f560188ae10f5b1b3c43e87798a9a1d8e76f875f854e1b462a284e68577399c15d442d885a1b423a6c42d1da11d0654786d08e7f2a3c76847039cae39b2362ce550d891a6672a8e6c8c9f193c34c46958d2a1a6234bc64f0d2d09c613886968a9b3c4c2a6468b9e261a2a273cf1309cd0a4e04182928a432a0c55241c7838e2a82096c097025908de290823686a712b41a946a791be2a7a160c2c11535020604089be8b832b6455140958116025215cc00f12750ad62e082b4804b0ae401246a393922a8a14dc29b154516f636d8b4488071d7c2de416588060592308c0870e8117d64e2874a8b83066447a449387fa12c424945a1808e06f2287c28708b913e621786c289570f341e38742895337745b94469850e2a2a21cc7150d4d0e6e4d3834085ef269c45d42eb882e113a096c09f025906266f281891c79053e24d8eb4826b1614338870281cf2a8c07380f387fa2a842088aa5082e1d8c4238a9e81cf2a8c07382a9104d039e55180e701e6281454d40f381e61fbc35889e508722a8c0988a9f036a0e6a073c0f313ee10e452a87590d621fbc09a8a970af61cfc17b88270c22170417580e710ea053c3bc811f10b510e65518c67104d0cce11f848e82ef31dc61e413581e62a8c09881350a461f5209aca9b066605dc0978aa308721f64541813488732a8c54f833301e6211c3a68a6102621fbc35881b513ee0ffc58582a910ea0c144f285f486672364551421b892a12a42474177904e2a8c2588493152e03cc43a8807153d03ce55180f3066604c4116875481e703cc3058a9681e72a8c07982bf104d03ce5518aa1066610e461884f90a462a24234810b095612c411b822d025e05dc58f821b07be098c07b80f289f31fdc54f443995422a8c19984b1087112f64728ab2887304c409d845086670ccc54f43538a3e1682199ca9b08722a840978aa3097a1f8c4088135904e0afc15e81310d46125424c84b115361a74457897f11c2098c119822b00de0f7c09a88370126143c18684f915560d4c08787ad06651f8e5518aa102622a5c25884930fee15ec4c684e10fc6269225ec43911ca2a0c43889770979124e24d849297ab126c11f829c88732a8446c8aa2826b04d421c4237846e09ea571c3031bc92aee1388bd493cf30f455d433d867a2b8c12d89e6987b37746f885611879332640e85b4978b0ff45e2429d92ee0a725b9cde5031122e66208295185a0a3a39fcaa10d6229543f889f713ca1cfc451484d917e213445c42dd85ba0432387ce490e1e0fc472a49479c921b1472a8e33194d0fc652183f116e51cc627d89470e621cda3a5cdf118921d2a3ccc79911ed331e408861299870c6c18f87b495e7379c6fd8a5a8cbf)) (q (ReplayFast.packedGroup 6 0x3ad436a87ad13ae28ac0ab81210cea19cc10341fd8db61a8a0f9ca97041621ac36d86fa83172f9c0c583a0839b2a5c4bd8a79037e24e42408156829f1eb43f18eb4812324041558af1162e29cc2a240579546015c54b86f100ae2a7c01c8a53152e319c37982a90b1e206413c819306a6330c04886db0db22d1c41786a3140e31844d5883d047e125c24f816f0822145c57386e7048a054c24e89db09ca06ac37786ed095a023427486410c1e0182048cd071be22a7c6a38e330072015c72480911a3632cc54b854704921b4448788d31a1e331429e85a7190a1d2c44687f7085e3b1c6338bfb15e638f47288c491bce1c3c3798279032639cc5708353029e3ba440c858f055225f40e6860f15fa07f431483f515ca27fc75a89cd081907362c7805710321e844be8a9f0072294c54b8c670de609e40c9835319862ec4154819b132a0dcc2a883bb135a0f9c4ac8093043e029c0b7851715ce13940e6838b00c211ca0e6c8190a16144447889d3108a1914240414f84f600e402b86f3153e2a5c13c81931c9238cc6f88c671a0e1b446878cc5196614f46a385a7190a024468d85470492243c469874b111a1fdc21786c517f62bcc71e8e511892379c3878bb11032163c154819b14a6330c0a7821f014e05bc28b8ae709ca13ac0e681f30f42023436d82e2839b05bc28b8ae709d613941ff80bd0552073400b8137082a067425282190119073628b8afd0176183c39c82a5050621241b786e7048a0e0c23884a50831053e5298cc30de609e477481931ce63b1c40c8c6705520dcc1f18551078a0eec36d89ad07ce25640a7897d0bba1ed4474850b11e227340e6447389c61a8a1c5c001107a28cc52e84ba86a72a5c13c89b50e2a20bc3d9427b87ce0d4a10fc6f3152e09e452987b511d2281c41787b2839b048c2a2419391ca322a0a7c3e3026e02f4154816f0822145c2aa821109ca086427188010bc1024654b8a9f0072015c7248a531856151c68382490da2351c446890f11a61fdc719842f1be2343c6628cb30b4e319c379853d190a0aa4624874b012208bc1148c410cee09e405f8de715e61c3c71e8e51029e1b6c36c86a30e2a281c6308497093e330c64584110f0a2f220a7cec704f208a4117818318ce0aa40cd8a53066e39cc570838b0966128c314814f063e0c6c13181db18c1053e7748e7317620aa41b98551078a0eec4ac84730f2a1e443c684f704ca105c39885e1029e0fba048ca97153e00e402b8c670552058c1c584b30946024436d866715fa082a048c057152e2a7c01c80bd103225f41c58ee90a4612cc13d8a011d8e2ec433b858f18ce087c05e82a90a46058c24d889f0d96100439c81bd042205e4048858f1032064c0e68358843f3ad47198c2b0a8e341c12486d1121e351c4698d0f198a32cc29e85a7190a1d2c6f88c490552066c0b18e49111a1fdc217826318820cdc05f8e731bce2bcc3878e3d15c2394410f860f15fa0a942f08497093e0b344cb8aa7151e0fba10fce730552084443583730432087c3eb83bb08e610323c2c4e5011918a657e81fd074514de38a84f6894704dc20a440d82460fba1c5cbb104f220642c7819b0de6294c1ac86b90f221e4c3c2878b09ee26d4285882f0e3a128c4288cb5077d015e5518e331be22a5c54f803918ce2a6c25f8d471a0e30ac3688d0f1a3a34945c28cc5196614f42d38c2715e638f42a38249121e234c3a5816314a622343fb842f05520e2c7398c410b1e19dc32f86e90e062b8431488dd160e269c763805703060e042ef895313563ad458385df12a617942b68a9b0a4624a4373883d105e0994774810f138a0fba02bcec71c6637c454b8a9f0072319c54d84bf1a8e341c61586d11a1e34746928b85198a32cc29e85a7184e2bcc71e85470492223448788d30fee10bc3a5838b0cee310432f86e91ce618a42b689e10e062b8436182d50fc63ad44d38a5311ba2c1c2c782a900ae10343078ee907de247c47a8474881b015c05e8a5311ba2a6c4ca84fb0a6e005418c8b171dd210324e2c08f162d26ae1fe849b113e304438e48f58006035205ec139017a0f8a3f1ca9b0d96100439c84fa8d9704dc0b24629871639cc7198c2b0a8e341c12486d1121e351c4698a9b097e343c68e8d25170a1d2c6f88a97153e00e46628cb30a7a169c6138af31c7a22343fb842f0cee310432f86e90e062b8472486c50d220b5417e8ec718521b4c3148ec707723ba409a46299d6a3aec7658ee11dd214d41c282c71db6397472f891b12a22c5a28ac2c714e627dc355833e89f72a6c0b18211041628cc0bc809103260b821c5ca97153e23945c041359c9211dc362869105fa10b201cc039154501263818ae10fc62dc41f74039953e01242a38d0704921b446a3888d121e234c3fb8e33085e343c6628cb30b4e14f4642874b1dd2145454b897b0c1a13744d0858f15420ff440c82790072126c1548c11113e2ed43654039952e25ec30684dd10323ba44d0858f15420ff447284a910e215ec5c08e3d07fe0e2c53d8a7f09f630cc4e28e511c9229ac2f489ab026a21a433a86b90072220409d86288a2b3314615853d0b4e341c61386d11a1e32146f38df11bf6296c71e8a9b097e347454b86770a8e092448788d30e962a841dc888d0fee10bc54f83ff11ea310432f44fb952e183427d85150abd) (ReplayFast.packedGroup 6 0x3fc5b58c0d150229f40978a330f7208144ca85ab135a25645ed87a113a622d43e5878f0f0212042f58a490c02020c0c784fc812310bc3604049953e024454d8a971546012423b8c67154102465518049153e029c01c8815152e182c54d82a901222a8452980d5134e104436b8b07058a030c4678c9c81ab2a5c54f8039153601240488eb515422a8c1548df11a0e30ac3688d0f0a8e09244878c17097e3474692867718821dac61b8c490d2e0adc3fb89a5102a182c2c78ee9198a392418d813515062a0453e8e730fca1f3c16e8e330e961b140188ec71966325c2d38653139a379c57986cf0e1e38f45708e5110fa3b7c1c28edb1d963aec06a89e0826b012454b8a9f00720c6c7248a9b01223ad45508aa3055237c46838c2b0da2343c2a38249121e305c25f8d1d1a4a19dc620876b186e312434b82b70fee269440a860b0b1e3ba46628ec70dae38cc6598c9716221d2c2d387f30dba066c3b78a250ca6064c31e8de715e639cc16e870f1c7a2b844e68e5107de0356398812305d22a52048c4771545012601c8815152e182c2c78a9f0c2a024446e881b134e19cc33a838f0bca01245298135009e1c5453e85cf069224b4500839a809301240488ec7152e00e454f856d15b639cc6f88d0718561b4468785470492243c60b8a9b097e3474692867718821dac61b8c49095226fc34b82b70fee26947748cc515423adc1dc893b1c7e1e1c2d3879c812337c468386d11a1e151c124890f182e2a6c25f8d1d1a4a2a5c3b58c37189201242548ddd1bca1c3c34b82b70fee26944a38a9f00722b6c7398ae105aa3ba46338ad8809337c46838c2b0da2343c2a38249121e305c54d84bf1a3a349454b867718821dac61b8c490d2e0adc3fb89a500722054305858f15462a7c66282a9009215b446e881b0a92269c3398675071e179465985a70fe61b5c3d0865315e626fc0488a83150229f42408349149210fc763814f0e2a1adc39380d4829f39cc7748aa11d6e0ee4385893a812323742b686dd01fe024409a8e731dd22a8475b83b91c6638f476387d880932a8c54b8a9f00720aa46f88d0718561b4468785470492243c60b8a9b097e3474692867718821dac61b8c490d2e0adc3fb89a5102a182c2c78ee9198a392465985a70fe61b5c5ef86531bce2bcc4df870f0d8a01245418a8114fa38cc71e8e5102ae3b1c0c58e73102a163c3ea814f1d6a1cc44d540499c9237c46248af3137e379c3878aa30dae0aa440a858f1dd21b7407f876f032638cc71e8e5102ae3b1c0c58e491c6638f47288e730d8a01240a78eb502461c9c4d5418b8ca227320abce731dd22a8c47c8ab30292048a0a7ce491ce624ac21641358eda1dbc3898ac8824332cc2d38c22812318644bd85d0811b2a6c0b18274807300e4551405781f6275a01cca970b1e00e4338872b0aea23142d44039811a2a5c54f8279103200e4379858f18ce0aa452980570db61b645a3882f0d46281c38a89ab107a08fc3738343165a04d447f40579c6637c454b8a9f0072341c61586d11a1e3314659853d1a8e169c6428677188202fc5798e3d011a1bc47248e510a8e092448788d30e9622343fb842f0d8a3b1c6248de70e1e20643798057066e25f4739812315c2278416a8c290da63ba429a82c70d22048452988e3127a024442280a702de28ac28b8b9701b1048632f8d1b0242319209ac60f1329048613c8a53139a172459686091395036637381ab0489023654b858f011a19c43958575118a16a2046ce331856151c68382490da2243c6a388d31a1e3314659853d0b4e32143a58df1152e2a7c01c8c670cee310405f8af31c7a347454d84bf0cbe1ba438181211ce62b840b182a9111a1fdc21781350db61a8c774849b092e127c75a814f0ada1b0c4f082d501b210444ed84ad06362f24272832f0119053e57081631c921b1434882d505fa3aec3a68535058e397472f8911070e176c13d8c9e826b2a5c54f803918ce0aa409a80d50d561c9c4fb824c826b38cc61585471a0e0924368890f1a8e234c6878cc5196614f42d38c850e9637c454b8a9f007219dc62080bf15e638f468e8a9b097e197c3748703024239cc5708057111a1fdc2178e490d8a1a4416a82fd1d8e30a47748535058e3024091801b123e0d1409a8a2b0a2903564d38a5311ba2c1c2c78b6701aa183c4ca41219536058c2c78a97153e00e463382a900ae25bc4b18121000619c45ef863b0cd2089c0c18093042607cc09b83a70e720b8457e82590365048654b8a9f0072294c472897b00ae25ac4b1818b0202254c5498a7f14f638cc61585471a0e0924368890f1a8e234c6878cc5196614f42d38c850e9637c46338677188202fc5798e3d1a3a2a6c25f865f0dd21c0c154888d0fee10bc0ec89cd0d563b1c0ab856d16721b0c62582d5029e1b6c36a882f0d4607342e189df0f2e28a4090414f92d62ce43558ee9152e2a4c53f8a7b11ca319c529824d13de07344db869f026628bc1328183029d055e54f803900ae2a5c63382a912c625ac4bd810114a623940c581d90d563b1c4e689531dd22a4c53f8a7b1c6630ac2a38d0704921b444878d4711a6343c6628cb30a7a169c642874b1be219dc62080bf15e638f468e8a9b097e197c3748703111a1fdc2178e490d8a2da416a8157152e1b6c4fb824c82af1a8c11f849b049a))))) (q (q (q (ReplayFast.packedGroup 6 0x9320b9ce7312763b6448f89bd02e507f654b8025153e2a940368a5311ba16cc4c6892705d1066e54b819b095e2a94529802511ba00dc5358b0b0de61ed42f4881904f21df43c589b50e2a16f44fb850b0ade162440d86610a9210845f98723135213a417689e3077d073e0128a9715361bc2097caa3053e2a9446e886302622f7457e87b501722e2208dcc2b0a8e00dc012811b0da2268c2d38cb3198a14f460782fb0d2e351c46982b7025e2a8414d87f71be23ba41dc8eb7154a2a7c2b68ec7152e310437882dd0cee2a6c68e8355189209cc6f38bcf07e238cc71e87d91ce612f443841cb954a29643a98b0a825f2a5c622412b90f62ce208dcaa305522a94249882717ba2a8452a856902e21d4c07bc2c7153500960128aa2806b1ca4396859e8053294c01b8a970b9a1d4c3fe86b1031a0f6c01789530f4e046c2ba8531108607f2012c38b006e0aa40148a9b02c600d41c5803700522a6c54f82a907ca163c25784a3050a058c0368aa50066104c57e8b99141604e401286a3020a03dc54f8aa514a62a5c30689a111e21ebc1b683890bfd03de1688372806b00e41a581310396209c24580f7058e073c0ea8afd16360d4a019c037055212bc25183e505360a142918a53152e12241c28c6902721ee4472897b02022a4c5cc8c15006613144248a770b86262a014c38b006e2a5c1548a9f154a01b4095838b006e2a7c0368029006e0aa42c784af09460a6c55286f3152e09e4529812f082e2bf44ca8a0b0f6a086440c827914a618345d9894514f629fc01a86730cea20f4103824484330b8c0ed8139037e29e45d0883d048a054c47f81ab068613a44a985750b52226c44a8606825f00dc15484af09460f9440c8a97091209a44ed81390f7204bc01a811905c504ae01c84b10262124c4138bdd05ca2e8457e899502560b441b9412b8de62a5c13c8a5311ca18344d081011526251410c8a79107a0d0a08cc3b5059a0a9201ac6f3103209e4472860d1526046414a4029855212bc25183e5006a04c443182e50caa104c1f1814500520b0c16483b7063a04aa1c5c313153d0e1625782a109460f94244826902721ee460a82cd07690e0e35889db18fe27444eb434b953600e40b1834a86df30642d3405783be015c25a43559be21d8a1a9cb0506e509ee119827a86631cd4198434f9032177459683cf19210c9e4ee8aa083c7078c5554325954a0c942db4037864e00dc1898a9e86932c5c04b875e868b06fc4dd8b30866f2a945298b6c86632bd4413432f8a7e273a193ca9718ce2a7a192cb650b610ba654f8a530b210b8e1f28ad685c3306449142dd98562a5c3788b9b18310b6e37a82ec858f2bf443041cb845a072a15dc13109c1087e2bb821e846f129c24a85e0844f0ee475a4125824a1e7a0c7c7b7122505463938430828332cc2d38b8e81ef12dc11b40bb98261582036caa100da0ff4551406d80da00dc3ad8aa0817305c40b1816f148d018607b816b0be100de5508c1f006e2a7c550806d07a62a8c0d383fd096204c42ce403b91f62a6a01bc06d153e38cc01d8aa1154622bc1fe813109c2096401b403b952e15ec659898d1a8e19dc0368aa118562a8c1fe84b10262138412c848f1736050413a89611bba351c2a38d070492066448788d3031e0e4c4018de516a61b844a38c41026212c455083fd07fe392475b8ee90ae222bc247821b0952003400a80bb02da12643878e3d05b60f8c03085651ca22a6c68d82331836312c49e80b900762e9c15d4037952e15ec4c68331026223744d3800d002a02ec0b682db07c618fc01b8a9b0306089c2c58391073a29ac1bd83551266054448342759a0e32cc0cc8d0f190a169a12cc875104d087e3388202843319c461242038b0a080a094c87510e20eaa047ca9b0a46023a011c0230e5e04a20a7c14f1535082e6838cb30332343c147820a842703545c2420b9a0e32142d341f39ca2158460041cd9536347425f8121186d064e338872b1321063e12486968317116c58a845882af0acc193832515b901b65518aa111b2055c5518aa107fa00e42578a9f152e0acc0c5898d0af6321c13c818f0c1a01b426e847f0539063e0ab8819152e00e455182b3095e2a841fe818b190e15ec54f898d07ca12244ed84a30f7204bc64883ab09ba1ce4183876104fd062e01c87051541055e54d8aa31542013401c414f8ece2ab2090ccc5024104be4c088b10e41035606a8a9e81b3341c64a80d592022bc453940919a0e169c6058c3711c60aac58b403980722d84551404998ee1f4c1484039952e2a7c048898d007201243f986d716b2319c2bd8aa1069e163c30583d317be194411f885710ea26ec44f84328123012454b86f1007201244078aa3152e2a7c04880a70636182c2c785170dae0ffc0b78aa1192e0f0c5ac87f514560fd40ec884501b1024654f8a97009200e430586770b1e03547638e49101e3ba46838c2b0da2343c2a38249121e1a5c6628cb3192e169c5ac87eb0a7a30e40918e731c66024454b86d70fea29f4540858f101e1e843f5860b14a62a8c154849b113e04bc4d586a3181a26543dc84dd0aa2254c4d6895913a622d43c7878113c61202048ceb518820fd44028529139a0a4415b87f7012104d632383be81ab2a5c01c860b0b1e2a8c5508a9f0802126c15480490eca203c351889f0dae) (q (ReplayFast.packedGroup 6 0x3b1c48b43bb951a1b340cd43b58d522d021d3cab70b1e12cc5a485a486231ddc188439d923629cc09187370036161c1328625021e01c21c8ce33194e248c1c7ce33153e219c34c88df02450e2e2bc872b10aa0db21c4c21515410e1661f8150859b2a8475b83b903010b0616082cd090d0dde6ee8df10ac20dda158c2b115450e0e4d08c568703048c398856686ef248c1a940f793ee0ddc07b437993ee1c541bbc82f0ae62fca07bc0f7037d0dbe2578556856312bc15842158c9a08521b6c5791925094654d881904a10dae40c897c86d30d4c2b043558b1e23142bc872b12c216a45c18967091e195c22c86db12e9028e4bc875110e225dc18a85e7014620e45be40a394b2172c20180a286a73924654821903022b8434c8e331805080654d881f04021494237846286972fb46628cb30b4e30fc5fe431390ce0bee570818180620932073c181154a2a8c09880e7016e2c0c2fe816b0e6a2a8c54f8131096222bc4138ba11542105c4238a6c855b1a6415642ef92362c5a10aca9f11ca323410a82fe85cb30cc5dc8702859308d416442dd90321da416e42e1882e209a16ecaa113ee1bcc4bc88a285a331046598c3f05910b362928bc28593302c2d342c792a615e42d442ad98960ab2162c40515c90b0e519844c855b1594126c87d0e820932152cc010ac10a2e5708c0105490936116824d1585089e61486d30436089c14542a59ca2278416a8294852f08b4273429598521b4c10d82a7044f139c116826b044e245a140c5a702a109c63298c0484d32b840e0c87d0459064e4fe827082d32a3413840f999022a32011c0f9003e006c267802282a332845fc8c1d15d104662ba819280db347454d84bf0c9d00e62a58cba80670b84600402983822dc40fe4025804a2d845514025952e2a7c01280a7050201b45298aa3082200dc1548827007200cc58384af13b627dc0148a9b02d214642c781190c1a25ec26e8953005e026433885490aea16a41ee81831142144c21a4119850200dc0128aa308220aa44138039095e052c0a88269055210441f2811918e100ce55180250052104454d803285030c4c54f4275851e347454d877918320a5c6a380e7198905ce2b08172805300a401283ff154100a654b80290de100be4a98c9903b100a601b8aa305520a940128411153e294c0538a970a2e0c6c15688190052217c1428919052a0f94140836b0b1e22045e54029953e2a8c1568819004a0c6c28b803705520a942088a9704f2029c01c858f0ea605bc5cb80290de61ac44c78275005e2a9c25983810f020d62156c025006e0aa420884b10fd90a061408a9e854b2d8455142a19942012214fc34309190a560128037152e183c306829f07f50a06422894b0dcd09d61c18aa0848f201405f8de7048d008e00d801f004501ce18e816d00e509ae7708c82849b3b7c345422d9dbe320a112cde716a5086e774854c843331b436241fd8d7e1b120e7c42f0d89070635f86c28337303c17d41958cb638fa0b9cc131c7d055e3478aa282a3055c551414b89462a8a097c87911b5046e10d8aa28103021c0404101856e1fda05cc88d0fed02d630b8a90804b04040368a97154a009454f88dd14a602e454f8c970fe61b5c0a880b4822b1c4c112410182022a6c54b80b9004a00dc08a8aa1102a2a8c24d83fd05521a8c2f086e5134e0e3c10281ff062e148c289411582022a9401280b9006e2a8c1548a55152e1fc43ac81c10d622a7c46e826b022a2c1c36b86f70b1e0b144a9814b13b1045654d81631546209c085822d0f3e13440ca4101952e009437840bb954a23cc4da843e81732a7c05c831300d902e605d8a97017200e462240bb81762a8c0b18037026212c416383ea8177009454b8a9b0de102e601b80b905362a8205cc0b91a0e311454b40b9804a2a7c2b68aa501762a6c05c8e331a8e30ac2a38037154632cc0cc8c5911a6095454b867718822e6c1b786af085e169c68e8163097e04044308cc504e6379c2ea88dd14a62c1c739829b1d6a3ba41778ec702290406552802501762a6c05c8a9f1c66351c6158547006e2a8c1508cb3033231644698255152e19dc6208b9b06de1abc21785a711ba294c583856d1ce612bc251829b1d6a3ba468e82ef1d8e195457e873902621b6c4d88001050233141398de70baa04046838115848e304c71e893b123e02d4274857b020b1cac101410195462a94358837913a21c541c18b790eba14945a140b9954a009401b80b915460a844ad80bb153625ac54b84d7153e294c30684dd11de2c1c4a9810112b600dc55182a1095e128c54b83a70caa2bf439c81150db626c4424824d06ee1a9438a82ac8203058c1f2858f0202060c08284fb0f722a6420983b7059a1702080c8ef160e18344cf84ed10360e042f289290be629c453c83690c6a20bc1e040f78eba1a7a05dca97004a1bc205cc025154a2a7c46e8037023601b452980bb00722a8c1548bdd104e1ed405c80f6817700dc0128a9f02362a940368a53025e3314551829b1d6a3ba40e784bf0336351c54b8cb318562e6c62082750cee169c5c78de71a0e347412380bb1c6638f40128aa5153e23740368a53160e151c1248199121e234c5a983f1111a1abc37084af0ada3b1c01b89a70b1e07f44da89b70b7a27dc2858173136e294c54b897b0202322c4a983771386) (ReplayFast.packedGroup 6 0x21fc4054255812e163c40c8c41154a2a7c52c8e730b4e32cc1b983ab069e0f344d68c2d0886045c1818c7506ed08de064822101ce1b6c0138aa5014504be4bb887118bd028e54f897711ca296443888190b1e1d441b589a1025e028c6278857060e1cac1d0826502fa0dc2110caa30f7204dc07386db004e02dc1e382a91956126c2008c89113e28cc4d681dd1032163c46687c7177622cc5bd882512ba25a40af8659127e17da0f3c24b0d360eea0bdcaa305522b92064c027154a1d4c55180b71542032443a82a9057a0afc54f8215036a0a8c20b81b914121ee45eb4179954226d44c940c995422a940138a550d622a8c16e80c7816e26cc0bc83728103032453b402781022a6c0bd8aa30822108c040802715362a8c20881e705520ffc06341e7804e2a6c0408aa306361f2458080b706e605e428c817b09de2b9a063caef153e029c05b8aa1178e08844fb857f03ce0c6c063835a82ab248c60182ac810305545518a9b009a009c0aa87ef0dae2a9455182b3153e232c52c8759016e2a843588aef0546211c1108c8d010227dc1908b3d136a15fc02288a3043a0dd4225882883cf1cf454f884714b20f2462685c503cd05560aa82371c922a7c719802701ce09546f882370ac237740738cc5157632cc12585a70d3628b435686bd004e1fbc36b8aef1d8e05547248a9f1c66311404082210d6230b42bc87010a7a048c65787df187a219c12f85a71d8e39245528a9b18821f247398ae10d1a0a544f08e511802248c13a8023185d097e54f8aa5036a3ad410a82a31ce61c5457d831284ab2a846f885611bba331455d8cb30496169c34d8a2d0d5a1af455282cb0dae2bbc68e8aa3188220541a58c3f197217bc61e821904aa0e740918a0316a908de0138aa5154602dc3e489b282ab2a940aa8a9f11ba296443b8a9b0a46009c55180e715de08dc55083fd04e621d412f42738dae2bbc05b88150b1e1f241b9873d08861cac1c58625190d097e1838aa3102a163c4d38be3065624bc1aa866082ab2a7c55280270eb22a8c05b89b318de24c40aa4255945a169c7638aa518821f2461f8e73195e279c16642378fde1b5c54f884711ba296443b80b70442149c10e857f126e0dd20f3c873087226ea019c2371545009e0138aa500662cea07bc2c5154500ce55181391536009c552817b05ce1d142654027816e2a6c013821d0899009e55180b7004e04dc09c803305660b8a019caa3026e00cc39a8745153500ce5518a9b004e38cc6a380b71966092c0738cc50b4e1a6c12a8a2d11a61fdc5808c3d01ee39240e787b907be377429185611be239cc1b983ab07960f9c6208c3f078a00cc4918ae118020b54728817907fa079c0bd88850f8a0de20f3ce330ac237c40138aa3160237740738d4715360f144918c01198a32cc12585a70d3628b44698c3d153e29647638e731a3a0f6c14a83f1188a06d42ca89e10f0e30b472e834d03ce09ca0bcc73d153e29645508c8d13ee06d41e48595176e17144dd898281ef351c0738cc515362a8c659824b0b4e1a6c51688d3004e2c047198c3d153e29643dc858f04aa1fdc6f881370db615b446e887709f203dc18088750e6a212c0bc8ab9126a24e4492841f05ee0c2c12f830686032a8c1fe8a9f0ada38cc05b802707be2c046ee85611ce62a6c6a380e706e60eac1f383631882119c1e28923180230cc5708301081e0f6a07bcaa3004e351c659824b01ce33142d3869b04aa1fdc54f8b0111ba296443b89a71bba3b1c2c785611be204dc36d8e7315423ad415189f70e260e2c4e683c11456288431e83f3062221d439a832b03ba03da188c0b713ee0dcc1e483110b290c0639e8a9f11ba27dc389884707920e2c18085c501ed0de64ab850c81ef0de407b402795362a8c05b8027009a0e241e381f7016e087422641f785661022013ca9b016e07dc54f8d4715362a8c05b8cb30496039c66285a70d36095451688d30fee37c41ee8ddd0bde31041e289230ac232a40148871004e04ec4bb8421154239241dc8eb711ca296476386db1c66300472883ff02c60c8c15687c5030608bc72e8e5f122210541c38957113d07de10e844c804f2a6c05b8027043a1132013caa301ce1b6c54f842115422a6c1ee813b001221c42c7884b133a0ff40fb897711ca296429684430e4e1aa412f87f90a9e1a9c1cb8b350ee620e43cd86b5004e17b4467846f076a220c1d3442187ba21c454f8a9b154602dc21089770e86211c4fb88e514b21dd43268c4d01061c540bc8aa901ed108610e844c87bb2a7c54d8aa305520f741fe840115ca28cc03a817887bb32341ee44198db21b544eb44158b1e26841be8b7a881b219c57083da880719e452140339c921a6472885a7006500265338a0300110fee0418643073d0fd628787be8783039c659824b11ce28b446985ef06a60f0449143539c6630841a98a9e87e338cc54f86e90e062b843468b0d05290d4e0148c0106a606042b6886487df254c0ec814d04c90f76550897907b90b0654d8753058207621f5c5e914d621a2189c123139a0c4a1b4cdf10bde248c1b443dd8d622a7c52c864d10750de64da837887b73b1c16643d399661a221e7c72b0de90f1668e8a9b06962fe21e1c58f0f3507ce7248e330d3207ca1e0c0e71966092c47385a7198a14f460c42db90321c8416d426b84d6))) (q (q (ReplayFast.packedGroup 6 0xc9c399422d9a3620b4109cddd1be239247198c3d039e00c4367821b054e139c116887d15c2219c10982148583120c1b942b7888227dc38b411d8306203c1084081943a284c5108cc3010200940b7821d07fe02dc54f811d0dc621cc43789ad0b1e3234663411d953e009405b8081154228745098a211986288c10881830de604744dd80e7108e16644fb873d0b2a0e542df85790685047605b8875078e11243b487c681bf39244f082fd01b2037a040c025016e0adc0128a9f108e08745098a2114460ffc04087750bfe25dc08e89f702a6253c18383fb112502064fb802515462c041ff8a1d142628846618a9f108e08745118153166e253c1f0898d06e60af40408a3300ea20642c78859073e313c42d40819546009454f8a131602288c1ff884714422cdc50e8cc302a6253c4c683e10ba6104410e852515f2163c627830712ce20ac5c184630afe020215bc3ff15410ad60b789f315b62a7a151c41704890a5e56d8b94851717d43758c2084bf33141e9425590ce1b3c5708221843621f414b82a6842b248c0f940f9988203e2100c1230e6e2fc20fac58f16f5079e40a8bba83a70bb433f854e82cb05944fa41cb88da2412013c027014607d43a9828503962a8c257881903a601341fe820083a707d40e9841703cd072e0fa8aa301460acc257814b042a0c6c42e84a10822145c563862f039610942138a150a7108560518aa3153e296415988cb004e1d4c40c828507ca12bc0a580b7042a0134382845107fa1b6c09c87b9190e16b41c582e305822fbc349853b12d62bda10ac1d3082e079a0facb611545079e55082a3153d072e55080a315460acc05b81ca83a72a840518aa3056612bc0a580b70912072e09c81f705c60f1c10a41bb8ac237746f886ad18ee1af461e81cf081906d62bf83748337100c336412d93ee211c182812281cf21d443883728193248c063c5610fbe30f4433828a81472a8c5b080a3153e032401380e716b204b41ff8aa081472a8c5b080c91676031c07386db0192009c05b80a312fa060c18740a381922a8c07386db0822009c0cd80a2818f2a8c0648a9f014e0c6c013875308222064005887507fe031a0cdc0c9153e029c52c8027154602dc07383c705522fac4d6881901e6066c5158a2107fe2ec42c788190f421d4452c8aa10de61ac438a89b50f8e18844568ad30ad625c446781d912e6038c37f87ab0615066e3a8858f10320c543e38b7b0966233c5c685d914da2a840ec883d0ad503ce2c7838312ba0df2064ce33153e2a8c0f381b5004e039c0648b59154a15f462081cb025a392407981d3154602dc4d985611be237746628cb30496169c34d8169151a30fc0cd86ad0d7a2a842c78aa5059639cc5ac86d7101e0e743ef83db15c2219c61e8c770696346c0b287450eaa08a40dd80690e6a08bc5c386a3074624544ab871d068207d44cd83be83a72a045d841b5954a032455181e7016e26cc0738027153e0b2c71985611bba39cc5ac86d7198a32cc12585a70d3605a45468df10afa31042c786df187e066c35686bd039639240968aa103a6281c18a88cd0d76289c501838113b218b43ef8c2d07b62b844338c3d18ee0d2c15a81b51a35074e0738027154a03245ac8aa303ce02dc4d9880f153e04b455081cb01e639242b08df11bba3314659824b0b4e1a6c0b48a8d188230fc0cd86ad0d7a1b7c1658a591c661ee409b8e730dae15f43ab890b073a1f7c1ed8ae110ce30f463b834b1a36148c3a28a330e6a00041418747037e11ec4668427113d06d60118c2e825b1b7c52c87ef03a61ac44fb81b5025a1bf43ab8344839720843f381ca83cf032455287c881930b146a380e7198a2a8c65985a703ce234c6f880c907fa08840bd8ddd0bde0ee4763824b0d3605a415b87f7004e02dc620825504be0af415f81b884bf2a9454f8a590b1e206473985611bba169c6598df1154633141d18373186a0d641e686b90d7614bc439886f1376281c12f86c90b8a3adc616818d06a61ccc5454255804e039c40c8c41058a39cc6a38cc5154632cc2d381e711a637c406483fd044205ec6ee85ef07723b1c125869b02d20adc3fb8aa50ea615f405b809d15a21ea410e8b0302d605b422687351a3600ec1b9825506960f3418f8b85176e3adc1b442c595462a94064822107fa05ec54f897711ca29644388027154602dc07380a31032163c4d089790ea21b54627882f147209d441c808319620e8c4448399043a0b6213ac58f1032134a11bc8711402230c55b4221953e08dc73980c90442377455187b9026e0ee41fe8ec701ce331465985a703ce092c34d81691a8e234c15b87f7004e2a943a9857d1882206413a88750e6a002c0da88dd1d6e0da45c2834b0e8a346a13ac27501ce1b6c013836b103203241108d47198a2a8c65985a703ce234c7198c3d153e08dc7398df11bba17bc3dc83b907fa3b1c125869b02d20adc3fb8aa50ea602dc04b8ad1024613e412a8875001606d446e8a3f07b509d607386db004e0dac6208a9f046e39cc6a38cc5154632cc2d381e711a637c406482211bba17bc2b087b907720ff4763824b0d3605a415b87f7154a15f405b837307560f344d683e716b621cc437827312460d4c75b81b504bd09ce6a38b850696346c1fe80b70a461d140b1832314661f140dd82830986117212fca9f0de6) (ReplayFast.packedGroup 6 0x92c12488e7121e351c05c8a6b1c92234c61e81cf0ac23b1c349815503c5095655184af05660094013821d0a4a13cc5068a5306162a84244836f0bc204e43dc84270852067451988e1187507ae36d844c817b009405b821d03062024107811d017a11043dc88e1114e21240ce41e391ca25f4079829c82ab2a8c1fe8027077225dc6ee8d471be202dc10e8d070db611345818d1b02d605b441687350a5a199c49e8b8503c605520f2c8e512ee21c40cd83fd004a02dc10e808114a62b344238633097229ec0a282b705b21ae440483990b1e22020cdcaa114a627dc17d4135953e2394028803d1546009405b821d010229a45328525055205ec5508a53159a25bc53d895b12d6066c36d8a891032163c1b5878f17661e8413281350805066e10786a3047e2a243b48bb30336163c3c7882f08320d643d286ab05b9066e4be8a8907062ecc3c7895f04ca04d40ec417b95460aa401283c7016e009c10e806907fa05ec24d84010db604e409b87b9113e2e946448a0911c2230403a8ac503062b7c2cb8361021e018c03e410795b62a7a028ca9f00a22b6c5518107082e066c0bd805110e22a7c4bb8025004e341c659824b049200f4473890f0d2e377435684891be2158435e83b9141e287c50c8e33016e08740408a6b1c923b1c6a3844d1606234c68d816b02da30f44168735039e1a8c1a383a312c21a4c49e8b851246300472881e3055a3adc37989b517ed078e72e8e5f12a209d2028c025004e341c659824b049200f4473890f0d2e041c20b819b02f6377435684891be2158435e85a7198a38cc54f80b7043a02045358e491d8e39cc6208313187e30f465081cf03c601446a3844d05020b9a0f1c025004e341c659824b049200f4473890f0d2e041c20b819b02f6377435684891be2158435e83b901023b1c5358eb703c62a8c0838417033605ec2448025004e087405b803d041e283c50f8d071966092c12488e7121e1a5c7198a9f010229ac7248a6914ca2d6436b82cb073a06ec69981e50f06000c18a893d130a20fc5f241e39a8e234c109419b820e0ee401280271a0e32cc1258249007a239c48785a7198a1a5c7198a9f154602045358e491d8e1b6c3dc819b1ce62c044c38ddd1be2158435686bd1882078c1b58313187e351c65082810426032475b81231382271c1b641e3804a009c01e8c410626341c659824b0492239c487869714d62a8c0cd8b011bba1ab43dc89871be2158435e8e73020e0ee450c85a7198a2a7c0408ec7169a03fc1628051185a3adc402836883372a8c3dc86db020e283c50f803d004a02dc0cd829b078e0aa424d8401076e227c51989ad119a20640ee80f30f8e07d20cdcaa30f7204e40838a0f143e105c01e8a9f004a009c10e852512ee21c40cd86db06d5066e0a288491072067441f8a3311c201d4562859701262a240cd89a106aa063a0cec2bd1531066e09c86db004a02dc10e8b4d146623840ee8745023a0fdc35d83c2828b2f4c4534107954226d401e86f31432105c01280271a0e32cc125824911ce243c2d38cc50d2e2a7c55180b7010229ac763856117ee39cc5808ddd0d5a14f4650804900a2351c00c80dd8512261a00ccddd10063ad47198e49187a073c018801904a901462c78819136a1bcc5078a1f143229a45328b4d16b21b5c02282cb0dbe2afc3d087e90e2a2d5c29585e31336191c0cd403d953e2a8c01280b7043a2d34098803d10ea0aa415f82bd12fe23840dc82bb030608ac36f8adb028a2a84646805114a6319c4238a07082e26d438a8859008a07742f1829310661cd414683ed020e03740f18a8480a32a8c01e82b305523774659824b004a009c68382490d2e0af415f8c4103f6243c3568a051a3620b4359813103722a7c56d8e730dbe0b2c15d856110ea38cc0408a6b1c923b1c5348a6515423ad4646833f14a6319c4238a070d5630b42e98859166e081c0918985051e1f7c028804901210516551827b096204c40128027140a02dc10e806907fa22bc4188075063a165c56283df012620dc4ab833b03d6329201ecaa3096204c454f8025104e2e84228841708260c9c54f8aa3096204c42288aa114a6209c20984171742009410e808103b60a7c4728303159a06744ad896b05f600f40a2432783720c0c36f829e85f72a844238b36853f2a8452980b716020dcc1e68c8d108e0e545038579176e0a7a048cc3d1be20324433809105f50c865348a6516b20c544c28c4c862b0b2c36b8b7285770aec19c43139a0e2ddc1248bed121e331465985a7187e0a82188cb7704921a5c5508eb707720ab43ef8101121e32cc0fd42ab9be2032212acaa1108e27dc75a8255055623142bc80e7079a221a173cd1b0192248c06c8c0105cd0c2e040841707fa2b52181c44f08a21d3c55042ab9be215840c98ddd07261af44fe8aa11d6a211c42c89e51812243c3ef88d3006230f412a41e587fa149469982ab177e07943c184cf0b0e09f42a184628603066441680271a0d09566048bf504a90bde32786970afa341c12440199d6a2a8400d80191c662a7c6f88e490426247c58b8a7315822e1406442e78f0e0fc216eca01080503266ee86bd0191081e34286871746081c4ee8732858b1b5c01286850d0e163c62a8c5301ba2af44078a6914ca0b2c5d18441077e28044f886250e4a181408786b900e2)) (q (ReplayFast.packedGroup 6 0x7ec5ff406591c21682028c9010a0d00f617e8c6a8033341c2d38048800f2a8c01280271a0e02045358e491d8e2a7c7198cb30496092434b803d198a239c2d3890f000e39cc5808ddd0ac21ab400c8a1114a609545508eb71be20ee435e80bd101e04d43ef82cd15c2219c61e853d0541006601280271a0e32cc1258249007a239c487869714d62a8c0038b011bba1ab42b08e7300a2169c6628a9f016e02047638065154227dc29e8ca10092033c00c8a1b004a29ac5518007160237740138d071966092c124803d11ce243c34b86ad0b4e331454f8065154214f46508049100601444fb884702a63ad42b08e731c6602047248ec7101e1f9c282829f10ea0acc42c8321187a048c3c981cf1a36024200cc03d0b4e00940138d071966092c12488e7121e331454f8a6b1546001c5808065154214f4650804900a227dc4238153191a1a5c6ee86ad0ac239cc05b80811d8e2d342d78cc311d6261c4dd801910b2351c09181a6819f351c00c82b3095e052c14f81db05c502f66ee80271a0e092c124890f1a8e234c1b48151188230fa032c025004e341c659824b049200f4473890f0d2e29ac55180071602377435685611ce601442d38cc51c662a7c0408e491d8e2d341dc83fd017a37c435e81e3004a009c6838cb30496092401e88e7121e1a5c5358aa3000e2c046ee86ad0ac20ff405e8df10d7a01a41dc8e730b4e33147198a9f016e08740408e491d8e286c06c820f01ba2c3c07284a5095a019455180e5095a129453580dd06320c740128027043a02dc01e80d9041e286c00383fd017a01a45808e731a0e32cc125824911ce243c34b8e33153e02047248a6914ca21d415f81650e6a06e44708d1b01ea2f845ac882d14e6043c18a81f1130a0784083814480cb2e1c1a386a30b5a07840aa81e11be2341c659824b0492239c48786971bba1ab42b085a7198a319c423843d086e0e542c0853d0afe067c0678ca100922c940328d1b1836048408e41559d6e055409a81bb1942310461f41e38b5e23ac474882f188220641b58313187e078c6508d470426054475b80c90de6211c09189bb10b104b675b812d0191078e012800715460ff405e803d153e04d40d3c025004e341c659824b049200f4473890f0d2e29ac55180071602377435685611be21af47248e330fbe39cc2d38cc5153e020476382c518820c4c61e80c910ce20145708c2d18ce0f6a0aacd47089a234c116413594d22d6436b82cb0739047661b80c8820f211c0dd40e594d6037418c831d004a009c10e80b7007a2a8c06c820f1436001c1fe80bd160239cc6838cb304960924473890f0d2e38cc54f80811c9211442ce8875057e059439a823f12c206e44708d1b01ea2f845ac80e5105a29cc08781bb064220fc49e40dd804a009c10e80b7007a2a8c06c820f143629ac00383fd017a2c047398d071966092c12488e7121e1a5c7198a9f010239245a68107004a02dc5358aa3000e0f7c013821d007a083c1fe80bd1be201a46838cb304960924473890f0d2e2c046ee86ad0ac239cc7198a9f010239247638a69169a149425984a5095a078406e887502ca002c68d8b590dae0b2c416820118ee03240908c36820f11442ce887502ca08fc4b0800b1a362d64416812301ca06ec699893d0f0620fc19040e5908e10ac65e832081bb2a8c2568025004e01a405b83df094a0784259821d041e0ff405e8b011ce6341c125824911ce243c2d38cc50d2e156435182d718820a1c2c78c3f06b2328435c89af08562dbc0dd40d9943600945518007007a02dc36d87b901b22a8c53587b9026e04e436d8a1b004a001c1fe80bd1be2009c6838cb30496092401e88e7121e1a5c5808ddd0d5a158473985a7198a38cc54f80b7043a02047248ec714d229945a68875057a1cd44708c4100ea2b1408e858f06d60c4c049800b0f420b2c1ce82c50fce032440289c9106503661b9855901b20f344d682d709662f9c4ff88190b1e0dac1be81d881b3009405b8a6b1546001c3dc83df0db60ff405e8df1004e01a46838cb30496092401e88e7121e1a5c5808ddd0d5a158473985a7198a38cc54f80811c923b1c2928373190e15642f083cd135a0f9c24a8c4103c220642c7836b062630fc1be8ca10a5e21cc43780d9019206ec13986f30c250366539827700b102f606e8aa2800f014401e8a9f154602045a688e5000e0acc257825517521ed409a8a7b12b6258c4b5819b017a0ff44ed89b103c5001e54f88e500a200940138d071966092c124803d11ce243c2d38cc51c662a8c05b821d010229ac7248ec714d237c40838d4711a602e409a8ddd187a15844bb8871039e066c1dc806907fa079475b815509e6293c05e853d02a2248c10a8c010aca394412682ad188e397472f8691121225443c380d901ca397c72e838712222a8c0d389f1088e29cc2af897d000e1b6c400859c81cb039468d81eb12f905565518a9f007a0144083813503ca3adc472897710e2066c1fe83b91c6600940138d071966092c12488e7121e351c05c8a6b1c92234c61e81cf0ac237746f885a701023b1c3da896f14f6258c05e8275034e2ca4447815512fa0514424844508d611b45b7886d055a394460089231172054213acaa3007a041c09a8a9f12ee21c402888e501021ed453d80bd12c6079475b819b1c6600940138d071966) (ReplayFast.packedGroup 6 0x87405b83c7195618cc4fb88bf05b2039c4bb88928103163c05b8079989e0f845db40658e3e204408b40578822009402b81a700ca04fc54d4065954200940b7831b09aa028404e80570b1e01740d387450a3a01940a6802480cb052425986ab0e4e0fbc391810f11ee28cc65888470b69014e02e81a702de019418d808108220fa4550802502de0c6c02b81a700ba019404080530822135403c884712ee0be402a841d167501e6550831b02de019403c802502de069c02e808100a6269c2c7887508220be40058b39010a011433085e5022901e620884d5004a05bc02b8aa10636069c02e80650102014c208884700aa01e459d40558142027455086db0d560fbc59e4053934e163c02e81a7005e0094013816f043a02dc17680c10126177c0ba81d9000a2114029816f014e0be2029c51d09e216545c5891d019606cc5bf81a9091a014c02a873503860eb406b895d0cc903060b780c1014e0be2060c05d05da00944d3851d09e2165406089a70b1e01740d3816f0822136c1f48329189e21a2060c58f034e1984331802f004e05bc10e80b70182163c62740c183b200144228b8b123a032c0d980d70352070c2468055173a0d9c0e24081934e163c54d85e908220ca4486850910d2029c1fc4079934e2a842c7811d16d613d46288c35107a1c6a035cb8b09e62ef431b406588220c6c0328a9b1542147427880250e8a269c2c7805d034e02dc52880a7146a28bc4238713189e01ac18d89a7004a087405b87db0fba1dc43b6838d0cc226ec0608929036901ae59d81370e6a27dc646834317ee19241d64065934e2a8401280570b1e01740d3816f10421f742088b3b026e04e436d82f3130213541fc80a7189e0faa02bc025043a02dc0b78b1f046608ac098831b00ae0ef41e5818d155e01e4012821d016e05bc58f822b0466015c1de83cb06360634557813100ca101408d406580ae019443a8025078e0f3418d8a051372069c0b7806a80f32a84202811a80d727dc4238a9b08220fe440b80a701021d940bc814480cb04c41eb40578636009410e80b702de2c7c119822b026226e40c68065004a02dc073831b140a2a6c10e816f163e26e402e86df13ee0fe41ff82b5014e02043b28c8d00ae0eb439a81dd00ea05d44eb81bf0e2a27b404987a5031e2c4a032caa1080a01a414b83df02362aba02eca9f004a01740b789b900ca01ac14b833880d70c6c01280b700ba019404c8a05153608740b78b1f046608ac0988097053a0aa403c8b9f1541019618d8025043a02dc0b7805d163e08ac098809701322c041ef83070af206340328025043a02dc0b78b1f046608ac098823f13ee05545508aaf080a046a032c82b10ea039c1e683cb072a328c423847c80bb00940a685830006069c39583cf0e4612cc087841100ca01742274065834e10442c1872b0e46043c1e784b300ca025c04c887505660c1c1d082870a2e1162032c5830006069c012872b079e1c8c259810f00d6069c20883cf0966019401281ff153e2274454848f11aa26840ab406b80ba2cea032c003034e009405b830f0f861b6c1e78c430966043c02ec411026e04e41798025004e05bc10e80b70676145c47b806b1466019403a805d0385069e01280b703ad00be01280b7005e0c6c0d381c908160f8443a82a90d8d07260eb81a7005e161404d8099004a13b4318860b16761b6c3eb402f805e069e1ff8aa080f30f1c4dc8c5d00f213643a781c880f3122c03c418d8822072207eca9f0976029c1fc402f804a02dc0eb8411029a03f41218a9f14a6029c0d3802f153e25ec306818d0c722eca017c9f7005d075e0c18815061d069e0128b0118cd067e0eb818f153503f654f866f004a0c6c07e831b004a02dc3e08c6715fe102a07ecc6701fa1834655417995421aac664415589d60f2c111414d8db61b5c59d414b90ae026c29781d9047e233c5a2413f92fa2d6436d8b3a826b328400c4121827e11e208ec4b3089d04265408a0314de16ea03ccaaf09c62d7203bc06300ee01e455740f581ea2a9207fc25f186d024654d84bf1a3a341c5bb8249146e024207dc7dd0c220112072c13702d6039458140f5800e158a072c013001e2bd454f8137154a015c2448c4116ee009c68382490d2e37c410e8137016e106c54f8aa515b639cc2b0884702d6004c0078af501ea3b1c52981df198a2fb42c7890f01ca04240038a9b1a3a12fc3658b2b105a31dc659825f1d6a03ec08089f70b4e1b5c36f8c37067e05e459e836d140e275c6248a19008a16e407f83ef139a30b40508353185e09c2084caa5043a04dc05b841b153e05ac0ef8109016e2a7c4238013001e2bd45528a53026e05ac0ef821d021e0ae42f880fb13ee1b5c36f8179167a281c0df8045029a0c942dc86fd0f9e06ac0da86f88213047408482510dbe037208ec8470026003c57a8a5303be0ae42f880fb13ee1b5c36f8c4302f22ccc59e8317140e01142dc88fd0675015e10e8137016e106c0b588470026003c57a8a5303be12c434e84b50f3e096419980fb15360dfc36f8179000e1d9440e8a0700ae154c022894f0b721c2418283fb1081039609b81df0eca1f743b78a9b13761b2c59580fb13ee05e43de40dd954a294c5038aea81b32a943b2800711ca2a0c19240cf884a10a40d0405f83f633142d3838480bb017402f81a88123)))) (q (q (q (ReplayFast.packedGroup 6 0x309c123822f08a6301c0ca80291d6e0b942b2805c803300640038b60805b1d143138067005a0c643118076805b00b409d83fd0e8e1d14313862300ed01766ee8ec7009a1b3c5e0805c80cf187401980a2805b18743a28033003214944b4896d109202fc0088067004e08740b18a7505fe0974016808d175902fe3a286270c4601da051c96912da0bfc5b04077843a0b0a027c6270c1a087451d4033806600640028aa5000e2a6c1e3896912de189c311861d0c421834013821d064611341178139026e2a7c0278aa1093601a40518075037a0984222846d00ed028e5508163147a071c2cb407788d6034c066403392d2001420b896f0b5e00cc5528a53153d00ce1fe8aa080332a7c00c803300ee2a84051896f000a2a944b485b1149e29242db80770066006420b8aa109360aa44b6896f12ca30442f084b30e0a163c31e881903ea1e8432c89550cf2177449f85f881472a6c311852302f501de4b4896f000a0c92019c019055225a44b7813100662a841928623137100ce07b849b154a0b7c2db401992de25a40028325154200cc00c405d81860882019c05d02da22ba00cc96f12d200141928eb7154216c45528ddd1966092c66288e70b4e2a340b480331be215840518d07121e1ab435e807712462a7c7198a49149e14f46008ca1003217bc61e802905ca15943118d470c1a08dc31e8c2d17463b1c1dc824d01862f0462080be81871ba416940778192188c6a3403392de25a400283251542032c4b78969000a0c94550804d103200144b4896f0b6e105c2448139056612bc4ed862312da257431380d7103225a44b780050b6e105c15984af0bc212241928aa100d200cc01385b109e62a9431381f9018601d45198001104a053c090809303ee09fc52083bd00ee068a061c1f9043a009c0d281a100c610a41f280c30a3e0dba06bca090002209409e81210226197413f898110920c1c45340cb809a2a6a064c5a71966092c4738cc50a7a0542061c4af05660a143dc830d164102f65298536814f163c4d08ab711660614074408d89e62a1a037c765000e156a02ac055154501962b08df11bba39242f7821915c5015601280b700aa0234032806f0bfa22ba046c8e5063e009402a80b706e6263c65580bc80df2374012831f11ca261c6f88cab0ac2377405b8c4116ee009c68382490d2e01946a383930d7a38cc7248bed121e234c61e81cf198a0dcc4c78e73014e23ac659805f187e248c10a8c0115c2394416a808d004a009c76383db052a1bcc037408d940e26ec3a183da80df347406f406591ba009447280b718822ddc0138d0704921a5c18f855907ce26b41b983cb131e38cc65589870ac237c46ee83df1ce639240538b5f11d623a4032813109621142032cbed0b1e1ec440a890f0d5a1af403288150b1e31045f68cc51c6600940138e490fce29f45408a450cc20434049808d004e341c5bb8249121e1a5c2d384b31402227c2288cb3092a081461f81e1132e01bc65081bb146610ec54c408d8682030c0f38501137618e446680ca80cb019450f863d06260b2c36f8c3d140e1c540e7813d07b61c8c570873110cd01966ee8c4116ee009c68382490d2e2fb448786ad07ce38cc2b08df101ea2a6c68e84bf105a31dc0328a011406227c12f8ec7092a0b2c61b80c880cb31045f680271a0e03d468e882d153612fc4d68b770492243c40a858f0d2e0f9c05b8adf0682043c03289bb0eda171c260808d07fa2502032cb6b102a163c4d68e330a06235c0328123020d032e137826c8193265c06440bd97d22a8202ac0bd10ea015447588e9191a00aa02ac31f004a23946558aa1108e0afc15e88e110ea02dc10e8b5f11da08345048a33030632344fb8c6710b201d40378055140e0a34049858d0ae61d0c33e83e10cc5030664686df140d02f647282bf057a238443a831f11ba009465589870ac237c46ee80271a0e02dc7398e49014e23ac47485a71c66030409886db14663314659874500de03e40c98c4103f62a6c0498313121e001c40c897d1d8e040435683b90196351c05e805f0259030606b8a31143e0afc15e88e1004a087405b8217030606e443a831f11d623a40b28a9b018200aa06bc2bf057a2384012821d016e085c0c181b9063e029c5af81651536001c3b280f50fce03042828a0681972a6c01587650e3103060ef86bb0aba1cd2052c7491549028611c81ed03de08ea042c007010902763b280070b6102161bd85b0810327dc14e406b8db61b5c1064035806a2a7c422864717990176313862313e5016610e8125159d015e6208c81105a2ddc124890f18ee0a445788c2f18820b22029c82b197e221a017c40305e900ae41187d0800b2a8c54f83ff00ba069c012816f016e2a8418d8057082213541fc80a7010207644228005135a102c1f089a1175e21d40a240059542015c02e8025034e014c18d816f082213541fc80a70102076442285170b1e00bc10e80b7010a02743258005079a009402e8aa100ae05bc18d841109aa0fe40d380a70102021404e864b03b222fc422851709be163c07e82e917ce06ac45a88bb096621d443788730bc2233c5d58395191a1c5405280ed0cc1001645f800501ce2e0c45d896700b2061c035802a813b076445f887113ee2242042caa100ae017401281a7063605bc20884d507f2029c04081d9108a) (ReplayFast.packedGroup 6 0x41a0dfc005195903f600280fc8377001463040fb800a03ea07cc00501f103de00280f681eb001407a40a5800a0292079c00501e503c600280f081db001407640eb800a03aa0dac00513f503a600280e881bf001406f41b3800a131c55240d9800a036206bc00501ad006e002801a819b001406640cb800a032a064c005019106a60028334834f001456540c3800a030a05fc005017d06960028aec834700142e740a3800a028a050c0050141027e002809e811b0014046407f800a01fa0cec00516c62a9200fcec7003e072c23a8eb5029503fe6838a9b1a3a12fc0af4059996607ec6838a9b1a3a12fc02c882d01fd054668381510b4d06661c1829c832b31045f641258e7e29341358124831f2d64091839d140627fa0c6c2e5153d06165bb82490ef2243a0bec20b12460a92022c0451041014668d8d0705a201420a0cd1b1536331444582090e761a6a028cc41174e01440a0417b8a4226ca0bac16313aa2a8a0b7c4f916e20862014cca9005105a60e78b7109f100f6724878702e6394401e40539c9237c43a58215039e014a0b0cae10d1a05820b2c49b055217820b0ceb715423b1c1dc814a82bf20b40aacc370b4e302a0a7ccb30496239c2d38cc50a7a32840e640d38196034c2d8414d9be23774032821500a700c4029414b8d9e052a029c6cf00a5052e0e0812480a709a4092403780a600da08fcacb134e047a0a2c0af002a2662092c125000a086a02ec92700b90426409810880b3058c02c413f816e0092037ca9b00de2a9209ec319033904ee0138b7480db0bdc0364135804e341c2a382488267341c09a412f816e0092096c6ab13d62cf202fccb300bd049609282a6825726b44b183ae824f28cc5814027804e0092092c00509cd00d6552872b079a294c01a859480cf019c552404f809e2a92084c1091549015602a8aa481830304552409d813a2a92090cab1154902160428aa4817b02f45524007800e2a9208fc3eb1549046e1748aa4807700ec55241158e262a92089c2791549043656d8aa4820f180c55240fd85962a9207dcc8d154903e65e88aa481ef2edc55240f58de62a92079c5fb154903c64688aa481db281c55240eb909e2a92074c2531549037e3248aa481b3115c55240d786f62a92069ca63154903364da8aa48197292455240c991d62a92061c8e9154902fe4db8aa4814729f455240a195022a9204fcb4f1549023653f8aa480ff29ec552407d8fce03ea033ca9f07ca0ebc505873d11fd00e654d85dd007218aa031ca9b0bba1dfc315405b93ee016a02ec929121a0bb2021ca9b0d72010a02dc5790729013e37983c7079a2f440a580ef1375011e4f0856d01bd00e608f8832806701145a581be805f163c40c876906b21aec3fd402d84222a7409b84cc803300645028a9a803300145b08131003200b4581817102d605b439a8a9f000e294c1708308805b006406c8a9e80332a845b08019150623b40b688ae803326845b08009153e21c42fd4009803205c40048a9b005a00bc3b28b94805f00640b88b0300122a6c0028aa50ece20940008a330c4e0874108818313e604e436d802d12d225b44b7895d12ca1ee44cc80930072001400c800915362a943b38825153e13cc50b8485004e087400c81711606002454d8005154a1d9c4128001146601d402d81390c4e27cc1088183005a0ff43dc8999012604dc023859700c601a4143802f0f760d7c0878899014201fc28f807c805f002454d8019000a2a943b3882502be189c0b8821d0422060c58186db13e625b44ae802f05520acc453889703e900be0048a9b003200145528767104a009c10e817116060004519807500b604e409b862713e61b6c1088183153e00b41fe8047005e25f40978bd5006500e63da816102fa23fc246836b007220d452b4039914e1c141d04033809e099a017c0091536001400c80f112d225bc54f862118c100b60048a9b0032001455080f112d225bc54f862118c1002600c80f102e2189c3118621159e08740028b0304222a940358139030604ec3a287b900ee00040df813300122a8456f84b315ea067463f8849024e2ef2004c6270c4600640b8821d0422060c567806b01e21884004874500ee00040df813312da0a0c58187b9000a04e42d1851b12ba04ec12b8849114e03ac7248e331966331429e824b11ce169c6a380271a0e0544552837b184e377401c8e5118820c4c112828b153e25a42c78265110222fc763804d12a6048c5db8310801300640b88623160600cc313801902e2188c10e8211000a2c0c09c8137153e00b4567806b0306163c3d08aa500121884078896912ba2594041807500ee1cd42d18001037e04cc1328adf11021cac44f82f117aa2924527809f0bbe255401740338f72189c00c81710c4608741088b03027204dc0168027030601ac31080f10b2e06c40d781ad158a01dc00081bf02660c5c3cc402d803205c43118acf043a189c035821103060014552862101e225a44ae896515422a7c529812b005a03cc0df895302660992016ca9f126e14ca00dc38d154900660198ddd12de189c659824b00322a6c68e806d027612fc30687450c3a00b4616801b003a169c0cc886d0602316463b86ad10062a7c719806700d211dc3118d4700ee009c5028163170a310418c8d070646317466287c50c422cfc653828f0532)) (q (ReplayFast.packedGroup 6 0x234c02f802f8ac22a7c719812303ad00660128049010a003454d8819021a002400c801304c6163c3b48a890706024c0a28af50e6a06f40008a99105e21244c0802f119e1784167830718c500be2c789a1153600bc2814049804a021454d8819000e12cc053804900120064017858f012d012654d8819009212cc258858f06b1013e01285a3041e01842ac4049804a043c259800d15361ae435d8b190092024c2ee85e3060e26ec3ff8061028a1564350820f01ca2a82024c025010a2c042b08df11a3631045bb806d1bba009c683824909622fb444586ad0d7a20b458c84ad094a163c73980a7001a02dc54d821d103201540038a9f1c6601841ef80490db601ac36b816b02da23846a3800b0e6a1a8454c88d301ce0cb44d68849187a17bc1e685090cc2198c0b7804f047a048c08d4049804a02dc1ef8e33153e021458085611be2346c6208b7700da37740138d07049212c45f6888b0d5a1af441684ad094a39cc2598a9b103201544ff81230fbe046c07281a513ee01e40d987350d4226b40894047804a021458085611be2346c6208b7700da37740138d070492222c35686bd105a169c02485ef187a05bc2c78e73016e2a6c40c8055000e07140e380471a8e02840f680a31066198419e89ad0f82060409481ef1d69011e0138d1b02a22624023411b804a2a840b0806910ce07840bb4061804a1ee413180e500c22a82089c0251a36009c6838c4109622fb44168b770492222c25680b7170e12941b983cb03c231dc0428a9b096627fc54f8b010ac237c40368ddd0d5a1af458c8e73014e206402a80070a121984434804f018f073c55040a7804a12cc0428df1153620640138d0718822ddc1248d1b02e206a40078d4711da1b6c02f8bed0626097c56f872113fe163c05c877b0f123b1c6998ba7180a029c7398b01153e38cc09180c6814f00940048ab4810b12bc01280a7016e0acc006813705c607dc1e3897900120f343dc8a9f07ca2a6c40c808501ae00041428839037a231c0a2859301262ad2042c025016e029c0fb83c70566003409b82e3153e2a6c40c8007010a009400682b3016e029c09b82e3001204c40fb83c71536206454f83fd190e1b6c2c789810331021655081a5108e27dc0bc8084814f2a7c159800f095e010c0d284511541003e0128a9b02e206a4581400d953e003c54d800d0022005c15f8139095e010c0d284511541003e007858e81330694550404380aa2a6c00382eb0345003e15f8139153600340088017153e003c10d88af1541003e0128d1b18822ddc03681db02720afc54d800d0022005c54f8099160237740138d0704922fb444586ad105a331405b8819000e15841b983cb1c662e1c739800f00aa3b1c02181a503f2068c08985e3082e30b4486844f00ae048c25284ad03ae07841688c368087009c6838c4116ee09245f6888b1bba346c4168a9b00da1ab435981391032001c55083fd023a010c09187df02c2219c1898c3c8133009454d8819000e002400c858f0ed207e455083fd023a00bc04bc043014d003e54f80250442351c04c809b0e66132454d800d0022005c15f8139001e076c40c80271a0e31045bb824900aa001c0a08025057e04e411086a3047e351c26480970132003405b80271a0e31045bb8249115e0f5424d8bed1be202e4189805f1bba2f542f7892306e632a40fe838f079a046c0ff414195423ad410d81a503f23b1c6628bed0282068c089888d11a6105c61682b1041608d46f880b918921da47398b011bba38cc4918c3d03ae07f448d82128443009415f80b7021a2c041b98a9f079a2a6c0068011002e0afc09c81db1032015400385830442160c09c84510e561892110caa1038a07e442387e70bc61a8c335823f0479086e02a8a9b000e06941ae81a28413009400980b70bfa0cc20d9c025043a077403a89bb0411046e423805a810b2a7c4bb80550366046c4fb8847120e08c40424219804a2a8c3dc8c5c842f06944238c4c83cb00941ec81e4842738cc6008ca9004e346c0e483490d020732042c96b0109071e76381c6841f0af439a8a3300c10826183882b0a5e1cf416c41a1804a0874013843d086e0682102c923039102160d28055153606ec045808483ff0a74739816083f3015454d8007034a037405f81a283e3009410e816b026e083200bc02502e206a40934013804a004c00b816b024d073e75b83b91d8e2a8c7248e33153e2a6c61e8065039e05846a38867101e03f40c74055953e0152097c12f025507be0128a9f034a068c4e0894e820b15e408241ed8c3e186c06e41eb804a04bc4d941e7834a06a4003861f0c3602f406e81b50fc2115435284b1021e03ec5e288c8821b043454f41e589fe088a0bdc18d02c10016002817a80cf00140334035800a00d2069c00501a501f6002807c83c70014113404f800a013a03cc00500f22a92084c00502110156002805481830014060409d800a0272090c0050241039600280e480df001403740dd800a0372042c005010902f600280bc800f0014003419b800a2a7c0cd8aa483af001415541cf800a084a063c005018d073600283f0839300141a9411f800a047a0c0c0050301071e00282948177001405d41c5800a0c9208dc0050235070e00283368077001401d4115800a04520e0c00516d9044e0028112821b00140864107800a) (ReplayFast.packedGroup 6 0x21144ad848c808f0094000810d043a00a40ba858f00562a8c0b180430422060c54f819d13422a840d2859b0a462b7c0fa8149079e043c14284af03b2012c22d89e9108a0a8a021c0b7004901060128001021a08740ba880d0e52099201dc02500022a8c086821d02ea148c57a8c7311ee12cc0fa4039953e0004012810d005208740ba88190ed22a8407a80070056163c4d0819d034a00e4310882501ba06d43d2878b164e166a01cc001004a2a840d2810d005208740ba802b06d620643b480f5000e163c046819d15120e0c3c8878d0102099459380dd078e21145ec80b501c602dc2c0839e80570004012810d043a058c36d80b7041900a65518025153e21c400480f313410066012800102c60874013813b0b2e133c1fe81ad03620fd42304017800200940b18745024d003e551849b17250036012800102c608740688211045e036a000c0011545002e35e85608003009405b80271a0e31045bb824915360004724800b001a003c0b881a913e6351c6628bed0626017c44686af002e009454d80011c9217a40048a88802f39cc5808987153e37746f885610bde248c3788ca9005230b4028878702e606340b0400f800239244d38a9f004a000472480b715362064074810f01d600ec006800b154201a475b85e9001e026c00184c9018a19ec0708733001239cc580898707be377410f8203185a1a0c00b8025004e087403d81e9003205ac2cb4019804a392403d81e900e61a8452f83510159005e01283b91d8e37c468d8c4116ee01b40138d07030a1ab435e8779105a0abc0388cc5094a12b411a805703c205542f78204801f00047248a9b103203ac2f48055000e21a4284858e801b2a6c0008e490bd2206402a800706320c7400b8a9f01d6269c0078025000200340048b010ac239244d38b0f00162a8418e80b71536206418c801701d2043c02782bf1bba39cc0758e33153e1ee40138d0718822ddc1248d1b0136088408887331a8e0f8c2288c2d028e12bc02b87791be202e461e817d0bde05bc0bd400f90d214242c7400d800239244d38001063a392454d88190632005c0758a9f0bd2001c031867b023d002e01280011c9202dc54d881900aa001c006800b06320c7400b8a9f01ca1cd40e2837302560024530800e8017009400680011c9202dc54d800b057e0dcc00488208017009400680011c9202dc54d800b0352004c410800906e60ec439a8a5f0289002e54f8025001a02dc02a8a9b000e071402080011c9231f440c81a50346105c06680bf0032009454d80011c9217a440c80550cf6292c004800a8033003c004807d0015003e54d881900023924075800700c6047a006c025153e211c0d280011c92015406f8925153620644fb800d10ea03c4255894f01ae03aa006c025078e00344fb8055079a03e40418a9f108e000472480df126e03dc54d821d1032009c00786db0262254c16d801902e206841d484908033248449b8a9b0bd203a402e870d106a0062007c025078e27dc54f88470002392402a80df124224dc1e680f7153617a440c800f00ba20d40558019847a0b1a006c0250002392402a80df12422a7c49b83c7079a2a6c2f48819153e211c0d2805501ee03e454d800713ee03ec0ac821703b226ec077867a8003163c0128049001a000436d86d7001e06e415e8a9f0086114404c4001804a021400c8b010ac237c468d8c4116ee01b46ee80271a0e09240158bed11161ab435e8cc51536000476386bb0d72043c73985a7153e38cc01c804719660c4c04d88c5023217bc61e8733185a05bc40281d70312035405481cc808f00940428019160215846f88d1b18822ddc0368ddd004e341c1248bed11161ab435e8e33153e2a6c35c81230fbe20b46628ec70d7639cc3dc8cb3062630fc0178c3d02aa219c699893d02c22b843bd8781107e0b540234039804a0124013821d00722a841fe8451041e0cec2ce816d00ea033a01cc025001e2a7c00c8b010092003405b8a9b1032015407289f7034a098c03c804303661cd2015c0250262003c00087110e0e2a6c35d86b900322c0400688190412018443a82bd11c200ac01c88c50af22a7c4b0882b10620ce201cc02500aa009c54d800703b200e42ee87e70f9a150404e8701033e0902030c025026200645808049001a02dc02a8373104e11441e6841715ea066c0ee89ba8057009454d86bb021e00645808085001a02dc45f884d116e22f4015817f03ba229c57a806107c100060128019160237747398085001a2a6c40c8d1b18822ddc03680271a0e3b1c0008af502da0c740a2809300de351c476805f0726260413283130e5600ba000c0251d8e021400c8b011bba39cc54d8819004e341c6208b770492346c0368097004a00645808e730092021405b8a9b1032001c00a800106320af454c8a9f06e6321c42483cd191e0e54616857301ae03a412881f9154222bc01285611be2346c6208b7700da37740138d07030a1ab435e8a9b198a2fb44c08057105a031a04bc097004a00344708049016e2a6c003813112fe27cc007814306ca1b7c03780930fda00940068a9f00c207e40a2820f1541025e5f6898104ca222c39586ad012e00940428019160215846f88d1b18822ddc0368ddd004e341c1248bed11161ab435e882d153639cc00381a906ca1b7c0838a9f03f20c4c06340979a8e))) (q (q (ReplayFast.packedGroup 6 0x7ec4168c37140a097a00fc013000e06a40e24017801200941e38017003e04fc160401f87fa126c15485e0802f002405880248007000c54f400b934e177c33c86628007004c36b802b005a0064009802700220034005801f18ce30b46208cb303f6001404889f70dbe3b1c2b08d1d0d2a37742a38249146e1ab435e8847034a027c05080a31c6630f401a8017134e392401c800301da3ad41228153034606dc103828f01fe0534017833d0209005e015802d0032004c0138011001a00d400f8005188232cc0488e33187a002c6338c2d03f61b7c76385611a3a1a546ee8547049228dc35686bd102a163c42381a5013e028405180371c9200e407681a3189e000c75a8245036e081c14780ff029a0bbc0eb4003804a00046208745003e002c00283fd002e000a01cc013006a310400f800b034a001407d86a501b20ff4464810f1982000a01bc0130002002401286df0e8a069404f81a7022a00cc0d181df027e249c39a80df06e500d600986df102a163c00580bf019a00d44d38032806b0094000800b003e105c0028c41140a000e0138011005a00ac00c80131c9238cc2b08d1d0d2a37742a38249146e1ab435e8cb3012230f40b489f7102a053c00187cf161100a600989a70dbe03ec019401f80122c04012400b80560014659824b049228dc68e800a802f30c400ac4b118f600da005c025001a0064015802d000200241258eb715421a545028b01198a239c6ee8ec7105a158435683b918ee002c2f781c91246057c6208c3e800b004c36b8013101e028c00a8029000a00240f54005800a00940148017016e004c012858f101e001c04f80a1014625f407a89f70dbe03b406e808b0e12331c48388a901ce00d438e40059542063c002400380260064008800d000215847638e3303ae377429180a101460e440178ae114e6080400182d50966007a014c001004a002400980170e8a001c04f8c31021612c42918c7b02ae00dc55080fb01821b7c0d289f7108e03740d18709082e113c2308875025a241a00bc0170026002401280010e8a001c04f8c31021612c42918c7b02ae1b7c01b8aa101f603040d281e713ee211c01480dd01be068c2dc812f082e21d44fc846110b22d4201bc32f000100a6009858f101e001c0f380f50cc2178c06e40179cbe005400280f50b1e004c0008025000e027c3a286df01da037406f808b198e04bc39a80e4800b31040098027001a004400c802b004a04fc0028561032627f45f6890f1bba1ab435e8e49062601940b08867187a38ca00ac0151542004c0e181a5000e02ec05f8044802b004c00a801714022cbc40780a10146208465b80291272057445581d28053004c00085e9134e12cc1fe8165034e001c04f89330a460a1c452818b06aa25f4087811f12aa1e8a00ac013002e280459781a7101e001c04f80a101461c4465b89a70bd200543d18aa102b60ff42a7800108d224ca00bc0170026004400088210b1e079c550839b050e175a00bc01313fe203c4be82ed023e004c0d3800718b6214c4814013804a00040158d4700262a8c5028028802700040138025001200ac00c801102c602dc09a821d1a8e1d1401b8aa300262c0c10886db0272005c580873518821f143dc8183045e37740ca83730626156449180b9189226b401d8025001200040068a9f131e2c042b0858f0e8a0694423805b022e27347638523050600e475a81c880772a8401280010e8a148c1418039804a00042d184c308f500de000802502c62b3c551402d897e0002015c0271a0d00660088df0802b069400381a9049e070405f81ec80232a7c0128009002a2a8c15980111542069442380b713ee00640a983e500ce2e441a18579060e00da014cc4100bd0066012800900222a8455180e5056602dc20b848902720b8a00ac02500122c04551401180020134551400f8002042c2918283027a109c232400d9ce600260128001021a009c10e80291546058c0158039001200b4114822f016e029403b80750b2e0754006821912ad00360128001021a0034438821d005205d42c789a11546058c004802d153e02dc03b80750056060c05286db0032000c1fe8977007201fc046819d113e17844a6814912ce215c1ab80cb189d00360008025021a08740b18aa3001200b41178229007200ac013858f1342126c0f2889f001e01ac03b8b1d00ea1cbc2cb81d503a221c400c83b3003a00fc1e8800c801f00940048039005602cc0578c9a8013009405b8001154600ac0268001004a00a4551810d02c60874108818302ea00e4015806b080e004400a8a9f0b1e2684004896b07062eec25988cf001e0664440810f007500e6012810d154602dc0f88735004a00040868027043a02dc0158163042201d42cb81af074a059a015c02912d600940008029154604340b1821d008608440c18175007200ac550858f1342067454f81a50b36148c02384b300822c9c087808f009200940008aa100520674551810d02c608740218211030626840ba858f153e06942cd802b00822c9c08780470966148c20b88f7002d01260248aa3021a212409e80168093091453b845b0506005a020c0250002043410e802902ea163c0158aa302c6010c1088183153e268455081a50a461e8442280491292061c4a1819703560e8409082450082105c5e14049953e00a40ce8aa1034a) (ReplayFast.packedGroup 4 0x20544d386df003606fc0448032800f001454f80250002004c007802707fa148c76385a70006005400b8c67185a163c40a86df0036001c005886d004618940e54007800a2a7c003801f019202f2013ca9f000a00ac0168001004a003c4fe80030116021c0618115019a21bc04a81bb0a46005c76382871a3a28dc2a383fd020621b42d3880711ce30b44168c77001700ac00c800d002200040138561198a064c4fe8a371bba1ab435e80650bde34740018cb3029e248c654821515c20b540f1803d1882194a002c025000200ac008800d00262a7c5518a05032627f455085a7006a002c6ee80051c923adc07e86d71d8e38cc4f28015121e040461e806500a605844338c41102a063c017403587722a82005caa3002e2a82002c02b005a006475b8aa11966092c12483b9006a37742b080051a3a28dc00588e7154620b463b85ef0056003400c8027004a32cc12582490d2e28dc35686bd1d8e07246208923134e0162005c025000228145514005804a00040028a05154500160098a9f035203f40d38b590dae2a8c084880f000a034c65b858f0f42002c12d811e806b00240128b0115450056013802b1966092c12488e7121e331401a8132801f0094000853f0e8a1cd425883fd002a003c2f04035996614f2017c02d005600040128d1d1966)) (q (ReplayFast.packedGroup 3 0x6c0048ddd0d5a158400780071d6a34740148021003a00447198ca9002e30040f98e51002a04940068e5d1cbe246c0138951153d009e0138ec70295007e015876a800b007c0024013953e004c060401180220192016c02b032500a6015882c80330064491400d801a2782013cb17000900960168c36804700ac4fe4021805a31da00ec0190bdd006e015890e802f00340184015801a2b82007c0190d79002e0098a9f000a001c40a858f022a00a2004c00916020092000c025140a0002003c3fd0002001c0c880130002001c010801d0dae148c267827d08be1174259810f1819001e0138007000a2a7c00980030b1e) (ReplayFast.packedGroup 1 0xaa3000231045f680091bba002c001800700260012005cd1d001600a400c801f0049002e0058e49000200b40118c4117da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000a0000000a0008000000004000080089000000820100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000a0000000a0008000000004000080089000000820100040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000a0000000a0008000000004000080089000000820100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 59, 84, 87, 91, 103, 122, 159, 173, 175, 205, 207, 230, 234] 0x4400000a0000000a0008000000004000080089000000820100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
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
