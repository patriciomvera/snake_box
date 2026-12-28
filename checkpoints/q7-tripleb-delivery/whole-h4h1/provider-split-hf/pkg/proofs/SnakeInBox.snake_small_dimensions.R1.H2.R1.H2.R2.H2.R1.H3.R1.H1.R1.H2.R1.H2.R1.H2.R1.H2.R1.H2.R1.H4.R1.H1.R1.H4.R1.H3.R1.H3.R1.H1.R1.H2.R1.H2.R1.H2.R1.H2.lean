import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1558fa)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x10f18d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c31847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1111d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b9)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0x12789e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1422744a88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba35462855)) (.fork (leaf 0xf21d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15787e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc598a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15687c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45288d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe61ac31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec39833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x63e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x10218428821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x10e1d1)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(finish h)⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc53897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bd)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1111a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1121ed)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18bf102ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10116f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8a1)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x1a224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469853)) (.fork (leaf 0xf61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639c71863)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b5)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x18620c21803)) (.fork (leaf 0x1622b44682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1021c436851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x17a2844e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x10f1cb)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1141df)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722d454839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1568fc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b3)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45282d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x185703604)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bf)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18c7112ae)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102169) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x111197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x79072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b7)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da39471865)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb863f087df02cd0b5643386890d690b4e5f183d2859b1d6c54642c3926e059a15bc11f025e05aa159c7a318361e9214dc29b16d50aae5b482a917a20c32154c31116d10a9e2ab8b6e854b0e941d081688547243c6198912854327dc4fc81668533265414c429f87d60f4c14ec35306aa059214dc15b12da0a664cc816a82171eb460b87a6821304240858168852f24ac4978166852b0d441a78164852724445b4415b96d625a40ad896c850b0d141a1816484ff0c5c18e816884f7406481441e983d239ba13cc1e91cd909ce0f48e6a84e307a4734426d83d2399a0dfc1bf1b05099e0df8d8084c306fc6bf425f837e35f212ec1bf1af5071e0e38d7484b7071c6b94259838e35c212ac1c71add094e0e38d6c839b07346ab4251839a3552127c1cd1aa509360e68d50849707346a742458016351a11dc1dd19e1086e0ee8cee84330774676421783ba33aa10ac1c3199d07260e48cbe8423072465e41cb839632c20efc1cb195d06ee65081df0376324a107c1df191d08265af88c281372d7404d4207917e28e2102c3e307a5080e1a581648403140c0ffc72d0f5507d6148830883e31bac3768b7a83db3a0474181eb91820a4c5b441e99cc60004732402f85d200bc17841e596c61e645fe879683c72abc521408f998e332432f808f16d507366a5817b1a99071e6b487391ad507166ac8bb51ab506fe6bb81851af106d63488b66836334dc69a8bad1a15069668f80ea8017002c6988d1f035e002c0ed81dd1a6206946708cf11a06002c0ee81c31a6206946998d171a32342c67f8cef03c6337a0d7ccf5175633da0d2cd1f19ae2e8c66c400b83ca06c40ee8cf303b633940e68cd5039233140e381af036a06fc0e281a50016409c8128c548017002c63141a5834a31c20e2c1c518f506fe0df8c88836b06d464c41af835e32a20e3c1c7196d06c60ee81db038607240e58d071a1233dc6788ce119c633646688cbf196207a40dd81b11922324c6468c8101da31fa0f4cca1193a1b120f2c1dd03b6070c68d8d1d1a1607846818cf119c6078e6678cc7173a33220f0cd0b19ea2e9c67b41df83be31f40bb8c7e83bf06c464041dd99ce05fc67441db8386073466941c383b607740e181bb0362328c6528c9d1922324c6468c8101d231fa0eec1cb1965076e0e48cc0839b07340e581c7196907360e48cc2839732ac0018cac839332e40bc8cba838f06bc0e18ca6835f06d40d78c96836b06fc0da8c86837f07140df8c78838b07140e390252046314a0e3c00b18c107160d28c6e838706bc0dd8c94835f06d40d78c84836b06fc0da8c76837f06fc0e19023204231420e1c00b18bd06fe0d28c6c837706bc0d88c82835f06d40d78c74836b06d40dd9021203e313a0ddc00b18b906d60d28c6a836306bc63981b1036a407480d8c4a836b002c62c41b1834a319a0d7c1af0362407c80e8c4c8363002c62d41af98d206965ae8c6480172d6462b400980122fec00541a180122fe4005418f80122fdc005418d80122fd4005418b80122fa4005400780122f1c0054005800a2e2c0034185800a2e24003417f800a2e1c0034003800a2e14003400180022e0c001417b80022e04001417980022dfc001417780022df4001416b96be2d6c5bb416996ba2d645ba416796b62d7c5b9416596b22d745b841639666002a0b0cacf0015057e562800a82bb234c003415b919e001a0aac8cd000d05464658006829f23240034149918e001a0a3c89f0005050e44e80028283226c001413d9132000a09dc897000504de447800a826b1d3400341338e96001a098c749000d04be3a28006825b1d0c003412b8e82001a094c73f000d049e39e8006824b1c1400141238e06000a090c6ff0005047e33f8006823b19f4003411b8cf6001a08cc679000d045e3248002822b191400141138c86000a088c63d0005043e31d8006821b18e400341078c6e001a082c635000d040e3198006820318c400340ff8c5e001a07ec62d000d03e6315800681ef18a400340f38be2000a078c5ef000503be2f5800281db179c00140e98bca000a070c0070bc6001206fc0070bc2001206ec0070bbe001206dc0070bba001206cc0070bb6001206bc0070bb20012069c0030bae0002067c0030baa0002066c0030ba60002065c0030ba20002064c0030b9e0002059c0030b9a0002058c0090b96002a057c0090b8a002a056c0090b86002a055c5bf001102a62de8008814f16ec00440a58b6e0022051c5b3001102862ce8008813f166400440998a420022049c51f0011022628e8008810f146c0044083884a002203fc421001101ee20f800880ef106c004407585460012039c29d000901c614d800480df0984000406d84be0002034c25d0001019e12c800080cb09540044063849e0022030c1670009017e0b1800480bb0584002405b826e000202cc13500010156098800080a702c4002404b81560012024c0a90009011e0528004807f01dc000403d80e6000201ac071000100c60378000805f018c002402d80620002015c02f000100a60168000804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15561f184928aa70fac1d5445396c61ecc22943cf82ee10da1c0c17b07010f365238a49079e0f320c5c18b1352276a199c35306dd0a3e0bc833283c70a34143828f03c62da22a8c39b17420e520cbc6b7180a1af20cacb63032a2ec40cb454d96de156c5f3855685f30be45b345498ab62dba2a3c55316dd150e2ae8b6e8a7f001c448453d8f362d8a1b1c36316d514e600088a0831b06345684537831e2cd2299c00511ad14c64858b68834306842da452f90aa2d9a296c85116cd149e0bf86828a4b25ac5b5409b8ce6026a131c00104c5148e0c589da85470a8c5b44521922a2da228fc90f16d104e60bd813886cb0d945b5436786ce2daa1b5c36b16d50da61b48b6a8a3b05e403c403382ee00ca0b6c18502d9066e0cd8b628a3706545b1406b800601aa0c8c19116c514560cb8b62833306645b1451182f61c1a12bc00704ad0c2e1858b688a1b1e645b145078f262d8a281c1a116950c4e1898b6889eb0c245b444e995ce2dba272caeb16dd00260048b5089c32b8c5b744dd90ae2d9a26ccaed16dd13465728b6e899315545b744ab82f2192a127c85916cd08664298b668397213c5b341af8012170205dc24f017634fc69a8d370dc502ee25582191a3e06bc10c8d1f095602ec0e58d1119f2085c233808f0422077c245820f19162e4464641af9a16343c0d781ca817733d405d8cf68327064c5b144bf96de2c7c3ed84268973030c0608164896f218c32e86b8896b36ec3db8dbc89670cc4152836c89631ec40ff410b8216049c3d9816a895f26a44d78b7a8917122c64f4219843234a223ac4751fd912b623a8fea89570864695408f811e332a233c46719b512a65538a8c873f0ae415e82af073e2a12253c50509e62de2252cfc715663f22230ced5063e3b5a19fc179067e1182251ce0b103a3832250cf2713363ca224fce0b1046383224ec7c303ee05ac00281688937392410d8e46893326ac5bd449787a22e941ed44959102213a220ca990881124e19883d6891f0f5c5eb83d0809b2da4157840500990e8e55c840915090e7e55c8b688683265c4c98b7a861f14040b984d2848b1d5c3af816684372d9c44442158ce21b320f0c34116dd077639b87a283b70c3c5b441cd8ede1dc40b341c782ee17ca0e2c76b0ec6059a0a6c14d0e3a2d8a0e1c05b00de05920dfc3a3073e2de2005c1c5091e06fc0e381c91ace073410d82150016070c0ed81dd1a8e34d46a48cf503c2091467b8d370d2e3322122cccf19c6091467b8d3719b21b02122ccf119be33bc6828d17034a34b210ac21519fe09140d88d12843709140d8821b1a2e34bc0058d48891f11ac6c841c59b4a368c2478d93038a3652247c1c91ac6096c133825188d6363a0e4c251091e086469781c904363462247cd45043234a468f8d431a6e2ebc69a42198392345468981e1039706ec67d41c98376085468041bb8432123c24981c90396122c0dd4493811e3332247c46719b9122e64e86151935122672a80071cad121674780051d2111fe74e82bd1d3d11f67ab83531eb111ee23d8fbd153e3efa23dcb631f7a13b47df44759fd2107c7f3446fa0120684805423ba0220024809421b842a341411d846703b6338210ac21b08de023c10a446f88ce337a235cd8516ce1dcc6c344698e6e21ec40742379c1608dc706446799ae19cc66c44659a6a34dc37c86f302d5118e7678ee31dca3b5476b8ec917ba3afa230c08500f111560b5817f02d1114e2fc879a8887000415a844288a32da448a890f02a2181c0b54439923210e2221c26b04c511065468c37150d0eae1f683e307561ae221cc91f02d5057654c8a8a82ab05740aa8a1e886f1a1c2fb85f288671e9c093810f02d510c65108c2f144510b64b38b6a824f1e8c09387a688570cbc192816888533c9c794837b13622daa213cb6f15c630ec5754203868e080a212c55916dd01365b4827f02d20134155439796de2c744f78ae280e70e4403983968847279c4f4816688431e545b1441f960215d45b7441d8da20fbc20dc6dd02d51066434824116c5104e1f583ed0d7510465b18173081f2d8c0a281d10331102646c88db02cd101e24e849f02d1100e225844902c90fee5b4831306a50fe65b5896d185e25ba1f7c6d102321b321f2c27f05d50f7e4b48b6a879f1bd437b8b7a879b29345248a47149605ac37786f116f50f2e7ce8a4f1f3d0f264d689b302d50f0e13f82a8877f26b44d589b302d61efc5bd43bd904a207c5bd43bb8f562ffc3d443b996ce21f43ed8854876727cc4f88166875719645b5430d861a2da21d3cdc11bad0a8639a82a0873b300436b438f96ce1d3c42c438b92e22daa1a2c42f06890e1e445866b0fc20c0a150cb1f05420e0e51e8c3314810e06388870686ff1ccc51c42018a0208021becfd1031a3f4a1bdcf27074e3ca21bbc86716cd0dd677c8f0e86e33d8c0c58f6486bb3fcc1ae436f86920f421afcb690a020c32190c3211ff90d761908ffa86b729245238b7a86a7273c2078b68869722045b343458ada15721a0c55d1786154a19dc6d317fe1b5219ccb630f2a04b43c94337939e184c17243338d0a192a195c71702d50c9e3e88706864715cc2ac430196520c02190cff7031e3fe2188cbe707b10c0e58f83018e6e201a161c93905850bf634f86ab0da50be64298c2d10b10b963668c0d0d9d) (ReplayFast.packedGroup 6 0x197e6dd81d91b79196e79383b71e51195e08384208cab1cb452081330f5519467c08f9081fb077439b80fc8c9f36ec3e18dbc8c9b378c6f5464b8e561eac09888108c931cac40781310f55191e08d816a8c8b382c4158e0c87933c9c1e48f28825320340948806858f0b1c16081648c8736ec3de8dbc8c831cdc55881dd01fb03f43d542a396d20d4c15186068c6f16bc2bd85b11e8616cc13886368c7f14440b3463d9e3e3cca31dce7104ee39ca145c28b04c5141e28381030a1918e655881dc8c6f16dc7bb86310c6b3e14319cf951f4d18c62df847d064215d4128835d04cd18be40c816a8c5b0f5c5ec83d28c5737ac6ff4135938e19c430986cc825704d4095880e8c531b5c60486d08c4f15cc26444ef89de134a15bc6dd056d043639b86711652201a082c10d020a1ada312c92312422dea1d5c3eb0db60eaa311c0bd017e059213bc8ab04ee2daa310c4df00860ba230fc0bd017e173a30ec1670be6071a30dcab5001118660e58c1d0a5d185e0fd81f90591180633286db0db117fe55d81dc8bfb106429745f38eca1d840b345f1879a17742fc81968867100405c83dc829314c428f81490865056609f8159027117be09f816f027117b63b38ab9150917ae08d811f0da517a63aa83808bcf196436d86b88bcb27844f181668bc71d6c42d45e18cca20642efc811183220322eeca4b149a05aa2edcb6303aa01040ca45d9806e02fc0b88032868b0d145b745d796de15cc3ee84248bab2dbc2b981fb0849174e5b7856f03f213222e3c03b0b8d17460ba81ca8b9f111c22281648b9b2d8c273814b0b9706445dd81928b9307440ea81688b8f09d427382e88b8b09041dc45c396c601040ea851488831d6c22042cb96c608f409f819282fb2dbc57e89e509a100e601c817d00650b2616482cb02c917064f589ed02cd164e45c8538828704ec0a18a38828f051c09e8a388af73ccc79a837b1e363bf478342619ee63d3c13045779e563cf22b8c24d1e3915b67818f1c8ad33c0c78b45679db63bc22b1ceaf1d8912267578eca88ff122423f455f9c22389a2aece111c59115622a8dfa8ab7379c6fd45599bce3802197c32f1bad092e1258db2893b36646d9449b849636b2245cd991b591216136856d1e5909b612685691e31093612685671e09093610785631de5083e0f6849b1db907b60f684851d8d07b60f6820f049a09b473c41ed83da3ac2107c47b041e157c71f447b88d61574714446b88d6156c709446b88aa15646fe445588aa122c6f44455865e11ec6ec432f84ba11ac6e1425d849609746d7424b84a6092c6cd4325865e2474492832508a911be3de81ef0939119e5b3876511021a5442743278ec2278c0bd87330e260c9a150c0cd01920a8220bcb431189031e20b80c6813b105c04e444f8b26113a0ddc1bb0af5060e0dd8d25030611bc69e42538376094c2338d2688eb15c423a437d86fa15da2dfc5710aed16f67cd8fac8b773e647d645b99f363eaa2dbcf991f5516d67bc8f8a8b673de47c445b19e8e09ca2d7cf251e7116967918f388b3f3c9479b459d9e463cda2cdcef91e21166677d8f0e8b2f3b4477345959da63b9a2c8ced31dd1163e12f8eba83d338cc0f445899c6a07a22c1ce091c3d16066ef8df28aff37846fa400b8016373a2bec00b1b9915ee6928252837715ec0dd8cfc8af733e4688423ba00208ea133cfff0475096e800900484a33ffc80240bb817636da0efc0bb1b69002e05d800b1b7107260ef8d9c817715ec128826704b602ec0e48d648af7077c6d0457983be367a11dd00304750c867fa832088eb3f9423a45779fc611d2256cfe1095915d67ef84ac86fb3eec1be45719f720df21f2cfb707c911f67da83e484f33ec413c42739eaa09ca138cf5304e10dc67a8837108fa3d721b8c3711ed115b678a85699e02159e77785639db2126e761848583da3ab212fce7f04bd096673e825884ab39ec12a447f9cee09320f6c26d08fe121473a81ed1d0912162428e9288ff11fc75041e99c8a07a210bce43042d08467208210891338f4107426d8abe09b42448e3b0936392a244c4891cb1157e712855d9c1e156e6fc85599bca122e6ea847b9b7e11ae6d5825d8496365a129cd3b0305092e237846b04ba094c6ae8d39049511ae2358d8888df348c233ccf91a19023e646808e84f7322c047423b84f608ec237900e847708ec80b427b84f6119c237900c88cf08ec80a437d86fa3f3c23d8fc486fb0df47ec43e587ca3f3423d8fc287cb0df47eb427984f23f2c23d8fc084f30df47ea427384e611f47b0427386e23db2138c27108fa3d7a138c3711ed50986130847d1eb509861b88f6684bf097c13081ed1d1909862428e9a84bf11fc754425984b2097c0f68e8a84bf121474c425988fe3a9a12ac25504b207b47444259890a3a5a12ac47f1d490936126825503da3a1a12ac4851d29093623f8ea283d307a4126849b1ca509362448e60842f09e410b849b1ca1085e2448e5e842309cc108849b1c9d08462448e5c841f09c4107849b1c99083e2448e5a83bf077c13080bb1ac209620efc46b1b19060e0c1825f04aa09346af418388d6362a047c21708ce023c10881df041e122a0c0c181030601841f24437848a10240b3860d086d0efe4d883be89333c9c79484290931155e1a68401091d01e60bc808100f1))) (q (ReplayFast.packedGroup 6 0x1fb63838f8684bf0dc47958f4084b3096431d825f1d791f0612c8eb88e13096475b437186e21c22138cf4504e11efe1bd8b6b07921f043df84988a17142c5b48ac0848309044388b6286130e0c5b48a41147a2afc0f583088f9f108c3e74289802a0a223c9c8b10f251e36067878c8d6304cc35846c196ce2204360445381b2114a274c3fd055e0f6215fc4e916dd0a8e1fe82a282b305bc0ac4039857e00e21a1c44506851fae48e842b124a1a7230cc61916cd1fa62d6841f15aa109224ec57909391f9e43e8b668fc72c7426c47df81262de23eacf4304e11f4e30987a28fa313ac0d047cf82ce071439887cb0e250a262e782888f9b17ec17447138e261442343c60b0d0d1f160a8816a8f6f0c6c178469996d21a0c45c86988f6722dc320816a8f5b03f432a816a8f5310ec21e81648b6717d40e343dd880a0f722d8c5b10b650ca6194832d16f10cbe12e832f074e197c6d347959ef63c247908f331e861e523d2cf2f0f431c2479f83708f2b09c43838f850d661c241b887951e7d1e6e37581ca8097012c02982208f331ae45fe86ba8cf31ecc33c46eb8fb21f5c0b346b39ef63e047cb85bd0b7e0c84359835d0aea1bac23e4503961e140a20ccb6708321e5e10c8c290a591e56797856d066a3bf2196ced5065a3b5a3c9c5e5114a14e23c6c423114e14e2194ced706523b523c4ced517ba3b5a2bbc57704c113765b3874f10f613722a4cb6f09922f942a4451f8c26147a3c3c76f13e62a123c2cb6303362e4c0cc478196ce072c60784dc8ec71d8c55889f31519081e55782068ef3087402482228eef37dc25187739bfe38523b5c58f1c5e165c10b837504b2167475b85b11d9a16cc77185b71dee16fc78583211e3e1acc799835d1e8615d4138847d0c6b1c1c31a446388c61b92395c7b10e561eaa1a0caab156e0d023b4ce0b1c1a127c4168b7a86870d0c13482ad05111d8670d8df71bfd1d7e2ee8a4083b72da40ed8bcf06191d760dd864502d51d661768bc905d502d605a80b702c91d5e7998fa71e863e5413887558e0e3e123a8cbc906cd1d3632c816a8e97053450d47498fb62c84577474790fa201a3a2c05706bd1d0e5218c1714791d06433813f16c51cfe431865d0d691c965b184df0e491cf650f8c1314491cee3ed8b1f15dd1ca64d985dd0e4f000c1d881688e4b010c0c94723917a14e2390c13f047a087238fcebf1dc23aac2b144e38086138c174471d963e13820fbcdbb1b7a07bc0fb816888371b6c20d405d8326017428d46d58da2301c36a405f843a017c110471b8c261b4238acb6f0e36112c38a84028e372dbc2b985490a8607e41424715850a1752361c57306c51a760c2816a8c6306d4127452596d61a7429244a5894a3e5c2de86eb0c611b06344824e8c6f129436086c31dca3bdc76f86368e1f12943184475894a11d22d8c6c10b61098636186c104c109e6252827886e31b041b8457984f615e223fc63b08fd095631d825488d709ec047846b1c59096631d82588b1f18ec2c741c984f60722125c08f04f6092a05dc27b01750936047863b04f6093478b41ed84f618ec04781ec88ab09ec047845484db023c31d827b04d9083e047827b0c76083c778449b811e09ec24d447b84f6023c23d470b811e09ec2358e26865f09ec047832e84bb09ec047825c84a709ec0478252830709ec04781828b03002c2c0457f801615fa2b8c27b0c76023c2b845bf894a16fa1bec4a506f90f9625283e488fb129423e45b58d8616d22d9c6c30b6509c6360827084e71b047a482728e131b0c7ba47078d863dda382c68d0d1e059a24ac49516cd1a1e343876b038d1c0e5498a9716f5114e06d8605083910865b184530bf21ecc210470182d6177445a8a3e82871f5c3ec887b0e6e050c0b385f301e2077237fc9311266059a274cb1f15fa13a229ecb630a7a108660984208dfb2d8c021823d0b990c9676a83251dad1bee5b48613157614c237bce0b046a383237acab115191bce15a82bb02c91bc65b787db16421382249c3e709251bbe58f8737101d1bb669b86e31a691a2e67a868b19ed0ee65b387db16ce0ee443e8c1d109d1bae1e58fa68dd3023c13d825d074e12d218dc31906362de2373c27f05060c4a372cb6908c23b8a367c3210aea0d7435941b190fa1f640d84161839a2a120afc15f02c22902364c5ad16de2cf45b346b182c20efa2bec2b907d60b4e16983d487f707ac1fd41df914e2872005c27b0afa077c6d386c50d62002a0efc1df00151b1632f8d928d873dbc4fa8f7084f735640a68d5a811f1b0c04785fb04f51b0e5b1827b008a023a360cf4d07e63d2a359d00704751ac60e480ba8d5f13e426946a9896a3652353c72b0f7a1eaa1a2cb6f0b1a0d121cac6730ce20e520a8c15114811a9614883fd073503b607680e90d991a8e36980f90d991a8636f86e116f51a7e36d86650dad1a76602838a8d3705ac303841c8d332da455c8613038a052234bc6db0cca1b4a348c4fb09a50a3e335828e8d0b22fc522468396d22ae4309853085130a2413143f387e626e45b546818ce20b920a8c151147119fe37386e516f519f6162867b87fa125a31bcef51e1a3c7c31b44e993be13a233cc7b102d506ee70588271c1906c63358806830706ec0d881828cef3b7c33aceb31d91198e6dd87c51b7919867ce8a631f3d) (q (ReplayFast.packedGroup 6 0x1ba646f88c30dd11c3e471870e8acf21142b3446b9186237c235459b908a166a1bac84506e9092e461824a849b211446188df0e0e093222ac8c311be1152136c84511be230c383826c8937230c24d447b9186237c23d470b9186237c385425d918609720c1c8c303050e9e46f83a68b03237c2c0400b91be002c6ef8df48ae3211446f88c30e0e15c2190c8e306410d76471835c92db211477a496b91be37724b4c8df1bb5259e4228ef692cb1fd45bc83f707b5258e065878d91761e324b0c817167a27bc57e873a92bf08e40e98198924f249c178495d85e20fcc10788d105d911b60a5856f08d9246643184b71232065a40bcb6f102e0d5c26084bb09862ac40a5856f03c211b44ee858d16562fcc520873692b721f420d8959873a1b4a4aac24f150214ba4a8c3b30e6a28e24a7cb69138e18342984817898212ec26284c31562205c4a7895116d115865b785610b0e150a4a8cb6f0692160c0a588ad0ade07842e981fb08da27742c68b2b17e60e0c521873503d6098c0b2817702ce194c147494f898e130c26084c509761abc1878767156221ec0ee861516de0d241fe89dd123d250659489dd117e290a49ec68908361afa49ac8810c162072494c3d317520f6a493c3f311a1244e3968a4d113d1ede3fa87b6902f2dbc26084bb098a131c2618ab112262da418786af0ece27c41a483fd10f6077430a891e8c5f205c317491f8e6e2dbc0a5856f03c211b45958a4f0611246e32e88630d12106c35e84b7123317ec48bc3f305d124565948804806700ec0194683938e1a0a489c8d9019622ec3c6462188020dba107c3eb0c4107b646f8845118607b42b388e7041d1b3e471837d0d9d01865b181450f0a0184111481390fa072a2b6c8e31ef615b479a87d50eaa204c359488f8c0a1f0c447474b829a287c620874a9223385c6f1855a921f13b428d490d845a2de2485c61315721e9a484c55d042123ae4f784be8817102c0d748e79d7e1e2476048e39fde2cac7f8457f91be37742bf47458e8a2da2272cb6f167a27bc2724235846a08c40b448e18b1a2cac40248df9ba2374c3eec7dd16cd22b6456858291673b5418f8ed6912b2dbc459854684e73e8c78d8f911e5e2252129c8c304e62324685825291930fac46448dd85f60bc23acc041063a1d6246bc7551f2923565258a2491a7157c23f45fb8bf601145b148d1808a1ad2467ca4b0e790db6152833506d91dce6f58772919b15bc11148cb880a02e41ea48c9880a02e41ec48c79186347c376825c918b094c461ccf5036a33da460c7091d9922e605c83d691672fb421248b18e6e2ac40a848af886a160a456c7dd16cd22ae13f822b063522962d5882c84a7094c37648a39562277454548a18ede144244fca3f186a290244ec14d02962872086c88b0219226e35d86b90f32011412081928feb0f843fa469d876226b434e442b9daa10ac76b48998422385471548979daa1fae3f58ed6912b1e847c048938e6e29121b8c70706e209ec31d808f090a3d02108c707042111fe383847e842f1c1c10b45898e0e16220f4c70703d107b638381ec841f1c1c1074891963e201234ec69d02d1223e3b388810f4d09f613e82628b7b3e343f68f950b7a1c3c1e58fa68067030c02880328ed72d9c3508b3710d6086231ac7071be2136470181e910e21daa01fc035007e0e42023c39b008e0e422ccceb31d9e118c2c88ef70b323c2c2ce8f1f0b623ccc2db87d50c6a1c3a231cecf08c5222606980cd0c262072442c1fb06a2025c03c487789423c4a438ce190ec2128c326486f8b5a2cf41a4854290db1cb43dc87aa90d3192c60586488f8f36ec3e38dbc824f184c440812690cb3b544928ed6826b04d444541a18ad60682430ca39187e28ea14dc29b16d521762fb81668e9b00140b5466d8cda1b3214dc74d0535216e305868a8fef2dac4ca87f690b3177445b8a4290af2da4284805709e9215639a851090a72ac425d8a8c90a327bc54244ed89da2a645b1484f96ce2cf43c0484b8d022ff42f347079c72090471b40bb8e0e02ec4238db0817702ec6e448479b7636f45e08da6908b3bb41a68eea8b83170431f484390f62d9a420c87b0f0120f6083816a80c70874031821e90772d9c59e88398ece1e02349c6930d2a059a41acb6900ae101427a483383ae074c5bc44ab8ca612aa418c2bd07a520be5478c1f150900be1f18275005d20b619883fd0d6d20ae6ca849d16c637146e3865f1b4e122a35bc2af0d6d208e592800889df2cac2c68a38837f0cd40df839889ab1354277481f96c605140f78198903b07143d1481b8c261a2a40cc87d0d121b4a2f1cb3d10fa1a242f14815967a073443e868910b5204e3d0880b9e5e3cc42508f130ad11ffe16f830c8f632ac433c87530f5d14365b187b10e2e14323f8c7ff0fe1201639b8ab114711ff602281c68fe31cbc3fe87f0900721e436f86d68fef22a4292424581960912307c60f0c1a13d23fac3e916f11fc620d86d68d6f0f8c1ed468b91160772340c6590db61aea1e7c9c70d01091612283ce86d7382c1188e0c86d32dac1b48b9f06d5134657e84d08b6b21f40e5458396de15bc2a444d98b0637dc701411d8d6e047435a42f985f208642d68b6e89a32dbc2688c2b09b109ce68f868b0305095613985b48423084412a47078176372a2dac7070b69) (ReplayFast.packedGroup 6 0x2d9c25d84c5098e1a442808b6906921f643eb8409078a30a45b783330c1a18043ee854713ba2ac43eb8b2b08120624303896304350116022864716ce1aac1a68b3d069205f2355c64706922dba0adc15b16d1104e178841305d91aa64e689c306b5191e5b380450c8e2bf459e89dd0d522c7c32346a995de24cc49881cd109e21f234dc65b02d2192679383b11e51191e5b3869b098613040f0848d13ba0114558876716561cdc42180fd08d3192423481510c8e201a353c3a70d520cba004c9cb00111a6e26184c103c212344ee8045036a12ec26284c7156214045b481a91656201439b88430d3207ac45d880f100e098c08d81890c121ec40ca80d116ce131c25d819500462ac43b387af0206041c0cb82410332053409f88a102ca072c0bc8a7f0c391a6606d80df03111a0634b869a8c6b3c9c794865b0e4e0f22301c0d901ba062229cc9dd082e0734147c653051d01160228b6689ab22a446a4417914e22ec29c40458fb6011214dc55b03ee0e9a104c913029f1fdc14d41238f7a1f0c0b540458fba13042618045083e1522030c24110ce0182022cb6702461d9c26184c116de01141ab814f13ba1f742a38209165630a440282350bfd082626184c116de01141ab814f13ba1f742a381171656201445881eb130604f41048417127e24ea11ac8bb09a9048e5b384c309822dbc0228357029e048c3ee84c109862dbc1ab850116d227742a381171562196459587d70312102411a86068247130c26087dd0a022da426384c5036a2dbc0228357029e27742a3811709762ac459587d71852102409183f305e224a41ed83530d2e17bc0c4412396d22dbc1ab87dd0a8e2cac4ee8ab10246045c5b487d7081208d430341238312037c06e8c290fba06d420d866509fa02e43cc81230d7517be49282a2824717ec09144fd81be037420d86d718021a5a11ac0db0fae045c3ee81b5043600040a387390fe217bc25c414f8fba151c2c68b6e808b2dbc1a480448223382c11a8e0c808b2d9c26187dd0982151c02286590222053c4ee8ab10ece13f22dec41b08a618142d9cc090dad13f65958c2911621eb20a7cb6f0fba13042618349029d135630886ea8223130c26080450cb204445b781b5097613142638ab10d2214045b4834916ce27743ee85470fae2cac2048189078a032c17e43c58f1a1baa17ec603043707342d98166831317745218383116a1cbc0b5415b88121a620a7cb6f0b1a151a0a4cb2b0705044e1a481e0808b13141078b6f0fba06d42de84c10976130c0898bb1027e01141f981a105e20ba4049802303120a74264854707b624a42b2820d014e0d4c17d807716d205345b38149106e1aac17e86d10cca183430385dd0e96229c375414993ba12ec26287df0dba1b6c37185dd04ae10c410d814e808b044c5b38149098613043ee862702b604fc0a684c5041e2dbc0da85bd0976131c348850116d227741e288670246008c022829d0d021aec2a386dd083617745958126878b27740da87df0d6a179c36e85fb0bba0ba421883e915320f140e9819487bf05fc13f42079652081a100c0f9020e1e9a0cfc6f904ad053e5358a67043105265b384c309821f7431383df114e2ac43ec8737126a1baa093c72f0705048e174819507d2074c1e24113898a083c5b38b6f0fba06d42de84c10976131c2618ab10226090411c823f12ba1f7c36d83c500460b7c0918b6f098213142618549069213f2091c767110208641008a7f16d2184c3d181490e720d4c09c87068227130c26087dd0c4e13141078b6716de06d425d84c71562044c262820f16ce2dbc3ee81b50b7a130425d84c709862ac418786af0ece22044ee820110c6219c0c98199008a223c39b81dd0d4e1eac305881f03e61bac453812307e6068417884d504fe15943bc412391361a044b9841b0bba053a089cb69033e1d9c4408613024e1e8c39c8123027218d41f982e900460a741ed892906a60cdc1f781128e0f0a741ed44fd8aca13f21e2cb6f05d20f1426485470aca029c03f4113822610240a446359136056c20d462796de0cf4313419f898a083c5b787dd036a16f426084bb098e130c27889dd0c6a12ec26084c5098e130c5b787dd10ce064c0cc895f0046067c09c829d099215942b584fc8c6b1f7c36e86db0bba1c1c1f981a105d2008c3ec87d70a920d242b286350e7a229c21b47078e0e1ad43c8878b0861080626284bb13ba2d9c3ef82190dc21b7c59d8b3714ce0d6c51284311152106c09682008d4f1a9c395819891a31cd41c047df832e17ec3ef469996d2184c4e383ef0d311f7e48b86b88f2b23741ed4413808a104a27ec4f109fe259226ac4d509fa1e543ef48c392a2059a2dec5bd16cd053e0a78a3e85272da41498c010a41211648e816a90830dec77e481783d628fc60c81e28ff31fec3fc8a388ffb18443fe45758aea0d7203bc0770fbf1fd41784077812601da03fc2e905da01fc3ef40778fea2de403b83da8f2b13f418d4725869219f2383c1930e4a234231dc2410a5916f62de881712c224c449981cd167a210231ac4ff12be25922dec7db102d166642288e30b31121642288e30c690dc647185bc865f237c461832e84f7238c3ca4261908a237c4618370811f211446188df0e0e098431d808f04f6121479e46b391c61aca252c8e3094918de42288e30c6d)))) (q (q (ReplayFast.packedGroup 6 0x36540e480bb12d615fc7d782dd05520de47938e210909245e36788eb037124461d38dec91d72da42308ec11d563c4c6ca81c9017625ac2bf840f0d36388424248e383d6290a27ec9dd0d922d9c55884fd11c62d9c4ee84fd01a21f6414748e3950a236446d86eb0f0221f246fc0d10fb20a3a068c76f01a2073227ecd0b118a20ac4b4837116ce3cec6ca81c9017615fc4b58df109b238840f48eab0b1e3b045b484610b2e37dc70188711c5e085c3848ecd1dc6259c2cd83fd055e2e644478b6313ba1b247d781a903721d9c37a887b09da1e042ed87c90fb604446f18fdd1bd637fc70a8e2b042219dc4b684fd02961e1420c868891bb14742cc47f3874e156a1b8cb6715620dc43b3881a805301643d482c700520dba3dbc3fd16d2206a1d1c87b0ece1e043eb87d907660e8a1b8cd95039202ec2bf896b1a16231441589691be213646fb8e0310e216247108e2f042e09645588da709160dc45b1470f901638541d386f703ed0dc65b483fd1d823884170834910f61d9c0ee861501fa37dc79d8f131f5e3aac4ee8461055e1c242cb888f1d9a3b8c4b3859b0fe61b2459e882d091e3f7477e8f0b1e3e16bc38784e70d9e247c21e843b0972347c37684c71bda1ddc71582110cee25b4783857b1e361f5412a88dd06e11c3e7c68f131ef60f2c31b85b10b6e3b243878eb31f4e08447ca8e2b0eaa1edc40547f393ba388443d87670e6e07747d78a8d150a1e0407887c902861bac3ed87f31bc604ec7ee8e0d1bd628fc6ff8e151c56084433b896d09fa282246ec7a11e5e21467938f290cb61a723dbc7d5074e3ccc32d81f689fb3e347bd83cb0f6d0b8643d876716de0b8459e8850895b23ac5b7435d8cca13f213cc279095a0d7246ac563112e159a458ca07070522463818a8c8fc33ad4764469d93661a72213cedf12da3c1a170cb6f13de224409d8b1f0e6e0b84213880f100e29f408d80fd0cd90b8617087e101e2207244dc5dd147d223e5b48281062e0aa2420c111107300143ae41239b7636f40fb817f024520de7898e0310e238bc10b87091bfe38542ca8ecd1c563b8c10889671d66166c7648636901737b43bb47578eae1c3a3efc7dd0f9b2d9c3e2c87b10711f0e01d81928f7b08446f68e2b0eef37dc3bb8dff12211ede7898f0d013d1476715821080fb01f428e47b1850e0e42367c041063a0bb222acd0b1a3e1bb422a409f9e3e16bc2bd85b10faa16dc3aa8f951f4e11f4367408385ee0e6c04f80828f5b07ec2a087a782ca1e4614382628107020c5bc409f8b0e027c1cd478d8b0e1594212478b855e1eda3a5c04704fd1cf64ee8c19164a1aba393c1eb05511c4e11f81a085e319dc4b642ef85e22e4c17746af952e1c0c1ad8b1914811a9e23d847e8cdb19543e246338b6e1d54319870e871728141c54657887a1ea437980328293225450481488c4b07ac1c8458396de1ea42c140b79e123c6c40588411e5d014639a87128073014405b8038838f1a4c0b3860d038d17e64ee8b3d15fa1cea2f1c24307ea06820adcb6902b6184c4e3866c8a7b158c2b3452d8c2a18e2286cb290f662012283c3eb05d113164548a26897710244a74045808a2d9c34440d18812105a047c08f04da3c4c2508576808b01145b180d110ce2d9a21bced50c4a3b5a219c5f90dba065a1bbc34907d610ca068c0d1008a2d8c5b38b3d0eb61f6c2964135826a059a151c7db0bc504d60bb84368233180c393410b896205ac302810a81a301145b1837701a103564948795026a2da2068c0d10fba25545b3887c81a32dbc0228b63098212ec26284c3156215242c18349083e151c54c89dd1656135408c84c30982160c5b7834913ba01145b18a990a92107c2a3858d09aa2cac25d84c5156214045b4860301a214045b48b6f098613041a485470b1a2cac4ee804516c62a642628ab105462ac426184c10b062dbc1a489dd0a8e1634595850116d2180c0228b631532152420f84d50976131432c8b670d4e141c06a884a8a0f1f3449e42a3831217e4151875b16cd0a8e28386570a7a1c443298107021e10240cb82a3092d04663a987370a1a10840b586af0cb20d2433e87df023e046442188088d5f2da440d40d187e61abc3e682e901a21ce620d819682fb1f640be46bf82fe177232bcb630bf2195c35f472b98321a62383ce2111a51be60b585dd025a10c2263cda7098d011602286f90e0e2d9c498893310fa073442747278d321a0235cc1010d711c1e0228b6715fa279459e873a8df31f6c5b34525940a149233bcec116d23aac2308676808b01145b38688808b01145b346af87e60f4a022cb6f06920112355c8bf1229164e20483c482fb19bc2554045808a05f42c984c1098a130c55881e10ece21ec3c08a770d56130c5b784c10b1a0782355cb2b0c061a64353c3d110fa1a461a984010d01191e16f81948b272dbc1a485928c0309041274593898613145b4804507fa0f42263c49b0d4d0f5614c865907f105f65b7834902f908d61f983d482fb05f402284c316de2d9c3b387dd09822ac42a3823509862dbc26283fd06dd08d65b489dd1852238411a81dc878b229c4f385928667229c2c9417d82fa2d9c344417d898613043ee804516de2d9c25d84c5098e1a444ee850116d22ac40be83570a8e30a459586990c060ccc310868082fb130c260804516de) (q (ReplayFast.packedGroup 6 0x27741a48f3b1f1a3ebc28985190a2e031c22780c516ce17e47ee80071d7e3dec03b89dd09fa0dc479d8ab11f5e026c1f18efd1d5636540e480bb0afe25ac68588c5105625a46f884d91bee380c43885890b1e0f2c7c68b630b0e2cac34c8603043e085c3848ecd0b220dd4115814506d623ac19680871c4220dc6f58de31235026e2fc834903c20f8c77e8eab1b2a072405d857f12d6342c462882b12d237c426c8df71c0621c42c4858f1fba3afc1e58f7b16c6197c79d8f8d15623ebc28985190a2e0274227809b031e08dc3c687dd03f21134710806d044e100468f86890dda21f4147832f01a237b43c0824f106e2cdc59d885f086d026e2fc834903c20f8c77e83e107d23aac6ca81c9017615fc4b588c5105625a46f884d91bee380c43885890b1e3f741e58f7b1e763e345b18faf10661fd44758239029a051409f844d002a0004036820d01360d4c20086890fce087c10b87091d9a16441ba822b0c061cbc5268b25163210c451f84ed152e2a4c28d86a10bf6206436888010cd623dc29c8855038d026e1a4836f0722011c04d824704ad031649482d307b60bbc68f83530dda21f419786971bda1ddc08c8b2b018a3bf423282111c4238aa288ce0b1bc61dca168cd0b118a20ac4b48d9516c6347c376832f1bda1ddc7108e2a859f2d8c76a8325059e0b440e8851484372cac3018699082e1a2443e841b0d02300434f86d702d619ac10d80d10fae1cd428888b1151518ee766859106ea3aac7898eb30b323b247938f290c6e26cc2328ed48abb16bc79985b10faa18ca242cde30ab61572232cecd0b220dd47558f131d661664764865b0fd618da062c1e10ae6175421281f9089a004406243b186d606ec11543798f0a106446f4227839202ec4b58df11bee380c43883491c4238bc10b87090afe13642c4858f1e760dbc1c8839b034a089c1d3880a84af039c12b420d83fa0834212422b9e260c9431a8ee30b3a259c2d88f0b0b6e3c7c3ab421f918a20ac4b48d95039202ec4b58df11bee380c4388e211c5d028610f8bb10441020e2768430800f0dc40dc8faf1f1a3cec27e8eab06923dec1e5882d1dfa2d9c2fc8d95039202ec2bf896b1a16231441589691be213646fb8e0310e216242c78077060e0ff41b88b6313ba0c141b783db01420e6c32f8391034a0e9c6f687771c62085c3848227008e143c27b8ab1000e01dc18383fd0692342c79d8b6706e213f45b189dd060a0dbc1ed882d1dfa02841c88673007e0e6c02385f907e606d417f850f09ee2ac404184ed0d9e0bb401d822b029a051409f816902ca0ec400083f90ca6034454288db08121bac42a422b91d61e341d787dd02d212ac20780d10c75089e7ee8f13076a3ca471088dc800f2cec6118b370bf23f741f98efd07963dec5b189dd1d563e347898faf0fea23ac003814d028a089c54984990b3208447108e2a844f2a2c21888e911f60d6c1e68226834b342c07a88c6814306e45588b2b0c061a642328b6309ee143c2c387f50472001c1f483e110663aac6ca81c9017615fc4b588c5105625a46f884d91bee380c43885890b1e17e47ee83f3036a0c1c1fe83cb1ef60d247c68f131f5e23ac0a2863506f22cdc59d80a1048e388471782170e1216641088e2b10160cbc07a81a50732106c12b873711c208ac520890111da089c1ad43799562237c54288db0745089e39485228143180c34c887d0d0224043548a4281072ac454688de80ef0d2427e837116ce2d8c5b483fd173213dc28782af06de0f6c0da837918462cf403b814b0ade139c36780830f1a15843ee81fb0f5200ec43e891c81070f841f48b6907fa0abc4478b630fea20cc4758239032205bc0b882df05520a1c0b281fb0062089c115822902d101de5b38379167a0d245b482af09fa0ff41ed83e906e22e64447882d1dfa0dbc230850f09ee3b045b189dd1d563cec6ca81c9017615fc4b58d0b118a20ac4b48df109b237dc70188710b12163c2cb837500ee2da41f083e907fa2e64157850f16c6161c419808303d62382041c2a905ba0b7c0ca81b880ef1214143804707360aa42e4827f05ba0b7c0a28195032206ac11c807701060282242c3cb1ef63aac5b1865f118a20ac4b48f8d1b2a3ebc2428d95039202ec2bf896b118a20ac4b48df109b237dc70188710b12163c7ee834916c608dc3c681f90972388468f88370dda245a242c485074e231c25c81b9027e23aa242cd95039202ec4b58df11bee380c4388484923b18042e640a1814205b248bc32f1bd923ae1f083e916c61fd441982390f0912166f6848486f313f45b482af07fa0dbc0da8b6706f223ac2fc8b6309ce052c1fe8349112a07843ee81fb00521ea401d887d0bfa064a475cb6907fa0dc4157891707963dec27e836f036a20b477e8b671e76342c4628f8d1f5e17e43b3841903723f746fb8b6316d20abc367882b12d223aa48bc9dd16ce2ac42768a8d0ecd12161e58f7b1d563e347898faf0eee17e47188fdd042e1c2476686371d923acc1088e211c550de61a48b69055e13f41fe83db06e2143c27b8b9916c6277455885871bee1fd4595823906f2052c27385cd12be0b7c3b682a9151a07ac5218a0886f3342c462882b12d22da41b88b99055e13f44168efd16c62d9c79d8f8d1f5e3dec1e585f91fba245c5b482af08c20ff47608eab1e26) (ReplayFast.packedGroup 6 0x1d9c10d83711b2a2d8c1138ab1000e2d9c3b3821b057a095c68588c5105625a46d3848b06921634148846107fa1b3c02382e71ef60d242c680471d5636540e480bb0afe25ac6f884d91c4207a42c782bd0ece3c4c5b18faf1bee21ec70187811e7621c43e487d70fb21f6c7178de308123f7410b8deb1d8218e43848dff0b2e1854766888f1dc604440fb870f12ce0e9c715859b0ab608442af867708fe25b42b18f0d0ace3c7c05b85af0af61e8413885b106a10dc65b488d911b60a3a1a8c7ed0d650b9e217840708d90b460a588cc851f21ec375878084af010c283423f88020f62115c1cd08462a32113c4ed16ce2ac43b389dd1519087e6e2896880cb0194174421b9512310454242138c9e1d72106c4ed13ca2a320f8cb6f13ca13420cdc6350f49026e1a8809a831f11bc6de417989ce11b2068c2bd0a0d02b676f896c800f001c5b789ef16ce2cf425f406585ea0b9a003c0ad16ce2d8c003823d1562010c4ee80d100ca03440038ab1057a0d2424b81790eda1edc0dc4179815a001c06882bd07d60b4c5b1804305d2139c1a4849716ce06d427689dd047a05e4611818f01a20af40038349092e2ac40d487b6831f066c0a684311496293443e869082f302b400382bd07d62d8c02182e916ce13b446d88d913ba2ac454681cd031d019604484ed02f2308c59e83490a0e0fac15a82e7012601940f8816f0de6188c0fd808100f222141eb80e50ce61a2443e8353015507c6558881a81571b8c3694065856a0fac1a485e316c6010c11e819505961bcc31181fb01020f5c072878d01560fdc0328b7882f32ac404484ed16c6010c542876d02f106fe5248a471102184c36883ef037b07c42ee40d196c627740038043156216b4068876d150a06f454640d18b5a2d8c4ee8007008602b45b38ab1037e16b45b189dd000e010c0568b671562236446d82bd07d60ba42768a8d01a2063a0dfc089150a13b40bc41bd857a13b42834179859603440bc86f30a0d063e375828e818f122c1d340c583f207ec0b240ad815a001c5b482af16d202c61a4867a815b001c5b380ac815f07e42a287ac815b16b45b189dd00862ac43b386f5150a13b415e8506813b15cc77e409b812e0e4204cc7d9051d02265458c23151d001e5b3800716de2cf44f784be80ef100425c848e800f001c03b8b6313ba0d2427e837116ce2ac4044816f02e2027404d807713ba2d9c5588098814f1f6c427409d89ce27741a48401091e030425c87a9088611b4527881681132d8c00384e702960d2427e837116ce0274200848f0182195c23685f9011207842b085d3014e23ac3798928813b2d9c1b884fd00ee001c4ee834901362d9c03b89dd1562026204dc87d0d1215bc5b185f903c210943ee81fb051e1ea4068803b12390266595887d0d12086c08c88d911b623d4375828f118501fe0d48784800f001c75f807713ba13f41b88b6700fe06e415d82b51d5636540e480bb0afe25ac68588c5105625a46f884d91bee380c43885890b1e17e47ee83cb1ef60d2479d8f8d16c63ebc10f82170e12026c15d85f9069215cc04e80a71d5636540e480bb0afe25ac68588c5105625a46f884d91bee380c43885890b1e087c10b87091d9a164415e8417056a17e47ee83cb06922d8c32f8f3b1f1a3c4c5588faf1656180c10d8401091e38840da84b902f604fc1678ee312ce166c31b8ec91d660844715880b074e02b404380990e6e184c28a81b10bf61872056cd9516c606940d488e10f0a07ac11c823f037d02760f085d50386109204dcefd0c76084404d8faf1f1a3cec7bd83cb0bf23f747558d95039202ec2bf896b118a20ac4b48df109b237dc70188710b12163c10f82170e123b342c88375057a0d245b18ab11656086c30184010456123c71081d1028a0dac0da878506f20b3c41b8241184637ac6f187c90d81026e0f082d10802123c71080c1097206a471581c3027e10943c2820b0426144203fc37103722ac45b384fd00ee1a247558d95039202ec2bf896b1a16231441589691be213646fb8e0310e216242c785f91fba001c75f83cb1ef62d8c4ee834906e2197c79d8f8d1f5e087c10b87091d9a164403f80ab014e0dbc1ed83f307c63bf41ba863b0422026c0a68145041a08ac70580d90e5e293451f843103d613b41c880470736176c0d2869d074e0fe46f687770cba121204dcfaf1f1a3dec1e585f91fba3aac6ca81c9017615fc4b58d0b118a20ac4b48df109b237dc70188710b12163c10f82170e1218ec1088ecd0b220dd41a48b630cbe2ac471081a90f0a0de41208c231c56202c1d381a5072206f443d873703d618c451f87dd149a293c212822b041605b203fceab1b2a072405d857f12d6342c462882b12d237c426c8df71c0621c42c4858f06e2087c10b8709000e3afc766859116ce13f403b86890bf23f741e58f7b1e763e347898b631f5e026c05680af01620cb40438099012601fc77185db05de259c1f1859b1dfa027478581451e3e1a6c2ae409d9d5636540e480bb0afe25ac68588c5105625a46f884d91c0621c42c4858f0b2e0dd45b18785048238844938e2f0cba085c6f187091bd63b341d8883681373aac685821f042e1c245588b6709fa01dc3448d95039202ec2bf896b118a20ac4b48df109b237dc70188710b12163c2fc8fdd000e3afc1e58f7b16c6))) (q (ReplayFast.packedGroup 6 0x128405285ad041204041ec8efd07c21bd411b859f1c2a16c428e8eb31d9202b47838f210ada1214469855b074e36ec6de86430c9e07cc0a787f5083e1614241854c85f70abc17d83c105dd08de7058e0d046e2432173c42f02f215bc239854c84f7139c36782e6813b3f74784827b1e420274153418f831e36ea3abc73110391d1e7ce8a4f1f3d0b9e0a5856f0ef20b9a393c3fd06dd1c7e14e848e8a4f0bec177429982d60a6429342fd8d1e02cc17e470b836a1f7440942a390ce0a8a2c4c0cb019e1e4a12cc58904b107a60f482588b1f16242c7432183d2163a12dc32104b5094619082508b37259c2cd470792ce3c3237ac9671e1502ee05d896a842f38c410b46f19b8e25a20a4c9ff02911b66606876a8abb15745b3428f851e2d9a113c22716cd0a3614688168c231dc430846778f1a2dba2afc55f16cd105e4f08416866724ac19944eb92be2d8a122c0b304890a26008828887af0f5c5b3405193c601421a8c4eb06a114be2978b668cdf13b442945e98fae278c39a85e8813b02742b646118c2221ec31c4657858e1e9a323c7d90cde21ec180462d8e6a151217ac2f505f6125a2ecc87b0b672ca42d94571867a0f9c31645458ce21d1a1adc3cd0a460d6a29ac56f0991012e4ee804b000e2dbc5b38b3d0de100ce15d80328a570d2403b45038e6a081a11fc349047d02465b1816f059501f6060809100f911fe4da882116f511ee4db8502873f05c40b7816485ef1c2c23f4263855e0fac4648be7119500ce0b88032846b0abc202822d887a10ec25c83d106aa0a740b8865683832da42308ec11d5611ec23f84851e1238842b841bf90d6217c1ad40d59c16383411b822d0f1503461a483f90876098a032cf211e121c1c242404b80ca2d9c0038b6315621d9c0dc81c10352012c02180d107d61c7c59b8b3b0b5a08f437e81950f0a13b40a6813f011210c415e85d9138e0a7c0da80b9037d03465b48b630096010c5b3876707d60abc38f85ad0161012e00386ab16ce012c5588767150a2a2c03281a9038206e400386890b5a13b40ca8b69055e21ec1cf823505be0342025c00700961aac5b440d186920f6a025c0070d562d9c344804b00ca0af40d481c103722d9c0038ab106220e7a025cb63057a0bbc06882fb00ca2d9c003804b0b5a0d241ed404b95621cdc44f869d10f62ca45b182bd05de0bec17b8913035206e43b386b50dea1f7c38f841900761e14207813f04fe0a740bf80d507b2177414782190b7a03c442f84b90f5e098c083852b0a6a012c1ca80090db22704357439f90f6245411a872686230b74323423586a6101435140d1857a2d9c068868882030fb4188823481a3001c5b38b631562034417782fb020216b41a483da82032ac40038b6710c61d9c03286b50dea246454b81010431056e0a687848203220c3ce83cd113d03461f683e3020101965b38b6315621d9c2a2815b000e034403282bd0ced056e5b78b3d13de0e7a032c15b036a151403283eb0b5a0b4a0adc54516ce01941f585ad000e2ac4068815b0e670d2428940d18a8a01942d682af016101965b18b670ece1ad42a2804301a22d8c5b387670d6a151402183eb00c903465b480d113ba17b2235c767165221ec320814308d1082619e84a682b72da40ad888108d5040639f84b70202082233dc2990bba19ec0b5415b9102056a104cb13041116f606d85bc840b0cf4102446b8e662222108c46b042115165b38007156227742a2455f8f92157a2a2c76710f6190431c869d0e6e2ca42a2866d0fae050c37586690cb21c1454280e9101220fc08f86bc8e9715bc3d484c889772da445f84ba8e3f2ac454286b5057a0ba2351c67116521a5c36986a30bba227c521872f116e106a1cfc39f041a095a2d9c6550a19107620d85b3083918ce7c68f7b079618ca389c88d00111bee1d385588daf0cf435b46b98c161e8a1c5ca0307151ad6276885313b91a7659488bd13e2201234cc98b13122182341c97712f2218233dc8b70a6722a4299467796d222fc341465383d6011a318c82b12d1187e770896c87af1a2443e83d68bf30cc4253c3e307b10ebe321864f07910ea66dd8dbd03ee07cc1d483af094d1546148874a85cb15441cd839506a60b922dac6050dad15fe5b48f13116618da2b3cefd0c7512967c184a48ac30b1c058455d8d2616d20eac1d500d514be2ae852e8abf218c1eb855d9846093a255c4ab02cd15163b3887b0e6e11a229ccb3d0e7503be0b380ef103914665958b1f0a2f2dbc1a488948a2b342c6ca8b631a3e1bb419740e181c2036c06f87008a27100445c45118fda3e52283c2e90bf61ad227eced512423b5a091c47f02461fcc2af40518f960142268c7a9088512167558b691d82118429e44819daa3b5c432884488df22ec37d44658c0e1b52227c6b90d6911362c382a6880f25b43c4871e875b3b240564231875a0ed45bc411396de163408940b7846205b2003c007016e2d9c59e8b6f0b1a16b41a4848303c1026e200809a87f312e4310439d87d6187c16943719c5e085a05bc1f116ce2ac40038371043602dc2848b69073a279c20b43d78f92218c29743b7876e1a721cec09903990de6340841b07390dc600380b70a122da45b388d911b609c21a8c5a307d21c4a138c099039a089e375887d0f01026e2c684810136173a05bcb671562) (q (ReplayFast.packedGroup 6 0x1cbc525841c81df342c68f84550dda234c251810080f72dbc217858d054d00a6294807b157e00a407784c316ce21ec3b382e103ba16b410d80938282024a077cb6300f62afc2948029022e01145b387d70ece0b841ab887b01fa1cdc4ee813712562ca410384690bb211ac48a898101de2da410d880905ea20fc08f8196826f01ec55f802916ce1d9c4ee8b630a5201147558d950392369c6d887c91bee02ec6f18def1c060eb471083710e12002c26c858f07960b8479d835710f603f43ed8fdd1f5e1f7439b8f8d1e261edc2478137028204f40a388a311c22c9428c8a93152e175c7bd82c11dfa166428e82130916060c4628d1f0172342a09bcabf00522d9c3758632805301ec55f8b6710f61d9c1d48b6f005216b43e2402996ce1d9c03d8abf0a5221ec18187b713ba08445958b2507962d8c0228faf07522dbc1ab8fdd0c721cdc3d58f3b1b2a07246d38db11bee02ec005848f036a11cc4168461055e3bf41ed825307da122c3788df11c061364438860103c200a41ab87670f6e123c0da887b0abd00a66f18213042e0964710852f0a3a04dc43587c10b2a0dd414d8b630a3210ec22b814b087a07ec014816485370a6c55f8307120623cc483839b147e1ac41ad429b9d823b34372829a88e71d9c5b4881a805300a43e143a993de04aa181c73716520c044c0886085830f24436849884231cdc07e808f900e023c407420185821e42095cb1f0e6e0c0c37780fd011f046c095407b8a52142c5b3887b0d6601ec2d6808f0ece16ac10d81410dd603c431c408f8d6601ec2d687c516cd01ee29486b306ae2d9c03d87dd0fb611ca03dc10d1d5636540e480bb0016369c6d8872b0a521acc1ab82af04a6122c3788df109b22d8c6fb8e03075a163c5b382f50d12342c18c8efd06a23cec27c87671f5e118428284f317a221ec2858f130e1e1d5c2c683fd1a3e378c10986a50722011c1ed86ed042e19cc1d4807b0e12192c1008211046e16541e48eb30d4e0dd423184890b3a1bd40568f1f1e0e15ec78d87d51e5e09543d087ed10363b042428e211076023c7ee84a48ecb19143b0c6f7031d0bd615782f507d60bba3abc767078d1cae5b3850b16d21d9c40d470f8b1a155c061809b1076078235cc3eb12511ace5b78b670fb621ec41d464f81ae0f221d6c871075a193c10f45298a522dbc025452996ce1f6c59e87c48427378c6fb86f10c56084a1d6ce19107214a214ccb691d8211841d641518cb20a62095ca4102a204ac0b542bf96de1f6c15f45299c3221c437b852884b71d7400181108477096c11d4647938e1a8a321c23711a518fe33586cc8097011402545bd81b216f231dc8810d7117ce3e08ecc88d321ec39b8647165217cc0ee80e908d10a6e37a829a8c6721ec3b2860b03b918be2f9863e8b5f2c7459683a68aff1cdc07e87ab0a4e05aa14dcf7b1e263c7c2d785b10c660a6c3ea81bb06d618d4799429b9ef63e34760857f0c663b243ea8eb51e66234c32d86490535187659584ef03d6201c33983988a93107c57e85488c37229c391420f8572083a2c9c7c90c5e1fba0adc87d16c6184c39b85f30f5e1a2c0ec81950bf61ff430e86eb10aa18040ad458583c22cac39b886088d31794375846884cf1cdc0a8425184a2099a2b6c7370381038639580e08ad72d9c3e4887b049d0ec6766859106ea18ec28e83b11c2914a60fb821e86470cd419145278f721eec5bd4201840216d2076c671138e03b40e3448d8c4e2fbc1d34473891a120c2a343f597de13221e7c2af07b90cce4f38332878f218c36043c58306122a1e0cee30de90ebe19e828987c624a2025c04b09060194025828916ce2cf4089427b869209ea1d3c33d0645084e405870f1c2a0e9c002821286330abc36b83e30a4d0bee46c840911fe1d5a17bc56b07ea1f42173c08101c908862b9808d04410a2614489e516ce001c57e87488513012c241804b00ca044a13dc58d0a8d09c6309888b079d01962618064811f15a404783af0aed070659488bf10c1027e383809e82473c8479941019bc637dc17b409d964e186a049c0f10dd5019603285ad07ad01965b38767156216b410d8b6700ca236c46c827080cb16b45b18b67020206d420c80071562012c10d82bd078e0bbc0498be70b46378c7d780a51b2a2da4284828904a60c646d3849d091608dc3ef87c50de209ec3ed8deb1bee3b047558e211b2a072405d800b1bc637bc26c832116d211842cb8e050ec20dc43848ecd1dc6166c7ee8f7b062e0c7479d83c717ce168c5b184a10b5a37fc70a851d1d663b2405687070b3e16c4376806516d20c5c6f185ad088e04fc17384a1054e027420f8573090a1fdc09140658c4612e46858d1f0a2a156c4698065090a3ccc784856d0faa3bf43aa85730d661e8479781c11b7636f40fb81ef01160db2173c5290b0a088c104c8ab04520c6a0a7c76f0b260732080cb670b5a04043e487c482032d9c0038ab10b5a04040a785ad11b62364138410196c616b4003804b16ce3aac7108d95039202ec0058de31bde13641908be71f5e2da4760850908c20abc6d3859704a61d9c43d87df1b62122c3c086f10fb637ac702876106e21c247668ee30b360b9c17d8df7020105f6346817c829f086c3b783c5039a1c140be41019bfe3dec7ee8b69055e11842798ec11e7638845f385a31d56) (ReplayFast.packedGroup 6 0x1bac75f8faf0052197c6fb8d951a3e060c24e821f0796014408a887d0282236c37585df024204a408a887d0d122ac4070837880a307340b3822b00a2215459b870d0252378c7558d95039202ec0058df109b2380c438858f10fa1a2479d82bd15623e34070815510fa1a2415e8691092d055628a84730d22202c2ad849f07b6085c48483e30e12159a04dc09b0225051e6f58de310f6157a094c48302250486526812f0861047e56e89330455045e0228ab100f213b45b3808913b903a659489dd10fa1a8c4bd88c31472290c078811e81a3236c14d40819bee38546ff87cf0c9901e618180d10052260c4ee80790a12245203cc04503e20c0c068892d00f22ac45b38b690102236c14d8483022502064ee8b690d1225fc4c38983130a24ac49781cd125a022410d85210a622a4c54b8b3b01fe03a4089842f088e11142958081103221f436d87d70db204a40b58807161204840aa40e9838225040c480e9079a19640cb86bb136a06fa068c0d11d822d8c014865f1b2a01e468588c5093a087c6fb81c9017637c4701887100161364755858f022e11842cb84f70a1e07c41a880d5055e2d9c344814707960ff4022830306ae3ebc79d8319091e1e5477e837502b6378c2af887a82b738845b1865f1b2a342c462849d043e072405d8df11c0621c400584d90b1e11843448fdd0a123e3428784f71e2637ac03f8837006603047bd874b0f5207e432b414783e20c0c5b387db15ba1f12068c029022e14241e58f8d0a1e13dc02281f106060d5c7898b630cbe365403c8d0b118a127410f8df7039202ec6f88e0310e2002c26c8faf15622d9c18282ff060e1e2434486cf0f2a0bb479d8eab06320fcc1f083e90bf6163c77e82370e7e378c6f58dff1c2a085c384859506ea056c0a088db05423f74710807f0a3a051c2cc8f7b046a174c068415b96c607c45588b67008a0c0c08b835713ba0c6477e80290cbe365403c8d0b118a127410f8df7039202ec6f88e0310e2002c26c8eab0b1e1e2428783050f2a0fa427b83e1046e1a241f982ff05da17ec39f8de31bd637fc70a82170e1216541ba8f3b0d9e14241e58f8d1e263ebc15380891fba388428e807f028e11a42cc41479e4e3ca432d86490d3625241db82310b92104c11c8229048e067a03fcb630cbe365468588c5093a087c0e480bb1be2380c43883e907c208dc6f58dff1c2a085c3848e210a3a3acc7678fdd1f1a145443e855b075a234c24486371ef6052c0dc807e822f01140f8830315622d9c5b4811715ba24cc49882a7039a236c1134117822e120c08941179bee2d8c014865f1b2a01e468588c5093a087c1d48de31bd637fc0e480bb1be2380c438800b09b22ac45b3804503e20c0c1ab89dd16d23aac2c786891e763afc7d78f8d0796045c15e814111b61bac1508fdd028e217c4358e2106e21c240ad80330aae0ebc0608efd07623dec11687a908d5056e5b1814111b61bac55880e110fa0d7423980d9149a1cbc51f88f70ece1f141ad87af14ca052c37c41478d1214bc43e41179bee2d8c014865f1b2a01e468588c5093a087c1d48de31bd637fc0e480bb1be2380c438800b09b22ac45b3804503e20c0c1ab89dd16d23aac2c786891d7e3ebc153808915262a5c22b8ab1054e3f741ab89dd01120f2c7c68b630cbe365468588c5093a087c6f581c9017637c4701887100161364755858f1e763ebc15d81170482217c710814703761cbc3018b2b0e7a078427e88371ef61ea40fd8148828f2d8c15a868915620b84295816f027e1e140d4411787962ac40708b630cbe365468588c5093a087c6f5868913ba051c526872f147e04f4558887d0a5e045c0dc815a828f3aac5b1865f1b2a342c462849d043e072405d8df11c0621c471083710e120aec15a8fdd1f1a37fc00584d90b1e1a2479d81470aae14ac060816f03f204fc2c182cf1ef620dc1d8875d1dfa255c4a6844e88af115c42f8e2106e21c242518fdd07963e3479d83af1dfa11a41d844a385c2180c58c8b250e7a1a844e186d50c25115e7ee83cb01c23e345b1865f1b2a342c462849d043e37ac6ff81c9017637c4701887100161364755858f0d123cec1ab89dd08ae3bf471083710e120ec47bd8a09045a051c43e872f0a5e1f740a4447390fa038417a837911ea1aa408a8a3f0e6a1022235ca4f02f10a863758add12661bfc150822b039a1cd450385c088d33dec504822d880208b40f085d31656238c068445792ae25341f1850685c32a5c07082f510fa270c354835d06f21cf41708a4302d6045409e82fd02cd051e17a887d08363004297835d06f2065c08b87d70fe205ac40085f5028e059a1d4cb670751115606c87190b2503864ee80e0887b2ca43478705109a212446187351302201a1d6c241047214bc3fa87dd0ced0ea6344887d0abd0d6e0dc81a910f61d9c300819881db1de40b440ab8d12157a040c92f12560a5c43e80ec80f32d9c01481f106060d5c5b1804307d6095c15a851310fa08f404886f30c461a240fd8081091e01e407283530ce602aa153c93312620734153430383e2012a150c2a10dfd07060e08735052d0bd643e868085c3278c39a8a4083e32d9c5b781f118760b020f8cb6716de2cf40f842c196de1f6c58f84e4854f2b7c56e8a84853724ac4978b29117e230a103cb190a6d04de771859a823f))))) (q (q (q (ReplayFast.packedGroup 6 0xe9e1d38b6e882712345b7432386462dba13dc27b16dd0c1615e8304846b0d4c11a440b8f2e2d9a0bec92f02f90f661f185c687af147c5b442a781160a9a1dac7e316dd0ec62d582b9075d0eb6010801d03ed0e863a9815c8597010c165436996d609bc1d08368875317740b588b70e850e962e58b6286ff1f7420f8ad909910cb61968b6a86272da42a8829106250de65848b0f16f5031e26380c686cb09fc1b1cb6905522e64189427d953207c2132c26504f90d6e5b780c50c4d0d1e06f80db1562216219cc17316c50cb6134836283cf2da416281e6814f029c5b341e78a0220d20f2c1690b92079c0f2432b96d22abc25d40ab81562d9a0dec40503790c8655789dd105d0c660da83d8862f022c1d28366861f2a640218b6285ab2da4284805705aa215a185cb6310ce1d3c210430583d623e427a430380ca2d9a050c27f033e022c05040c79b4e2d8c6c984b5018d0bfe4f98ab106fd0b8655d886084733cc43d040538116014c05040498092014a0d4c2390445069e0d481a709e90b565ea830a854f2dac3a8836480a72dac0298751054d0b466f58e0510e10afe55d856c854f014c0248364807b06d41e84035806a00f41e841c78812071a150c3fd05370a44023428396de15bc21784c881d3177407486070da107de0fb8b630969094e5b787db0e39093e5b488bf138e14c204cc75b10ce02643448796848f12142b4423583d6240427a42339152233a100c3470401085618b821484632a644ee8208845f0dd42ce409f8b42027a0cfc317063a067a115c87d045508b61418317062908ae3ec86188453188c1e942098e2e2934218419f833e082210ac2810625083633c87ae827b278430d409981322cf45b74129818a14d208bc1eb117e20d204ccb3d153204a403283490cfa045c162843f10ce1c9c0da8433086a0ff41ed83f3109617744fa850103e210c438b871102d621f404c88670eb629fc53781150b121fa40b38b2b048a290c0f5860e825301941a4867d022e0b1421f8727036a10d41fe83db07e6212c4fa8a9910ce10cc2ee81f1086204a43ba85f710fa093c08a86eb0fd204f45958a6f148504a64a9894b05a9045e162806507fa0d2433e872707b606d41f988670866212c43381b5069204a408b841f153227740f841c98d12219c19c81c883e3177451184d506550726433873883831b441f780e8809f013c18641bd89720f620ddc62307b106ae0b4827f009e0c520cfc233045e05a20acc1f902b1056e196864282ab24144808078828317c41e686590f3104a62b784350d12219c2d58117899221f408b411f8bee065a08bc7dd0a5d04563ee824e81e7162c5bc40e9948e29240de40d58b16102a057c61500ae1b32052c1770dd5028e26f830e813f136c2f1409b90fa0852032c5ad167a2dba028cb6f13be12fa003cb6700a2001c5b78c3b058100a670a8216800f2d9c3b380a30052142402880071306277448a4007814600a42848f8d09ee001c2d58faf1c42168c02883570b5a019479d8d95039202ec005809b1bc637bc26c8df71c060af40528b6716c6197c789809f0052001c03280510282026c05180e916c6052c2b783fd09ee2e642d185ad057a029435a888f0d9e03540bb80f3015e10643bc82d102d208bc114878a81ab16b40a08226813f3dec4ee83cb0cde03547558e1904a611841908371093a1c2410f85951bd637fc70a851d1d66118c2cd809f0282236c113409f8532027c7ee87db109e21f2074c5ad11b6089a051cb6701461d9a068c2bd0306231468f8d0b017210041f583d88147001c0328b6911b601440a085ad044d026e003809b0b5a0f5a04dcb6700a22dbc61d82c0810f13b44ee808880cb019400385ad15622d9c261821b0ecd01fe2b2844c80f3290c60c8a3e80cb01445b78c3b05822d9a028c00716ce019415f400795622d9c01481f100f2001c02882bd00960d5c495892f039a01fc2848b9901a21ad453a843d01d2101449482dd055207ac48a407f800e07c4028804b125e24ac5b38b6911b610243758b290c590146558804500f213b45b3808913b9001e022807903e22d9c5b180290cbe37dc6ca81c90176002c789800706ae0144284850f1f1a026c15e814100fe2d8c273807880ff1a2405883fd1a160f6c462849d043e37c470184d910e201fc710814706e237fc12c8b631c42028c79d83cb13ba3dec27680871f5e2ac41d783e1022e3bf411b8eab1fba3854384851d0b323c9c794865b0c9225144a383b50462172444e8a2511d6293c39481ab023d01fe15e84ed13ba02c46fb835707fa0f6c1f986890796050403f887d0f92218c32e84b70bc22c4c36e84d5022901fe6f1851516c6197c6ca8d0b118a127410f81c9017637c4701887100161364405821704b20ff479d85090a1e0d5c0438faf1562118435b8efd1d561c242ca8375022e01fa08fc22902d9045e56e8933039a083208ac45502d5026e022807909da2ac45b3808913b901460f88045000e01e42768faf15622d9c5b180290cbe37dc6ca81c90176002c5b48ebf022e0af40a088db1e761a2475584e71ef6047c7ee805100660ddc1d78e211a163bf4462849d043e37c470184d910e20c841b88709028e37fc04d8f8d07960ec2028c04503e2001c1ab8b6300f22da408b84e713ba2ac45b384ed0282236c08f8fdd1ef6) (q (ReplayFast.packedGroup 6 0x4c406241d98a1204ba03dcb6f0ade01ea0aec9dd02b90636523818c83a30ae42d584d28363217c254808e83033c9c4d58f2882b3120c0ac41639d822da4230859682bf112c26683f882b3121c27a414783020642098c3f1065904be5b483fd03e9046e2ee85e5070501c65b481e7058a101402b807106bd02d605a80e4821f369c25a85ca821b0b441b840e38fae228206ac41f0ae60b02068c2a5054e05a2063c0c70ab5020e7938f290cb61a6c3948003010502de28780d4811f217c4358b7a8103111c0ac406b83a2051405b405b8b2216544738ecc806f16ac0714025804a347c0c186310aca2d9c02d85150d1207ec44087dd0fbe14bc03286ad069215845b486130da20d4c3798496804b0094006801501890096012800f002e0312012c7dd004a16b43e64025806e00940358b670fba1d9c17b406b96ce388428e81b116ce1f7414a86c110be21ac44587811786378c03580d301920434200834911161cdc558886f167627cc595862f04ce023c30e8a41100e046c407812f056e000c30281630d961ebc0af810f16f602041a482c707f224a410083f306b2148c1df8b6a8103114415e80d10a5609940888631010101ae3ee810d08020d245b386c110be1a244458b630f022f0c6fb873700d610041a48b670d122d8c3ee86010c2e174c55883f91a16000446281670c62182c31d8deb0f5e05cc6ff81d91c2a382c0fe878480d72ac44378b3b1656201c08d880f0ce61b1c36586390f5e076409882c90ac20b1c02b8d0b0c420fe449488c501d608041438147073237fc03a8e1502220b8c16b806a85932ac439b8b6908120f5c21c843d11450a563b38b6683631cdc1c381b116560d240f0424382ca0a543d842139576206a071c3530692174a036c8c50915016e0078017018900de5b3887b0ece00943ee87cd014e0194089402d80661c7a012c06d002200342a5854100b627d45b180250aca18c40c188c51a3e342c01b8213057a00b416482c706962da4558851301c62d9c044890f0c262ac43b387370386206a109c4b90c4100965b3806d002200342a0805b004a01b4008800d0a96150402d8212804b0094164824309721882121c06d001a016c008854b0a8216a428a402593ea1d9c5588a8b09da01b455880110a82016c39b82430ece22040068b63005a00941638b690c26159c0e1819484870fe42e0851484270af41fc85a90a29070e0ec87ae80db01b40628b6700021d9c19388630e0a15aa036c2430a76152c2a7854103f6070c062806d03c1070e0e185cf0426138c31842139c4214746fb8b671bc616f429d854b0a8227d42b28deb1bfe38541b586f70b2636545b1849d04262ac424580871b4e095c28a840107a20d9407a86ab0721164e4628d0b03061ae468f44e3918a342c0c186b91a3d090e29d854b0a821f7415e85930bc2378c710851d1bee0af42de854b0a822d8c12184970d720fac68f81830c6237ac6ff8e1507ee0ffc27182368b27342c46286310aca031428a806d021a10042c986208bc32d9c3ee876705ed17660f580788b7b01a42de8d1f030618c4062800d0aca14542a5854100b616a22e9c2c9092d16f62de80690a96150402d84b9091d16f62de81830802347a237c46f16d1172e6d8821e8b7b01a431885650b8216f22e3c6930c7e059a2e0c1fb0a96150402d85a88b7b100428a45a98de60fac11445659c421ef200fcb69003e00842b245a196c60e940c881ef121516665b3887d0a5d164e07a839080572da4148858d007e00aa1a2cb6f066a0d12015c4470b9e00ac01384f48a3f2da41548ab10a3d162600384f48a8f2dbc1a485470e6e15ee595856d93ba2ac4520420d8e9e08322b3cab90fa508561fe82148acb0ff41b2455f912e02b22abc23102d5020e5b1865b0c9221442e480410f0a146c0a680828a6b2ac44494531800e2daa294c6970a43177403c42cd95320b3228fc2bd0562086a285c7410f09141e59b886b08f5141652689dd147911a6396863a809f2da413f8509009e11a227cc17d1185103e2768a99081d06be28781ae89e713b454c85da89531c0c25442e989da0c3c174432d96d602342b9832c89cb1b844e086d289b722042de40099646221c556800888b32ac4489421d88b2117410e436596d20abc1b2402b80de00ac0b244d78ece2ac454244d589ae140426944c787fa1a445b444c387fa0f6a25fc1eb100912ee4e3809a896f09ac3c844b190f61e6a165c2cb16c51296062844903c1046e407811b100d128e5b4832b076612365578409151511ce20085f886030c043348b290e6e21a407e816b0bba22dc522446b858a1c9a234c6e702d1118e55884b0814702640518b6288af27bc5578a84862f2dac1988316884b032c059816193de2abc0b0433391b20cca1facb6f07ea10921c1cb2b0b1a1cd41c1445590f60e3a227c197023a20f2226cb6f087e16ac08943978b520ffc0d740f38b0e03ca197cb6f05860e5a063c8c5018d080e374832f16c501de101807682a3037c06b80dd02a110f662086ae839307245b141478c62051a1d1c3a316cd10863ed8814838f07340e3406190c60182094c12916dd0f1e3a58b6e85f723f417d42fd81960bf2195c0b306550c5e18b8b6a842b08545b4422b84562d9a03fc07f16dd0bde1e38b6681470ac4051408789be021a121c24305ed) (ReplayFast.packedGroup 6 0xe022e9c5ad0fbd087e46b821e8ba3044c22283f88b9f152c1e486090b9b1cdc55d87ae84232ac410845c793ba1582216cb6b133210b22e2c9dd155e191a093ca4d024d160634b875e849736541258de30b0110b632c842c8b7b1f5c2de45c38d121662270cb670d12129a219c68910ce10ca258c7350d0911963f2893909c10cbe344832e87731b74232432f90fa0d72130caaf139a1502053c87d014d09765b383b90b8a1f6c43e85d10f0907de6f18d93077e37ac5b1820304ba226437b8de30962226432281f684bf1dc4197424d84c2093477e837b04bd129e433875b081505d6273814b0082170c2e6817508310f1e5b780c1018603141e3443d880a129a1d1c28710690bce5b383a282571f6c43d812a801702ec00541998482219c0cc42f1863a0bca014cde3070e02ec08782d11bee37ac6ff8b631b4e365403680291d8223042e58eb305e210f219dc667067515163ee8544838b071442d42f380820bca24dcd0b093507fe1e4854b03fd12de6f1865b0c92171c25b45cb9bc6043c6f58da716c6365403685808b8f10ac1b5863487ab0f540b5421f9f4e087a2e0c21b11b60a3a2dfc08f032d16e675f8b6906e223042a183c1113210ac19243a38c220e8a10bc3c5042d07f60fe8f0681df16e46d380ee8b7b1f64204418f96ce22045b486130ece17fa014c0290dee00a410b8645031e1fca077c0ef0ec2234a2dcc64511a515d67c185748b4b1cdc2b6459b95321d4c54641ed9d5607b22cac3cb0ad5164e15c82048aab10042aa45918f4a08e432d88d50ad10ace39b8abb0c26222c15945819bee37fc44c87650961043e1c3810e8a7f235c29ccfaf0b0109ce43c853e843f09cc10f40e99492291c07486650a7111f67d7847c87cb3e9c1f241df93ce077a10fc3e506fa087a04ec87f0139087e28582508307060c362821e8b03158c7d3825108fa142a2b3cf810acd09b6755841e84c309b4798826084bf3cbc12f45798fda16e22bac7ed1f2d15ae3aa85b88acf1d547cb45659e423cd226ccf1f0b49002e00584d88ac73f742df437d9fba0df2285cfdd0ae906c64ee81b0839b27d4285411b87660732064c0c902350cbe611832e876b0ed45b7445588aa2d9a2a0c87f0a81144e2898b6e88d711ac5b5422d855e08b20afc44902bd007e00f8b6886b30d645b342038496080a17ec8db05f90f46364883084970efc1e8421f8496087a2b0cab10ece2a322afc9dd15262a9c044455b86ea167a2acc55f1e0d0bce27382f2894f0abc253454f9176071a0fbc6630f8e07da266cb190e050fa61f485a307b5099e5588266887b10f426684768a9710a40c0854a83831aa40e0421b8ece2ae410d40978182025a2a6c6a901d1152e29387be847f03142a6401f8502007a05cc0b9047d151e43e85c683fb3ad476481fc885738344138e0a81af035c06c84808033006400d842a8a873aac24541f78e9a07da0f3cb6b03f20a140f345419676208a0c6caa71526063227dc4fb087e074229dcaaf128107460b981d08a7319fc36941d983b22da2299c1eb0a41148e0fa8f0684fb277413e41e58bba05fc0f244238d1e1a34211432f8ede0cba28ec0ad08ed0d0e1a181bc89173acc245451592221bea0a7c76f02fa0a5c0a7445782ea05cc22b44ad895a2dba289c58d085e150a245c43909150a26198828888e712e4239450f955e1e1a206cb2b0f52150a16acb690522103416a44a591021c6a028c9df094a0142285c43f1135138e23083c0893b378c25842f384ea0bca235c08d0d85104e30a849c87332dbc0628412856310d4158439387262f941cc41cd82ce073442a433f8b5611aa04bc097067d122675a8488856f2d9c3b382b6845316ac114422d8a12015c202822c89ab0ae435c44d396c605cc26f85da83a3137c0e8429b8b1a0a6a240c48108c22da2087c3bf021e3652245c3c1091613364738ec885db0c6c17644ad967a12b21dfc3bf043e1bc4423806c899701942d582cc898b05ac2ee84c4896f234c0fb87f289631bec1e284148937347c24d43b585860ed224dc6ed093512a63f986c507ad08565b482af0429129657e81cb0e75127602b87a2878b37dc3f941838306087c378884707890c9e1e889111b2a12d2086c5810219046e066811a84f709ec2a3424b864e092a245cee50de911de772870688a33b942cd443d9dc61c1a02dc7c100b510e63e08ece883f1c2402d42179c2e085a20ace170a3902ee05d8dee880f02ec6f8400b8176002a101c2030ab10f5e101855a87a3080c6f643bf918a12721c3c8c50af1060e0c1849c8707036c1db853281a303445b542c590ce0b120afc4cb02bd0ac615884d486d312c45b3435f894a2dba1acc767056d0ab615684b6869727bc29c4339915e2dba17ec0c905f9094e1298b6e80132cec004432b81920caa09ec92b02790cb65b482af025d043626c810d03d1091646d8244864f060c2bc42458c1a0912129cb3d13de094a17bcb67015721f405542c981320ce2163c8330a350b16120816f0a15072e5b38931126607343448ae115ba21f40e542b790f6029a153c08d0ae60a9a124ca070d0906be1248415035d0a9e0fc8720853f0ae414f429988ee05b214acb6b06620da2132c42d04030fcc1ed41fd8532101c0564133825a04cc21841f5815a187c4738562826304c45b541e796d6))) (q (ReplayFast.packedGroup 6 0x21f4001887d1a160e1c17b8de30176347c376818305a238841b8800b03d23654463824b00b63cec755848b025e2d8c27382f702960ab42b782130e4e0d241fe83e91e7611940d98171073e02dc09480c50062116c33b821d00c6061c17640039d82150c1ba819b091216742b78513156237dc07783d7003e234c32286f702220d94001853283373c9c7948181085203644d989ad156215fa097cf131a160e1c17b8de30176347c376818305a20dc400581e900b6122c244854b0c261732049cd0b1b2a231c79d815b1dfa2dac01784611e260e1c17b8de30176347c376818305a2002c5b3887d0d1238841b881e90496016c2e08ec10a860dd4049812f01b218f43ea82550ba21e9478d81cb084d04be1a48f3b1e26277455887670ac20a543ef8eab0cea109c78d85650faa09542e8819b0f4a3dec0c0863500f61cf432a40939e26342c1c382f71bc602ec68f86ed03060b440178b671c420dc400581e91b2a231c125805b1dfa2dac0ad8f3b0b82150c1a489dd01260364244856f0a26158439b87df0af5024e2ad83f30d1221f41a48b6b13ba2ac43b384d70ac21f3439b8633081607741138641152e2a4c42f8615012604ec09788610a4228fc59284af0715072e755867481b30ff44ee8f271e52196c31a89b3009e0d9406c81eb156214820adcb6b03962bf41a58b66805f00bc54c8b69155e27745b3808911b20912042cf13041218d4244402f884a16b4685838705ee378c00580bb1a3e1bb40c182d1031e2d8c32f8d95118e080c10b826d16d22abc75f89dd1e760d441a48b671c422cf46118b3b166e21f434481f71d5617cc33a80dd0ae60f8c16183db1bee0d4c1ff83f707ae056c2ed87d504aa0bfc13a84e707b20d1401784b302320214206415b8a3a056c29140dd96d20bdc7558d0b1b2a231c68f86ed031e07dc344887d06920e1c6f1800b0176060c1688b630cbe080c10b826d155e3c4c4ee83cb16d63bf42a1837501ba184c39b84650b9a06dc2a584890ade144c0708df707ae234c706842b093e256c26381c10ff60c2206ecefd03fa3c6c2b280dd0a1f1f54288861088cb1a2443e8b63155e3c4c4ee86130e6e070c2e6854b091215bc0a584e70a261e140cc8601022a1f5c3ec8149091910965b48b670b810ed61e0848885873c4c1bd853908c204da0b0cb6f167a277458e8465155e143c044842502c20b0c1da8a0f0e4515a63ea8590896f1e9425b80dc863b342c463831c81bb3bf406e44f79a160efc18ecd9508bd091e27b831484731a2444082f883db07b42b441d59e261e9411c84b7048d010618e804103a900b600980c1005916d60f5801488d31a3c3b88ab11102182c234841c88ef1e9423b455b8692130a244cf7b0ab612222cacab113ba244c1a3841c8b2309542e845399d7e183c75586748a473afc3f0861e84f3176c21387d51e36235c3d282788877176c213843a891316c42c842799ef60f2c13c445f956227742cd443b8faa3c6c12a87a50ba10cee36d833a869f122429142ad88760d3c156445d88ba117c26444778ace15e429c445188ee21dc22845918c7a1f5417f457b912a28242bd40dd8aea03742c841fd9d7e07f22bacefd16d61e9432785908ad315a42ba45919d7e16445b441c383861e8a20bc409082d15de36e85b48a7f040c3d742ff9ef60f2c29f429785fe0a5a261c2af098515d62bb85750ac511be5b48167081211ba2acceab091111f62ac859484f319447d182788683265c4c98341112109e62dd847d04f1187e75581f4864f3aac193461184aa1842105c20b07e909e613c8475047518766fb83d687031bac1c04617855e212c1fe8616825f0abc1fe812f07b60aac30dc2d70095186606e80df07fa0f5430bc3ed07b514fe2db853e8c2316ec29c459d88720f0431e87d504aa1f842138f1b0f4a14442dd84d90b3a09422e8c5110b76136411d859d8a160f2c2b140e3829a038a0cdc8d70b76136411d850b0ac611f4330819b0ca1165678d85650faa235c2ca84d904a2142c3a3856289a317445b7401580220054268447d9f5211f21becfa706f9158e7d3847c88733ad421c42799f5e09e226ccfaf0ac511d67d7847488a3114426c437586ea136209bc1370b39183e228859c8b3f04dc2cf447788a2167a0fac1f508ed0c9e0fa8f08815b02b4784417582ea2d8a0fbc32703ed12a659e8b668497092c5b1411b8dd6046a253c4a716cd11962328b6e814f029c5b340c78952031a2a0caad0a810c9e0c1832684db0964136460986e2043413646038066025c0b2414f8ee2053a071c9e90e62038a111c19f01420514111442396ce129c21184408bff10fc05143d587aa2daa1c0c38102cd09164338689048a1bac2cc45c18ece086c46c85c085f716b43e687d90b560bea295cb630102044c222852a8bf30abc2e845c18b822d9a17dc2fb043511e60e589e515fa2cf43a44179885e04a40f0826b088611e40bc409d96760272255c2970e0a12aa2e8c113088e174214ac76710ea217c17c40d1852a03422c4c2d70b1104d619981348beb185411a43d985760f6217dc87b05f6063a2f1c2d7000d060e0c1810e8bc336545b183d701de234c2698110813b271404e45db9e260dec31e449d83d60d8a077c3d701dd084643d89dd0ece08421ebcd0b1a3e1bb41eb41f7893a197c0fb43818e62) (q (ReplayFast.packedGroup 6 0x293c146409b96de2cac58c8b2503c21ea47c68aaf1e26277421b809b0782291c244843100f218d409688e50319048e5b3887310be14ba071cf8d16de0d24685838705ee378c05d82d11c420dc475f8b691d5623043048f1313ba048c17b8a93152e342c1c38de301760b4471083711d7e2da475588c10c123c4c5b78b2b16322c940f087a91ef6026c24f8df70c5616e444c848906ea19d40714123824e18d419283c109120f1c50481e30029038e7938f290cb616c44d9847c81373c4c24c84370769002639a8248800b0e1c6f180bb03060b441b88f3b001204043f04003800a000c0918b66809f2da4195833302cd00262a1863d0faa09542138f1b0f4a15e426c804f0b5a002411d404f8af2136412880099bee07b4285400381c604d400280031f1a0ff41ac815907fa000c7c68291026a00143388b2913ba035c0ec804f06c62d9c30a817f063e21f43448009013618a440184e5131225d436e85dd0cf61cbc5228aa706f2052c38186a1011e2cdc23d415996d615cc1f18b67062e013c045414b904a14da06bc3fd1116052c2d6811302b2035c5b34135800a09c2071c00516d209c2031c0d10eda13ca013cb6904e10016002802716de0a8c5b34027804e000c7c680e30a121634002834907fa018c18940e3800a2da4029ca9913ba2d9c3ad85e9048a033c24640358d120bd2013c0031f1a1634002818f05661d4c44582910c7218541a483fd0aa20aa2002c00516de0d62002c3590692000c7c6858d13ba014c14883fd054209fc1c88673004e16b45b3868901c621f4284836503560c54557835d12b2098400280af0dba1b7c370895b11f624042ee872f01121334522402787fa0a440898727006a111c222848302ca009c18a405396d22d9c02985ad0b81014e0018f8d06b22d9c79d83490b1a044c2178487088a3dec09a8b63031e000c7c683e30baa175c1cc83db073e170c0bb824100a504d600c8b6a81c72d9c44582f30552035e3b3852c80a70d4c43e8b69155e2d8c39b86130ece0cdc0e1866b0f0a038c23740199d7e0bdc5b48eab1a3e342c3768d95118e38841258675070e378c00580bb03060b441018b63031e197c10b826d065e3c4c77e85b906ea16c4130887d1e260f2c2e086130ece2cdc17285cd0a9618f43ea856b09b2094428585630ace1e9478d84271daa3b5c00c80d709fa0c9449183b70bba0ef429387b906f2081a001c00300a6048c5b3405380a6000c5b3875b10ce21f434482a3022a0be409a83e3067a0e9c1c483da826b2d9c029800316d6138403dc2f70bd205f409a875b1532128c219887d10ce1a244ee82f9022a0a8c59483490cee0ff430b83e90bba05c40cd856f0a2e01ec22e858b02b60c7c18d819f0cf606a439781870a09066e1a48a9913ba08240f8867b0fd20c7c0ad4187916e22f442e81c882e32ca423187b30a69014e001805316ce048e5b7867110fa1a24004825305822cf43ed84e5127224dc578825f03621082042c5a705ee0d441f185730ba60212029c00301d20d645b3812302e22d8c5b483fd0b5a022c43e86710d121394004833d05ee15cc4ee8ab10ece08e42e9814b037e014c0944171800603a40918b6907c6156a045c87d0ce21a2427280091652277455887370ece18cc2a2808b0b5a08e414781bf117a14d2045c33d0ae60fd4045415b96d20ff41c6836281170cf41f18b2907b608141a981b5011504a602785d906c9048e001827081d32dac07484ad16cd03a617b8d1f1a161bb46ca88c702b62d9c5b5817101d2388412582711d820e1c6f180bb03060b441b885f308c2002c0f4805b09423bf42a1859f069216b479d868916522ac439b85451d5619d421381230faa095417f8283025103a63388b2913ba2da41958aaf138e0ccc5b38b3b166e21f434486eb095603a4258417196d611e45b3415b96d6052e3388b2913ba2ac4445871316ce1a242e387670aee139454b8a93081606fc42f81b10a6a0d041bc8537116e20a41de816a82531a64045400380060d645b740ef864e3c6a017c6bf0a69001e55881c4800700bc0018007012720b42d684e08117277455887371116114c2c040079a1636544638b6300060cd417b857306f600bc2308f13070e378c05d8d1f0dda060c168800b1e7620b471083e30b5a0dc40f4824b00b6001c77f80d1045e0bc47bd85b101263b04077854304f1001e685838705ee378c05d8d1f0dda060c1688003005e38841b88d95118e092c00581e900b620b42d68b6707c63cec5b1857306f6118478983cb00a2024c76085f3026e03bc28e85db0faa09542db84d90476142c2b188d71ef609d4178836d0116001c10a816881df342c6ca88c705ee347c376824b0395024e001802f105a16b45b385c0810b028417740318a861222001c15b1dfa2dac01784611a160e1c17b8de30176347c376818305a2002c79d83fd0692000c01885ad0ab600f41f98e2110960dc40f480631d82058c5b38c2316762cdc433887d022a17c4042856f0a2614642d2408585ee342c1c38de30176347c376818305a20dc454c89dd010a0f0475588c080c72a644ee8aaf16ce091446c808880631384001c349005e0ff479d815b1dfa2dac2308f131a160e1c17b8de30176347c376818305a227740058b631b2a231c04985ad1c420dc40f4824b00b62d9c6118b3b166e) (ReplayFast.packedGroup 6 0xf0476a889705be0b740c2841b0aa609042d040a196ce2dac02a8b69004e134403285c0804f2da40298b6716d217040c78b670d122d8c001801d004217240a28095004e0cf41f1887d16d22abc0c2806518460f6c26380e10b1a044c2eb85d5088a18041cf8784812b2cf412e402796d2014c17b8b6716d601545b48efd0006061419784811d7e3aac68583871bc6002c05d86ed1a3e060c168858f0b2e21f43448261031e3cec1d683cb1b2a231c1018e21002a085c2f985430cea114421380271e263c6c2b287d504aa02140328b37184603747c6806b02260d4c21783b91ef60f2423b408596d21702035c1570b1a2d8c0a2801d004217241a4836f0226121c2388445072200fc035816d073e19cc2ef87850fba082a02acb3d00a100be1bd8f130cea150c21d40158a2a026a001c00306b22dbc00a802f07c60ebc19e8b6700ca108c2538b69080a0c62023c17d1532141c2f488670eb62ca44ee87370d3a0c243828381079a047a017cb6b002a0d645b78b67008e00bc03d4047802a1382017c01516ce219c01787d90b8500be5b58015153227740018359005e2dbc02a85ad16ce141c2028349007a2cec43384c307e605042f4875b008e052c24689dd15621cdc2b6807902522cac3294055802a1382023c02f008e342c1c382f71bc602ec08782d10016005425a8da700060d645b5802f0082364c0368515042e09645b78ab113ba166c2d687531dfa2a6479d8f13025a18847c68b671c42210c075850716760c2c04d81ff00b600c2020cb6f156227742cd85ad0e6e1d4c2028a990692130c3108b67007a0fcc42180eb10ce141c59d87ab02821dec218402f802a2da40294015802a000c1ac8b6f008202145b1802f06a22d9c1d780650b4e0154202807305ee15cc4ee87df122a028424e408580060d645b7804116ce0ebc03285c080e70cf41f18081068500be02a800306b22dbc0208b67075e019400a8b6305e60214137802e80ab000c1ac8b6f00822d9c1d7806516d21702025c9dd122a07ac08b8363034e06e4188892906ae012c16d82d9032900260be8333029e0022020c0030082101400a8b6b16520d645b789dd06922d9c012804705aa01cc2d684c300aa2012039c00306b200545b380250082011c16a804c80ab07ac08b89830c360d8a026cb2913ba2ac439b89150ada171c341898314061492023c00306b22dbc5b380250692101459489dd15621cdc43d876708261904447802f0b5a130c26883f3122a11641a3898307a900be5b3876710f6190455887370f462ca44ee8a850f9a03c40a1828f009a22f40174041802a0d640018b6916ce00965b78b6b066605f40a780090b5a22fc5578b2913ba0d2449484d107e614ec28184f9091a0bf45018a05085a0622004caaf165227745468a8511b61024004811a802b2d8c00a802506b22dbc0018b67075e019434482f70ae602143b385d30b8e09a4137841909da11cc3ac813f01d9009600a84611a160e1c17b8de3017636541df82d106b22dbc0018e2106e204347898f3b16d63bf409a814b1f1a04442d6862101d6036417b800306b200545b781110b5a1884075834912520f845b18135080200b40a58f8d00ae3bf45b58d0b070e378c05d8d95077e0b447108371021a3c4c1a88f3b13ba2abc0708eab083e0094595858b024e37dc31a862b0912122c44c8e0b04b608dc0cf8281048d0096685838705ee378c05d8d95077e0b441b8810d083e2abc7c68b6300662dbc1a484011e260d440d781e102b2009402b89dd1e4e3ca432d869b0e52010403c80e70c490096244848b004a19dc419807300ae011c04a8307050e090c1cf805501f6073a06ccec102c6036424483c11d562302075cb6f06920ab41e3407380ae03d40758073008205a2088c00306b22dbc00a813502963e3402b8efd16d61184685838705ee378c05d8d95077e38840868b6708023c4c79d815b1d82223c0b180d9045e37dc75582f71bc6342c6ca83bf0c560e1c05d82d106e20f2c46083c10c7a1f5412a85d10b6e1e9426c8f1b0476109c28586750ac6226446b8689022205d47bd415b96ce17020accb6f0ade0ab43d4823e82970d24200822d0522142414d81aa826b3bf45b5801508c2342c1c382f71bc602ec6ca83bf06b22dbc0018e21021a2d9c1a484011e762774558873710f61d9c3d184130c8204b47c680290b5a2cdc59d8689125207fc0478163026a2dbc31080c101860d24685838705ee378c05d8d95077e0b4471083711e263cec59581e10f5212242e58542826b218433681eb02fe0f0a047c3f30e6e2ac44ee88ff11e6241c481855f05c201e42908b19079a154c0c5808e80533e345b3876710f619046ca8d0b1b4e01b45588efd16d60e1c17b8de301760efc710810d1e2627742e085c70f9a135c7608163152e050c7558b251bee172c01481ff0cea0dd431e84270faa3c6c12a81d50ba104b61ac8b6f00062d9c3b38ab10e6e21ec2098349080213442c6829100ca0bec2a8851e802b2da400a8b6700ca170204dc3c508290056685838705ee378c05d8d95077e0b441ac8b6f000638841b88ebf16ce2da475588c116c6063c0198aaf0c120d242008f131e76277434482890c4213440168b6b1dfa3e34071808911b6236437581230a0e026c0938635064a0f0424483c70f52139c135801508da)))) (q (q (ReplayFast.packedGroup 6 0xb0c7c682ef005e0d8477f400b801600a200ec689004200741518b63028a172404a400b80162d9c00283590115002e0058029800600740108027000a024c5b185c905ee05141f1855b0b4e2d9c032833d07fa0fa443e86890ae627743b385c10ba6158417c841909da066411181b7004b06e40ed400b804e00147108d0b070e0bdc6f180bb1a3e1bb40c1810d05a20dc400183ad16ce0f8c2ad8065063a005402d80931b2a2d8c2d3833d07fa0fa478986890ae6118479d836b1b4e0284558876706b2174c0808ec10d16106475584850872156430a822303ea02b41618df70556176c78d8f8d049a15a2002c00516ce2dac0148689094e01ea002c00b16d600a40028b6700aa009416a802b00ca0132015c00500162d9c0148b6b00aa009416a8027080a012a014cb6713ba00a401584cb156100ae002800b004e2dac5b3802900560b541a480550d12156c39383f301d6219c3ad840b16762a64283814113ba2ac439b887b074211542b68079022a1f64595813b0fd20e0411985f701e20474106402b9532141c2f488670eb601544ee8aaf088212340ae84cb16761a3447c85f90ab601e41f98140805300ac0148b6700ca27742b084ed0ece000c00e802100162d8c2e48145069200140138057080a1a2411c8041058a06640de81b9074500ae17b800516d62d9c02a80270e4e03ac2ad8689001600a416a8f8d1c42342c1c38de3017636541df82d106e204340b18f1300ae101477e8f3b000606140208b3b166e00ac43d87670e6e2ac40c084290792152c3d780f901fe03dc0c685be80571224015854280831d9c0018b63028a27742b0841909da103c1d281b90ffd00a6001801d0042002c5b185c9028a2dac5b38185155e00a4070804700ca2abc5b189dd0d1221f420d80410eda1dbc3c282410bfa065c3ec85fb0812021c0ca40478006061417b80291f1a00147108d0b070e378c05d8d95077e0b441b8810d16ce3aac20f8f1316d6015477e80271e761c9c075802b091612240184041950a16f43c040318ece21ec2e08b3b166e173a015cd0b1b2a0efc1b58de3113237dc3154029800a2dac5b3805509a201942e0400b96d62d9c02a8027000a10144ee8ab10e6e1d9c43d84130052002c2cd84cb16761344023400b96c62d9c3b38737156221ec3d5800303de05140148027000a104c07e8b6b00aa06144ee83490016006c2868915009a260c032861880532dac001818515622d9c3b3887b01fa0f24685838705ee378c05d810f05a2369c02a80051dfa009c79d83ad13ba3c4c710810d06e2002c01481630082132c6c9872709a201b40758f8d002a00c2014c00b1a160e1c17b8de30176043c16880051c420dc40868f1316d6000c0c28ab116ce1d9c43d80fd07921cdc3d580270826369c02a8efd08c23cec1d68b631b2a05140f7806d002a016c2a1801b1f1a00a4032872701d6122200dc40506920fa426882ab065a169c0cf84910531002e0028b670ece21ec31c8ab101fa2dac02a8027120e0bec17985410d12156c2688b37011d0016005800516ce21f43448b6b0036009c01583fd0006061414881d906c6185418f841d0d3e036c33d402b9f1a03a403d84e0801700145b3887d0d122dac02a801b004e000c0c289dd0692002c3ad886709c210cc17c81150e4e185c0b5806b07fa1424015811280d7099c1a48b2b0a321fa413e400b80060074010800516c617240a2802707fa0d241f48b6710fa1a245b58055003627745588767001602dc03285a709ae158420c840f036e06e40d681db060a01aa05bcb6b00362d9c17b80550d1221f4002800b1f1a1d9c789802708c23b0468586ed1a3e060c1c38de30176388408685971dfa0b441b88d95118e07dc2a1837507fa0d241f48f3b00060dac0c2855b07e6035c39b8ab1000600740108b630b9205140c289dd01b6114c30287af0206113c1208785036606dc0dc81ad016e08d403581da81af0f242ce861d11a501ae0cf8079149e05b2005c767000600740108b630b92051401383fd03b201ac0db806508321e12002cb6710fa2dac00d8ec11a160e1c17b8de301761bb468f818305a2009c00183ad13ba002c6d38ab10e6e1d9c24d80fd0776145410b825902c6001406b807b0599035e00180271a3e2dac00d8ec116ce369c24d887d0ece2ac407e87370776342c1c382f71bc602ec376818305a2002c1d68515042e09640b1800500aa03a406b8f8c800b2dac0c283c90ece2ac443e868905ee015468586ed03063bf4230836b075a27741e58de31e260d241178e21002a00146c98d950ef61e0c3bf8a9909960b343da8617032e2cec2628b090db102be558884b0ea6042a00dc027000606141fe834916ce03642c682710006061406c82910142142443e868900360e6c1c8867312b622d45258383063e23bc057831481b31a24130832f155e277407082f512b6106c0b588fb120205544e187f9011229240df8703032e040c13940a18ece084a013cb6916ce009c05083af00ca1702050cb6900a62da45b380a100ca1702050c003030a0bdc5b48aaf014203847c68b6716d6015401380251e2610041a48ebf1d56342c1c38de3017636541df82d1031e38841b888c10c122d8c01981451dfa3cec00e83db0c421a2401687670b8221ec59d8b370b9e03641a487a9078e16d42c240d98912) (q (ReplayFast.packedGroup 6 0xf2c00a8461114a2dac77e8e210bfe028c04c815f1f1a10d46ca8d1f1ef60efc46386ed04960b44086837100b6014400c8ec1003e17cc27183750b6216dc6fb85e10fc2109c78d85650faa235c1be82510a160f947d181d50ca100660018b670b56005400488a516d6028c0af8099059217fc4ee8689155e006200acb67002a1a24253401b955e03842ab401596ce00245b18003002a112415c85ab08960fe427d8b6902e62abc4ee86890033098443e800316c6137c3b386130e6e1f3410c81c30fae1f6442f886b032a07042fd854f00f100565b4800316c613ec0b982b909be2abc2d581d109fe13c407089dd06a20d24344887d056e07845958587024e259426381d307b60654005c3e305c614c2004cb670d120024433874f081500265b3818f0012000c15c887b087e27d41fe8b6309be1a2426784c10ece2ac410c82410e6e03f40ee82130776185440f84f5061a07ac13f817f0a410026001818f114a2dac1fe85ab0ab62d9c1a482b90ece2ac40048b670006063c452805116d50026226858503d621ec0ee86151206162428f400380060af41578b69001600240b08b668013000c15782bd16d22abc0c78015056a0aec0628b6713ba022454c8b630016002430180810d5500264ee8003055e2da455782bd031e005415a82bb16ce022454c8b63152e002c04e855f16d604f40be800900ca01dc0bd808102ce14ec17e8a490bba280c50283cd0cd2054423f842c802b000c1578b69057a2abc005824f0c0e2ca40c789dd16ce0cbc2ee86850f3d002e00182af031e00640058f1300060abc5b48aaf05ee063c75f82b505763cec15e89dd0796342c1c38de3017603145b38e2101122a647558b631b2a0efc16883710c12230400d837b012e180c1cf8081027e3e3400a818506d6054c1678df7027204dc31587a911323dec33a85b10a3a16dc2ed87d511ae158c23a835905fe142c364823a80332dbc00c8b670039006600182af031e2dbc2548b69057a0c845b1802116d6115c00c8b66804312b45b3401580060abc4ee8b69057a2d9c00a86c90bd9005617b8de31a16277400182af16d22abc15e800b16ce022454c8d95077e063c5b182b50576031400d8097073e13cc15283490ae62f5c06880550c0602047c6813f09da13ac1bd8ebf1d5638841c380bb05a20dc4460860906a2197c2008f131e7619dc1d385550b062cac2c58f7b065204dc2d882ff0faa176c28e8675002a069425f83928037000c15782bd16d22d9c4ee801b0d9217b200dc003055e3bf40058e211a160e1c17b8de3017627745b48aaf057a2d9c0448a991b2a0efc168837100360dac0c78df70c5622642a1818516d60154304834908023c4c15a8f3b091e14ac1e38f8d091200c200dcb6700060abc4ee8b69057a006c36485ec8037002c5b38b6b00aa3bf468589dd00060abc5b48aaf057a022454c8d95077e2d8c1a48401031e0aec79d848f005a14ac071400b80060abc0c7800b16de006c5b380a7003a1db400cc33100060abc5b48aaf031e2f5c15e89dd095a035400c401b80162dac2568b668017000c1578b69057a27745b3800b0d9217b2005c003055e3afc17b82bd16d22abc5b38eab1bc6342c68f86ed00a636541018e21118e063c5b1865f013619d400583870176060c168860906e2230416189dd01122a5c1308689065e157c43e801b06f60ad415d80c51e263cec1e58399074e3e345958df7024e04641eb8481138614743b485db11a6143c29e80ef0f49006e00585730692000c1578b69155e063c5eb82bd13ba2d9c0538055003a02240314019811213cc068400b8692000c15a82f7057603146858de30dda347c0c182af16d22abc0c78f3b057a27745b58efd00162d9c710805310fa02241308b631b2a2a5c755865f118e005404280651846006c77e8003055e3afc17b8b6916ce3aac6f18d0b0dda347c0c18e2100a63654463818f16c6197c00a8675065e00640c28481084e0e1c05d82d106e2150c7898f1b0aca18241ba8f3b0faa0954042806506d6002c1a482bb079605e47bd856b09b237dc12880c70a16234c2b185750acd006e7c6812f0e6e052200cc003055e2da415e8b6713ba006436485ec80330bdc6f18d0b00060abc3768d1f0306388477e8b6900a63654463818f16c6197c00a82bd155e2d9c75589dd01122a5c130887d00162dac1a482b50576031479d801b00060abc5b4805316c62d9c0058b6b06920aec79d858d02f2044c2438f7b0031006e7c685c1184604bc39b857a80172dac02a8b668007000c5b78358800b06dc0dc84f480070bdc013800516ce0cf4005843d036a0ebc03284a716c6006c03980030b4e10141f4857313ba1d9c2e085d3122a10640f5822306c5006e0018b29004e00145b3833d001610f40da83af00ca129c5b185a7080a0fa417b857313ba0bcc55887370ece21ec2e984d70f9a104c20c814304460aaa001c00b004e006c02b800516ce0cf421e81b5075e01942538b630b4e10141f482f70ae6000c3b3887b0b82174c17c841900c2088c012401b80060bdc013800516ce0cf4005843d036a0ebc03284a716c605147108d0b070e378c05d84f705a20dc46ca810d0b4e10141f483e30ae6118479d83ad1b4e0bcc55887370ece21ec1ac85d300da3b040b187ab0826106475580150be607bc00d822300be) (ReplayFast.packedGroup 6 0xae1ac802b16de16ac33e404786b200aa013c359004d01160538b6e80830d645b7403f86b2113201ec35906bd00ee1ac807e806b0d641d3403386b20c8a018c359022500be1ac81e0805b0d64264402b8056083c13b8b6f0b562d9c006823d0086137c04f8b6905720fac1a486770afa0f6c05f83ff07ee100c0138549014227740b98833033a065454c889c80572da45b785ab05720fac5b38b6306920ddc19c89dd001a15f41ed80bf06a6100c0138549046208cc01a40298b460682010c6650bd62032009c02106cd0036004800d002602f414f402796de2dac0f38626804b1b8c07240098b560022011cb6b050a04c2010c07508d5007e5b58573066a0d9a00ec353091d00662768a99061e2d8c175827f028a01740a3822480130d64001844d16ce008400489df0ece2ac40954009869200840c78019080a008c00182b916ce002400e8b6b13ba2ac43b389150e6e21ec0f5841309ea0aa449482d700890076010818f00060ae400c83e307ba030c06084030e2a0d6c595826905161cdc558886080330d245b380211102063c00489dd15621d9c00f80190b662dac344801d031e000c15c800901be0cec30c846912f625f414b401f80121f74180401993ba002422c801d001216bc00f80188047002415f402196ce008c012802100060ae45b48071080a026405182c90e8a2d8c224844b0066031425c8165053a0f3c03e85c906210086004802316ce05f459489dd004a22fc55783330a0614ec04e88c30e0a0bf42908659004e2d8c010804e804f219c54c85f70a0e0f3435e4025804a2d9c0018b690a021a2415c887d00122ca44ee8ab1100a16542fa86a2804b008c5b38009138e1a24594817d077212ec197860d0bca049c0c488f10cf5008e0118b6b0762000a011cb6716d6008c001800910fa17144528b688047000c0da85928043101400185ab014600cc0168402803f0024001868907621b5c1a9833a803b002434484da80330ea40044015857a0fac169400b8dc61292004c00916de0d62004c003001616ac5b388a516d6006405182b906920ff4164887d0012299c53b8a6f18460ac400a844d007a156c19f8737003a000c00588a516d616ac5b3801901460b2404c84bd0e6e21f4224800914ce29dc5378c2316c60ac419f8241082200840628023032a064c0e1814d0c261814218801f03c900860018015089a3e345b3801901560f2c00585ab114a2dac16482b11ef63cec77e8f131c42342c1c38de3017602646ca83bf021a0b441b880a302be231c3768d1f0496016c120800914ee12f42088083045e16c42db8df707ae0ae41a483fd09a6140401e855b08c2008442f883f0e6e21f40018a6714fe29dc5378b371676308c5b184530aee181433587af0386040c18881990d0e0534317843103be07043f483fb09dd008642088d308720f0431e87d511ae0df4128850b07ca3e8c32887a51e363aac1a7401d8b320eac08a801d0ebe14842ee8b2b03d61fa401f8a250806229c052401d8dba181429f8196803300645b388670e9e002c0018015089a22945b585ab0ab60fb415c834907fa00f400484331102045400e89f500060ce4425827d015e1fa45958266803b000c00588a516d600645b38433057216ac1a483fd007a156c1f6884b002a219c3a78881022a177413d40198692000c15c85ab00160ff42ad88a516d600542268b67003222045b18009184629bc26084cf0e6e028432086390f56185418684f5062207ac0f783df0399006644087671562084c0ee85850c2a07ac27a85e3055100560048b3d16cd002e001801908920ae42d5844b07f227d45b38015089a0d24344800b10ce2da40048aaf14fe0cbc43e80e1048a22ec03c85210526293408284c7040100665b38015000616ac344800b10ce0064456859880332d9c00a80030b561a2400588670032189c3ee859880332d9c00a8003089a002c5b48b6b086621f42f48349000616ac344886705722abc29780e1048a08c400d87d906fe229c20b84c70bce19644a18264802b002459e8b668017005400182b916c6063c2d5800916ce27741a4868909a62da455784fb14ce002c21a815f01c221f400c83e30ae60f6c1a984c702320ee40c2872f165614a415280d10bae07ac1ca8121102100660018b69031e2d9c05580150016057c43e8b6309f60ae455780e11b2a342c4638e210dda347c12584351ef60e1c1df84071bc60b441b8860907960d242d5868909a63e3479d8f1316d63bf42a183750b6216dc6fb83d7003a2dac6fb8b630006063c27d8f8d00122d9c05583cb16d2005400584351ef63cec7898d0b070e36541df84071bc60b4471086091dfa057c46386ed1a3e092c1b8854306ea16c42db887d065e130459b8b3b14ce2a042d589dd06921a241a8817309be0f8401081d303ae03cc00c87dd06be048c300803b032605342a6843080433bf45b58ebf1e260c447558ed50cea109c78d85650faa235c1be82510a160f947d184b70ca100761ed8353098e0ee4215885111a618f40fe87d5043d00660eb835103a603cc00185ab069219dc41983970345002e00182b916c616ac4ee835109be05cc55784fb069207440f084ff09e22cac2c380e1024e25940e98195001624a41ed8353006900560048b3d16cd002600185ab1e763c4c685838716ce00240558de30176))) (q (ReplayFast.packedGroup 5 0xfac5b3876715620ecc00d8623009a1c2c2b084ed0e6e090422f801d87d6156c2d38029055e2d8c1658043027e01640b782eb032200ec1dd81f30635006e15782d317ce13a200ccb670ece034c147401780162da400183eb017a0d54274401580162da45b3876716ce1f6406780cd0006157418182af0161002e0058003002e2d9c3b386fd0425002e011801716c6000c5b3804307d608f41a4887b0ece1cdc55883030e661f4c005800316ce0fac18187330c261d9c39b8ab110f61f4c00b8b63008627741a481b5017a00545b3887b0e6e1d9c558800307d60c0c39986130f5e27741a48013057a236c46c8a65092e04cc1a984a50a8e0fbc08380c90e020e7401740159146021c04886230de60ba424b82eb00d20d4c2f78031005e0fbc00c400b803a0b4c00a82b5010e0244344800b05ce16a200ccb2b0ebd005e5b387670006005c15e88db07d6236437583490172184c00c8303092e0d4c2a380508033013c5b3401796ce1d9c00b40138032004c5b18b670eb6011200ccb6700262d8c43d80190fba006c433838e80332d9c0098b630eb62a644518b6b00320cf400183e706060af41ed808d0ae600d41b9836680372d9c00c8b6b067a000c1f3830300262d8c0da857107a22da455c83a113ce27a4349401996ce004c5b18a990b8d005e557815c8027010400983030035004e17b8b6b0ae6000c11e808d0fbe017c00182f716d615cc11e82210032000c17b801716d615cc04683f10042007c08483350025006600c833d0091006617b800316d608f404683f116d22d9c15780190b8d008600182f7054e08f404683f100862d9c19e86230436009415e8689094a0d4c0dd401b85ee2dac1988003002e0a9c2d481fb16d60cd42b98003005a00cc00d8373004201bc24b402196d600cc00183730c46124a00fc043047a2dac00b808d07e20a9c05a401b80122dac1f3808d003d003601b800916ce16ac04f82b907d6003401c8349092e0f4c1a980bf036a100c0178027165602a405180470fba0314000887d004200fc2c383f7070a110c02585e90a8e181c00d404b96c608f40b9804309be0b1a01cc5ab001200e426a82630096011a01bcb670d2a18340bb80090b560ae41f5800d0806009c051804703f2012c01b892910fa1b543b880090d5a0452011c5c116cd005e00880170045001e06580b3000d01464f188d0808f011c004c0090005013e02888d911b61d6c1b48ab90c261a4c027876280a32ae43ad8a89105e014455c89f1105d01463098ab90eb6013c24a822b081604943c781c6809f21ec34a86930dd61cc426e877d0f5d01361a4834d04a62d9a025c1f90539) (q (ReplayFast.packedGroup 2 0x12b45b3400180162da400182af00020c0c058400196ce1d9c43d800b16d2000c00086950432090439b8ab10c161ebc23387dd000e05dc1578017009a0ff44ee856109da1df45b1801d0086095c0e181650a36019c002400180162da400183eb16ce21ec3b3801b036a086400a801902ce0004001800b16d2) (ReplayFast.packedGroup 1 0x208001001216ac01f834916ce0014001802b0fba00f45958210800b00242d5800d0e4a2da2001c2b900120fac1a4800f002208a2000c0130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a00400100000808000a000000000000000088020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a00400100000808000a000000000000000088020000460000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a00400100000808000a000000000000000088020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 87, 91, 157, 159, 175, 183, 204, 218, 229, 231, 235] 0x8a00400100000808000a000000000000000088020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
