import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c2344678c9)) (.fork (leaf 0x1b61742d84b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021842e821) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x10a177) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdcdb224a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbfd782ee)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x10e18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb6d66234)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b826)) (leaf 0x38c3986b0ce19031c43046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xd219c31827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12f8ae)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233464851)) (.fork (leaf 0xf616c2581b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xee15c1b817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd259d338)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0xe61ac31843) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee1cc33863)) (.fork (leaf 0x1141a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021c434851) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x85)) (.fork (leaf 0x11218f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2d857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1161f7)) (.fork (leaf 0x15626c45883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c8a8)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61dc39853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xcad8e240)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2644a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234467891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x131832))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xba1540e815)) (.fork (leaf 0x1422644b889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140850))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043e871) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3544a855)) (.fork (leaf 0xd619c31843) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021e42c839) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e80c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e27c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13623445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf15db256)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce19c31827) (leaf 0x11562326a))) (.fork (.fork (leaf 0x108139) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca29451825) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe45c124e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61dc39833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120810)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xff5f725e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e234466851)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd45a1246)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x116a2b)) (.fork (leaf 0x1d61b43582b) (leaf 0x139842))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x107163) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12781e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13065927a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdbdb024a)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf55e3258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x109145) (leaf 0x121892)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c64851)) (.fork (leaf 0x1b617c2d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f861) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1298a2)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba35462855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a869) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c63867)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635469893)) (.fork (leaf 0xc21742a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb7d68236)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf05d9256)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61dc39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc7d8830e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfedf625e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234466851)) (.fork (leaf 0x1b616c2581b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1d439835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11a804)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xecdd2254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe05b9370)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x87)) (.fork (leaf 0x12223c46889) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12589a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2444688b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x10f1a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5388)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x105145) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722644a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd1d9c244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x20220430841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be3646b857)) (.fork (leaf 0xe619c31843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c638a7)) (.fork (leaf 0x108a0f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12e8ac)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x133836))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x720dc1a833)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd8daa248)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb9d6c236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1111f7)) (.fork (leaf 0x13623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf25dd256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10617b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x128820)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee1cc31853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc9d8c240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1742d855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd55a3246)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb5d64234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d53a8)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee1a433863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc658523e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5b036)) (.fork (leaf 0x14224446889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e636c69853)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844f899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10d1ef)) (.fork (leaf 0x106a0b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xdc5b124a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3a473867)) (.fork (leaf 0xde1ac3384f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44680d) (leaf 0x14a864))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12d82a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21c434867) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c738c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10e1e9)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcdd94242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e2344678c9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d21e434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x129822)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469855)) (.fork (leaf 0x1021842c851) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844f891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ef)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc05792f0)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11518d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf7de825a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc33857) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846e8a1)) (.fork (leaf 0xd618c2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11b806)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b8a6)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xd219c23827) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf37c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc758730c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfe5f525e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61b43584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb355f2bc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a8a4)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xe61ac31823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf61cc35863)) (.fork (leaf 0x15629451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe05b924c)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021c434831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7)) (.fork (leaf 0x11518f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef3dc)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c69853)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12581a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10a16d) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x159eac292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf3de0258)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43a86d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x104151) (leaf 0xe65c5250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x103145) (leaf 0xcb58f240)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c48851)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xea1541a815)) (.fork (leaf 0x1722644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x104169) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x20220438861) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xd619c31823) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12e82c)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xc217c2d857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x15623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe45c1380)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120890)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x16626c49883) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233448851)) (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd4da2246)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc35863) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb5563234)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee5d5254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1a433863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1662ac51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe25bd24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61d439863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfcdf225c)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e636c69893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe75c7250)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c234467891)) (.fork (leaf 0x1b617c2d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x13225c4a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043e879) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe95cb252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0xe61ac33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021e434859) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdd5b3364)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc778df)) (.fork (leaf 0x19e27c4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1dc39857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb8569236)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11e23445883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1131c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe3dc037e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc8589310)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfedf63ea)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234466891)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4758cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123896)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61b43584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xed5d3254)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x105163) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba24c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1d439863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4e01c)) (.fork (leaf 0x14224447889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf03de)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdb5af24a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xe21bc3384f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf4de2258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe6dc6250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239464869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0x107145) (leaf 0x121812)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1b616c2981b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b435863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x12622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xe619c31823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde1ac33863)) (.fork (leaf 0x1101a1) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c63867)) (.fork (leaf 0x1021c436869) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc357f23c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5)) (.fork (leaf 0x10d18f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfadee25c)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43582d) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c828)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1288a0)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xca58d240)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2644a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x141852))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61ac3184b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb6565234)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeedd63aa)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0xd219c31847) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x6704e)) (.fork (leaf 0x16224446889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12f82e)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ba35469855)) (.fork (leaf 0x10aa13) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1121ef)) (.fork (leaf 0x108177) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdc5b1360)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbf57723a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c678c7)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1101e9)) (.fork (leaf 0x1e61cc29833) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xce595242)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41e0828107075d137e7328e7487db0fb465244dd87da328a26dc3ed194113661f68c9e89af0fb464e426984d22eea269c269177113461348bb6899f09a45da44bb84d22eca0a6c14d175912e60a68baa894705345d44499829a2e9a234c14d17490f2e1e58b8e88cb0f2c5c6445b87962e2a229c3cb171111461e58b86889f0ffc597444d87fe2cb2223c3ff165511161ff8b2888870fa458643f187e22bf2220c3f115f50fd61fa8aee88030fd457643cf95be10041e78ad0887b1004566443593aa1e8a211c9d10ce50bc64e782f08143274c05044178c361d0a208c9df097a102e1868350880f190c32289ee880b1e1447188ae88071e1447187b4815302a41cb43f7996e32e4187c79f061e277a1f6cc990002326a1f5c1b113b50f7649989db00a6277a1e6c3b7107a01fc03b408b960a022c583409f8c0a027c4ee43cb97060ee45c2414d97422e8c0a5c9db029605344ee868113c10f265c88a1f17250f1e5de8bbf030a276a134cbaf077a2ec207ac0f516b1002e0058b6916b20f1c00583f907fe2da41348b1f165e2d040058b6b16922d4a1e3cb33142e2cd2134cb59162a283c58b400b880609a41ff8b3107f22c8c1fb8b1307e22c0c1e583c9079a0f741f583c7001639cc7388a928017002c55043c7878e2aba1f5c3eb15710f761ee8ac6879b0f3456b43c987922b9a1e5c3ed15e909a61ff83f907d20fc41fa8b45168e2cd45978b1f16422c5c5878afd15de10141e783cb159e2b445658abf04d22af2202cadf0c4e2b6a201cb4916ad10062008abb076a2af2200c3cb157d0ffe59283bb164d0fe61f483f716210fa61fc83ff07d20f3c1e58ae115c62b6c5678ad115962afc1338abc87ff0fd457843f987e22bfa1fbc3f707ea0fb457943f787e22c021facae900062baa1f8caf7076e2be21f6c3c907d22b921e4c3cd07922b521e6c3dd079a2b121eec3eb07ba2ada1f5c3eb07da39c47378a9087db002c54f43eb878e2ab21f4c3c9079e2b4a1e4c3cd07922b0a1e6c3dd079a2ad21eec3dd07d239bc7368a8e87d3002c54e43dd878e2aaa1e7c3c907962b021e4c3cd07922aca1e6c3cd079e39b47358a8c879f002c54d43cd878e2aa21e5c3c915620f2c1e68e691cce2a221e6c00b152d0f2e1e38aa487930f241e58e6b1cd22a2a1e5c00b15310f2655383c793a62a8a005c9cf152900260048a5b00150f160048a5900150f0e0048a5700150f060048a5500150efe0048a4d0015001e0048a3b0015001600289ff000d0ef600289fd000d0eee00289fb000d000e00289f9000d000600089f700050ee600089f500050ede00089f300050ed600089f100050ec64ea89d113d50ebe4e989cf13d10e864e889d513cd0e5e4e789d313c90e5600589cb00110e4e4e3800a87232714005438f9382002a1c5c9b500150e264d9800a870f253400543859292002a1c1c94700150e064a2800a86ff228c0054379913e002a1b9c89d00150dc63d9800686df1ec400343438f5a001a193c7ab000d0c963bb800286471dd400143218ed6002a18fc76900150c763b3800a86371a3400343198d16001a18bc689000d0c56343800686231a1400343038d06001a17ac65b00050ba632b800285cf195400142e58ca6000a171c60f000d0b86305800685bf182400342dd8bd6000a16dc5e7000d0b662f2800685af178c00342d58bc2001a169c5df000d0b462ee8006859f176c00342cd8bb2001a165c5d7000d0b1e2ea8006856f16c400142ab8b5e000a14dc5ad00050a262d5800284d316a400142678b4e000a132c0070b4a0012120c0070b46001211bc0070b420012115c0070b3a0012113c0070b360012111c0030b320002110c0030b2a0002100c0030b2600020ffc0030b2200020fec0030b1e00020fdc0090b1a002a0fbc0090b16002a0f8c0090b12002a0f7c0090b0e002a0f6c0090b0a002a0f4c5810011078e2bf800883b715f400441d98af600220d6c579001106362bb800882cb15cc00441638ae200220b0c56f0011057e2a4800882bb151c004415b8a8a00220acc5430011055e269800882ab13440044153899e00220a8c4430011053e220800882830c9c0024139864a001209bc323000904d61908004824f0c7c0024125863a0012091c31b0009048618b8004823f0c5400240fb85d2000207cc2e7000103de171800081cb0b8400040e385be000206fc2d900010366167800881af0b3400440d382ca001205fc163000902ee0b080048173057c00240b782ba001205ac15b000902ce0ac80048163055c00240af82aa0012056c153000902ae09380008153049400040a38246000204bc1210001023e08f8000811b02ec002407b8172001203ac0b7000901ce05a800480e302cc002406f81620012036c0af000901a6056800480cf02ac002406581520012031c07100010186037800080bf01b4000405d80d2001202dc06700090166032800480af018c002404980c2001201fc05f000900f602e80048077016c002402f80b20012016c057000900ae0178000805300b4000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11ac4f046cd8e122772364c70713b91b0e38189dc8d731ae44ec46b791ba278235ac8d713c10f0e1e189b88d67236c4f046b18fd6277a2bac3c50ae903b607689d68143027c05042eb80020baa274c4e913bd1abe3f989de8d4b1fc44ef46a18fda277a34fc3b902511a3e1db807681cf039c4eb40f181e2275a074c0e913ad03ae07589d681df03bc4eb4031876a00c20dbc1b713b50ca600283288d1b11b44f0447588ea2782239c47313c111c623889e082cf0ef40b3468b878213520d9c1b313b5068e0d189d88d1306744ec406b800601aa0ccc19913b11a1e0cf89d8834306844ec465d8772197211fc23f13b9091612289dc86a70d4c4ef46858d6a2762341c6af13b11a0635b89d88cf31ac44ec4677878a270a1adc35b13bd0d461a889de8caf259c4f145bd801227222c1c0090b05116e23c847f13d90fd649285cd115500e601c85bd13b1031e22d80c716ee2de45b78b6d1692275c0868b5916ba2d341fa84479666187c59a40c7888e2d6432b89d716922d341fa8b33018e2cd20cdc19b13b119ce1968333072d19c64f0853313c205241f4466993b605fc0a183ea8cc7276c09e81bf037519864ef888d0fe1196e004855d0b05181e3038adc888f111c5b045fb8bf638e232cc5fb1c6d195e2238b628117022c58445eb8bd62c6232ace13126a3852329cc430e2a3112325cc430e363112324c7c70f8a24944ec803913ad191663f82c118f9190e6288c531886311461b8a39185d18ee68487ff1a1518b604f809b0c4f1c044ee462580020ddc2f14621861a11d2308c44b0c1f247448541b98372276a306c97312de27ba305c17905420a52304c4c302de12aa2e8c5b90f7d16ce349869907410b06160876513b911be152828e889b276409982af0335110e332866913b20abc01a819a86af0d5c4ef43ff8d361a741d043f988de27821f4c4c50ba10f2e1da85b2826704cc33889d88793246c3e340ab815603e41cb426987c60f7c4f6414d9a120db468540f590da2a02005c3c90c1209a40a683f1173e0f2c226844300160fa41fc83ff16fe2db45c08b33169203d45998b6d160a036c4eb40f5961a2c8407a8b3516de189458b40f5965e2c745968b4316a603d45b2444388862cf45a48b50889b2d242268b5316ce002c5c04609878e2f221e4cbdd17b618245e583c9179918261f88b9b0972134c232c3c7178d0fc62328609088e2d9c1f8844d16a918265be844716c22d645bd8b6f14362db2223c3f116922d421fac3cf16710fc61e78443167d0f3e22386090c160fc41fa8607079d182e0458b0a8c1317ac58d46078c0e2b642e58ada8c0f277c4ed8adb00aa2b62302cc8b000e3232300ccc5000a331a2ffcd93087636522fece0b124e38222fdce350b9a38ca2fbce55078a395a227ce5d0012397a226c4431686113c2f583f9163d110e22685f70116110a2fbc5eb16390fde65c83f713c20c4c65b423d847a27722fac9db097e17c427985f3827e06fc0dc45f193b6070c02384f08bdf310c1318c448bdb278c28245eb962a027c58b45e9810201da0dac9e312ce20e428941b193b606c405781b48bcf0ec41dd83ae8bcb278c4bb86cb12cd178e183832d05d517864f188228bbf200440383b08bbb22643d445db8296027c37e823c8bb327742fc863105c61c1a2ebcde708fa37a2121c9dd0486175604a83ae8ba7278c5418966848f091c4ee45d1861a11aa2e7c6b313b117364bc89e28b87077c0f083968b83282c10d45bf93b205bc2d8c9d9026206fc0d045af849a04c410e45ad8a36094410c45ab83c201da1c7c37f06420e3c4f745a9819203341cb45a7895a12bc4f645a593be10ec1ad45a39022206c1d842df8c660b7c31745a193c202c406984708b3f09341224243847a090c058859d849e0eba2cdc08901d116666f388e71bd1165e23a8a2308dd165635f86c313dd164e4ed89df0a9e130c28f8351036204842c8c0af075d141641d85048b1f38ec29c8e3c8b1b28840db458b8e4227ba2c4c4e30f8500ce01989d686ab0d544ef458797f2303a2c2cc4304a631122c0c5f90e0d15ee4f0867f0af515fe52f86388a2b263428a457d93b606ec51184f08af727844cc857991ae29fc46d45778a1a1f022b9c6910ae3199432e456f9c3a0f0470f456594660a3a2b1c665074115866ac83e71ab515666968d40877f36841df8da28a9b38fc2a645578e1627722a7c9df09860d5228cc5191c91153628c8e468a97238446f89ee8877225c21d89de8a93264c4c589ee8a8f23644f045459072145a2a1c291145e0a3229bc7d50f8114b634b890e8a57277c25e83568a531e2c178452793be130c1ab452193b613c428f84cb123e244228fc9db098613c228cce430786391228bc6e30dc20e8228ac99513dd144e36f86dd074106ee0dd89da8a2327743858a790e05143e446886c8a1b1fe43fd89ee861f0c3c4f0450b8fd6277a284c471147e11ca283c9dd0db62664380450590720e821acc35913bd140e36d89e28a030f0c2a544ff85860a5a27ec9db029212fc1f544fb829211aa27cc67f074113de1dc86630d26197227ac1dd052d13ce1f283e1075d13c60da89da89df25cc49489c289db278c4b7898b09cd13ae3a7875113dd13a63f68a7f0fe1139e4b389e289cb275c04482a301d9138e3fe87f7076113862dd87fd0f85) (ReplayFast.packedGroup 6 0x209648f89d89043138c1d887850791207e4558317116516de2db83ca903b0c6c18a86cc902f1efc16a87c69027246c408c7b30f9d1a8627486a08f971f2c4ee480f8f721edc459480d925a24544884809857606e2403c66d11f222a2401c09f013218ba38ec92d122e2442075c9d7006e046407546e38dc61fb43f585168e2f138c38e87169003047408d89ec8feb2774126813d04891fce04f809d0c5d031621980c508311fc616f863305b21eca2bcc57913c11fbe15e82988fdb1a5434883a08d531a9c35488aa8fd716e41e547e3806a166a2d5c12f071b051434f40cb871a032c2d547e1825e05a434f46a193c2052429986710d4a1a8418984c708d51f7e17082e30c691f6e34885708fa30ec427187930d5d1f3e45988b10f0a19b41d8436f91620dbc45547cd8e921a5c3a147cb8bf21c442ab8a6d0d911f260e481cf09e51ed61cb85c302511ece47188e5076109164ee82451422091a2c6c9db0b1a13c23d8c697123a244a2cdc9d7055e166a3d7c069075d0aee15d82c913d91eb601a80cf02da00c23d5c30b05d51ea63ae89dc8f4f06fc0e184f28f4b050c34f4199833228940cd47a383461e860df81c3075d1e7e3ac8747082d1e7615e82a502d60a622cbc59713c116ae04d807d0b55183e34b860e8f372764157812f03351e6619a8337072d1e5e4eb803910f6022407447178a1a1c5c2714795825e08523a8c5611acd13be43c83c50ea213ba3c8c9d701e22824075478f93c214cc0a3846a8e4f275c0898725810a03b2390cdc11bb91c566e08dd689b336cc6c484d88e1f357c6b9470b9a6a353a384cd351a911c1e6878d248e0b338c67c460599c633fa300c6050c011c0e6248c5c8e03312463146fd8ad630ca37bcc1d1865193e60e8c38897712ec60743c7878e2faa322cbd117d5181e1e38be48bff2f445f245fd8bfe17f43938db48bff17fc6e145fd8bfa13643928d8a8bfb135c3908d7489af135c38a8d6089af135c3878d4a89af135c3858d3689af12643848d26893311043838d1088830fdc3228cfa87ef0fdc220849909ae32ba1fbc3f719c911062fd84410e0a31d22fdc5f70e06317a2fbc5730e02312a2b9c56b0dfa30d22b5c56b0dee307a2b5c4bb0c0e304225dc46909762fea234c3c708d22f9a1e3c451078e2f4a03bc3b7019201fc0fa80768a7b0ee43708572899b25043d3448b937a23fa21fc9bd0c9d0be621f82f8814f10fc0534459899a116217bc4cd05ed115e29e8456880315ac24543cf879e2d7420085fd16e911461e784510bee2d7a2b7c56f0bf51cae39585fa8f1b378c6fc47879bca37da3c1cde31bed1e066dd8dce8efb36ec6e6477b9afe13723bccd551ad91dde6ab8d6a8eeb35546b547739a5a350a3b8cd051a351dbe6838d1a8edb341c68e476b89a233ba1f6cc6907d91da663583ec8ecf310462a4765987e31523afcc4118ad1d3e60b8c288017002c6034737801630121e7c737079e2cea39bcb37169d113e726844e89a7392c22744b99c9a3942232ce4b1ca1031e0638bee887b031c5f6400b818e002c5f843f1887a2f52063c73708ca134c25c80c707e22e7239bc43d17b11cbe21e8bd6889f393c22745199c8214622fdce2f0bf5196671586588adf381c2b7472b9c0a15ba2f5ce030bd51ca670085ea8bff1c9c6d844dd9b22137226dcd8f09b50efe6c683bf0bfe366a1dfc3bf1b511c9e39287271b0e17fc6cb4727877e3692392cd710e43357438acd470e1f34cc385cd230e133434383ccf70c8b0fdc67044d1996a1342267ccb3099d128e65884a28c0332b424c43f789ae19143008cab07ee32ea300c601199119166698cd487db31ec1f6445398f2114a222cc7708891816639844089af1c1426b860518e2191464046058c0a323a382cc5b0e07311c380cc310dfb306c37bcc0d0c0f2fdc25dcbe308d30f1c5e7445196e610021e3c5fd078e12ec2348b9516e211421e3c3c7178117f65ad85f7966e2d2a045cacb0115137e564808a889f137c22785f71cb5113e2278e6289bf137c2fe85f71cb117f62278e608adf15bc70d85fd1c2115be2b78e248bd717ac70c85fd1c1d17ae2b78e2289bb13742ff8d9e89bb0efc6d644db89b617fc6ce44db877e36aa26cc4d90bfe366226cc3bf1b4d134626884d907ee330a26cc60119a113466698cdc899f133c26883f7198113463008cce899f334c66d44a38946133c1fb8cbe899f180466644a399a6336224cc49909460fdc65e44a38c02332a24cccd319ad0fb61f684990c8a322224cc605192d114e26e84530c8a321a229c6051929111626d84450c8a3212222c6051925110626c84410c8a320a220c605192110f621e84d1018e2e64251443d878e2f12200c401099e12642298b9688030f1c5e1408b888a17ac0458441080210f430346f18cce1b4c32e4129877205fc0a181288ddf05e423746ed878a270a375c3b700fa01da2f1c0010bc5170612681310b8216ba2b8c3b90ae11ba61db809b00ed16ae1db85aa8b3f277409e859e8dcf0edc03f837b00ed1b961dc817d028a04a2004c0091391135615184f48807001420144b786de0dc43e14479896e0f0423c836109a917a61eb8a3f07b1035606a83b701320dec0f385e88db3019c03d83d48d9f0f6c50683d4833f0a3c5138292833b27640ce8a1d033d02f61dd80bc88d7))) (q (q (ReplayFast.packedGroup 6 0x28fc4f4410d93ae2d2408645f38be6276a50bc037038606922cec24d0b39048e235812308e5033e4eb841f13ae033c3f1410b81a22602084c1090216116c083464398a6190c6168c3694270a5450a828c941f07742d64a0d93be0d5c51e835488bb117422f83d0941311243d54a07872e16a401848a3914621cc1d84a03890627b2396cc430e5a31124ffc9d9054a1a224fec05700b6039a4fdc8850a9527e6180832893ef267c6e449f5861a1b3a4f9c4c307d5248e3a589230ced27c604489e493d7278425f846a93d3278425f847293cf121447389e0871b05fc1c649e590f621dc1d448a9826622a24eac3d7147a0f524e9c3ad14120e9a4e8c9df13b6012c261835500ba147a4e7c93900060eba4e6c8ad14d222ca4e5c14508d527264ed81b7140606e24e3c12f055e08524e2c36913d9270e48f891291fb23f41d049c190f621dc1d249bf85821b3209dc13b02ea1a7a4dec087075126ee3118504937314e432b479592ee17340448794936f159c06888d4936b0dd4068842f11fd26ce3198a610c6d26be10a80b70431172e084810b13d904b6096813b0d3d11460a083ae80ab01542e589de833705dc0cd410d879e11440868b58935b185c34a89ab8b921faa1d1c3a3148e0e92429c9db027e06fc0db43f190562f844ed89d9179a224c1f88be917f91dee429877a89b336bc42984d88bfb20ac6d78853011621542fe8ddc877f214c1df472f90561cba300c8550c010fde415885501160fdc67f44a390aa128a2fbc82b011617dc63144cf90aa133a3b5c8550ed510f6415843c934b20ac1f843c7811620ac1e340c79056031a220c82b10aa022c22046fd9056022c37e45739056022c2b94499811620ac42a84991a49181e045882b0c0d17ee415808b0bf51d3e045882b0bee317225dc82b011612ea234c82b011611a2228c82b011611421e7c82b01160f3a2b5c82b011615ac61c472b80161d3a32ac6550e5515be32a856e8bd719542f547298caa1ca23c0cdaf0f011df66d7877c89b7214c26d44dd90a6360426e49a39b5e36da4cfcdaf1b71051e0a3869e857f0afc26a499d833601240d0499782fa06041cb4919852a286414b49158b0a3142398c915123227ba396c7310e5a0ec24c8c43b111a22244ef830d07a10c4e4ec82a502f2066a187c313061d263e0778a0101d9262625f814507d51ae609383ae8b9f276435c8a690b9d261e62182611889260e36d89dc93030a8c0cf489d9a62158444e497f8f6615e24bec1330cde08724bdc7b3116125e60c18973857a0a524b7cde7127237a24b5c2bf01860a4a4b4c08b10562f8425d45b58b8a16d41e549678106093c10e496593b60af44b1c149037107e636586d113ba07e44b0c2bd052d257e67a8d1912bb33f466f8ce68d7f2fcc44986bf13b1256668a8cdf0e09252628c86590a9a25224abc91f1065254e473848713c1253e21d888d06a1253626184cb128f246c4884737872e04bc10e400b90561cdc4a68bdf1296251c005494d887a002a4a5c893179520ae5c881331725195632a89e11056276a045c08b13ad214e42989d69293394c227494787e2031a4a2c0c30586215a1a1c5b90ba20d0c3e0494393c6266427344ab897a12aa4a0c9d7019a0a9401a80e8927f2784186893d897a11aa49dc17711dd0116022803300610fa61f489e0927323e447b83b0926b109421389ec925f060c0c2890a925310ac20c44f993ba17e42ec86270b9213e2487c9d70fc62162301c09f0c060f52486c43b11120f6a263c4c7097e2442483c30507c21b3a086cb6f021a2db2482c051120722344ef49018f0a1f1c1b888a891ff107c20c48fd8efe22aa479c30d085e0f6a30ac6150c320e82027c04f11df00d401842d7859a0b5c31848ed93ae109408e80ec859718d4165862e91d7266c29a83da91d3277c4f0893313321e4c35b83710d5d230e25f84aa8d6727744f08999126619f446186b291bb060c161854291b71f041a187be91b3276c02889db098a05240c083ea91af0c24175463f85de246c4554079812201e231ec63f0c7a27ba46ac2a502f20a4241ac4e3106a0ec2469c46b08e60c1405f83ae919f138c1d887850f8d214642887c6918b0d8c1d7483d857a20f2461c31b0d9922d65f981d517e922960a586cc9147310c38f8c44914300dc4ec489f97c217fa44ecd39113735346b143cf96920f3a26fc03901d1022e26f8039011522666738cfc8d7b2fcc35e8bf4807f03b407486d9007e0eba44bcde711f237a244ac0ed007e03a2449cbf3038e2fd21f9cd5907e6356a448cdc51bb5222e39183b0910330dc43fcc19184121f616182908cbf16cc32f487398861c8c62243118d920c443134009926e0022438c91f121521be01a885890d70c2c2354869898e276a42fc33106560e5a42dc1f303ea0e5a42cc1e503ce0e5a42bc2a502d60a4242acca70f1632a2429cd830852361232fc65f0cb91c4e4ef843b0b8e13a2386c70d0e25211e42389e090a329743e2484f89e60eaa426c037075d212e5b78b6d022604641d748498cba0e82423c30b0b2d21160e9868a8e271c4c4f748439aa2359a03cc0790d1d20f60c1828c8f5b01443d6483785a20b1c31848358f0a1f0a169c67905a61a02419c5b3121520c649284e0905b060c4ed482b9c26131c70a4829858a27b2413cc21186d) (ReplayFast.packedGroup 6 0x2c5c5908b1904da09e414180db163a25f459289db163e1ec444689df061a221444789e30eba247434b86db13121d0c3cf8a370e9a173445888bd07022c8c23a4b258c3a034434b891d050609b44be827910da278c48989db163e1d7436d89890e861e7c51b874d0b9a195c4588995131a0e0443a89ee964723d44f74b21897e276a58fc9dd0292091258ec28704da09e4141853514ee0f8429989dd00f6036c2f28b1d075e2a7c4d74b1d805e01642be4b1b8176087258bc279050e246c58b802f00b215f258bc9d9162e13ca58cc44b089216a258bc9db098e17ca58ac0bf0172068a567cacf08ed29de299898313c528c66798a3119e9163e2c78a7713c238ec4d38e3c8b1f163c4ee4a779c7614d471e4643987a190a3e4c7c914ee09a2130c26104ba0eba0b8c17113b52c4e60481eb181524564ee8c2f18762452588c5670ddd2c3e1838396961b27dc6ef4b0b89e60e9a584c8e311652c1e3828b058e06180203bc09b06f601da581c7090e1d2c062ce83af010e087257fc8e313992bf61ec8a1107b52bee068816b054a07e257ccc190b0a308450d4af78ace20f257ac59d0489091e2ce8246821b111c0864681984630dc3404af393463402578c91b11652bbe0c187ee95db04cc455419b93b200d40cd4aeb80b62b5a04ec09d07a52ba62228c4d18c12b9e1bb8396948f02ec1d743d387a2291c1e944f5854213d2572c4f3120e0f5c04983ae9233077448c4445954a1112300caa50c01114e55284528ed32a943b443ed954a0fb2220caa508811266552849895c714cc04a83d485fb0ddc17e82ea95c324cc4884adf87ae0f5421d830f0d5d2b7605780ad03412b6e06889d695b31be437d8634851b0af41464ad793ae00dc3c84ad5887624340368a2295a7185c1b7831b07612b460a48476959f04fc4ed4acd81620eba565c05507d52b2633f814b13d6276a036c3db00da0f42563c5350cad2b1615087ee9587278c411487f98a2190c329887e937f0a442b289be942b17344bb8214939f279c4a983ae907b25e450a883c8d832fcc3608bf4901734244058d0a8d031614626431992a6273a169c2d306321a020a6cd091a1605344624ac18e8e1d344f74abf800a0ec24e7c9e7139d2af64f0893d097a2aee0598474933f267c2ff4ab9897a11da49ec93d13c12ade4f0814913d50946128824b13d92ad60a5884895671b4c36a83a08b4734242d18d0a955b277c262805306a11976556865c956319fc32e4aaf8b660ffc4ec89db0542067a556c14b0cfe276c4f084c508d52aae4ed82bd030613f2554c245049a090a553c82313c52a9663782b518d9031e0638be117d12a8e1be8d1e8997132c4348aa193be24cc4f047ff8b9a25d41d442f58c82191c1d842dd85ba0bd41d043638ffe0d8c4ef4a9f8b9a195a0a3c1df0896051a54ec089055e085451682129537276401c82af03452a6601681a2952f1f0c3cb87c68f530b0414c854303ba1ea2210c4190842106c4f64a95828204d41d542ff90ee21ec4f28127074905ee17f82ea809f05ec0274617915a29ec45846138c26185c1d04a93838a07044f64a91875e1674043806580de01cc03280bc951f159c0c182989343034415285658aca0a422dec9a10b792a361508859051d1fbe0ee87ee95170b0415e86c895130a8c2d4828e87bb0f741f54a8581120852541c2a301a20a3a540cdef0bd5282e10d8a0b043929f604383ae94ef072c0e984f294eb276415085be94e7310c12e8c44875b0eac50583ac947314742ba48338876222427985e88ecf2474419475f8ece1d7c6218c45187630bc51c8c2c94e325dc455438b91560e2c4574961830625824cfcb59088e0f3a404c2d9059e18da3c0c26913da146c1d3477d93b60f8c1ef87a71011137626e8780894713743be4445888a128a21ec43d1801031e0638c028f03267c3c044d1933e372a1dfc3bf1abe35e2267c4cf10aa13446784a69899e33b24d1c4cf19d50efe1df89a289b735f426d44cb8996276a15ac2b513ad234e46989e08fa31f444ef459393a2164a529c22b14a525fe4bf89e094cf159c15180d103061fba4c4c6d10d2e1d2420b413b819a275a095c12b0275013e060804e8e2705fc4c442ef85de246c3e345ab885e1c4a0b4c1690b5529964eb841f09c929761968a5c82db01340b64a039bce37a42eb8a02871b112c1c6493b819a24ea32dc4c1058a196a236c9e1024204e423646bf8d7e2fd2322c72f0c891c9639289d694c70dd44794a618892112c1cb4a5d8892235a52dcd7b09b529660c08a5780a200c252ac0d101e5294e3d9866d11592946333865c946f0a8c10c40ef81de2854073477b8ef61df20b6c0c102da23ba1b3c367146e27b202ac05513b50196032806904310bc63c582f0949f24cc3d84a4d9ac6292e4d18d77077d29264788de8948b2fcc2ca8bf483af2fcc0eb8bf480e701cc046821880df01bc03a8218947f1d743a1431986320ec251ec021003e212c4eb4a3b99ea0d2c6794a379a1228bc6854a3599ea1f9467943679a1634241b38a338c76277a518cd09148a342a1b5c36706d627b2517c7ff06d6277a387c70f09b127ce4ed818313e505de446862e82e705cc0bb8396931f263c4eb4a278cde24744554a23826e0eba510c21500e2086a50fc9dd185a194c50dcc37189928664f084bf08e2)) (q (ReplayFast.packedGroup 6 0x276c5f0889308812d165a283da967f2dbc5b68b3f10952d9e161829896cb0ef40a64b638ca630ba552caa50c012d8600282f496bf068c09988aa96bb13446ef4aa5966a1c0a363c6c715492d6e4ed8be1112615ca59dcbcd13b2276c5f0889316752d5e2d4846e96ab03442374b5399fa2d0208ecb6f023a2db25a8c3210b0a31325a7c4cb128d2d3612e816689eb0af427a4b4b98ca114a5a3cde7139e37a25a2c06d00ba288a5a1cbfd0ea5092604a82489683344c3cf4b3f877a0bd259ec4070f6528766268a1c967717fc2c34b3980d202344ea4a2d80721efa15fc0c3057d287667e8c61088a339a11fca2d047d085e10b8a1d04312cde2c38c22966b161c37b4b0786ea175627985d48e0f2c1c3834b339a9a2c9e689879f1a71215642a879e964b202400288a28643308c6168a1f186e0c8258ecd4d149917561ed83d70602175258ccc61088911461ed806d08a12c4e18382ea8bf717ec3004acf9266251a55bcde7076637a2552c67f14a12a8e30983a1150317241e5498392b21c224b4ccdf088125663828706929307ac36d82a1051d22a61ff88688dcb17ac37248a183ba25e21f7c3f3075e35641f78d5a90d3246c489485599ea33a467e8958909f37cc6ed8a810dc920ae1288244828f04bc0a34809988609846224659825e1a7a2bcc67d0af115361dd83b0806300cc01844d98266068214ec29d09af0ae414844478cb21532045caa3088e2c4c55284d910aa022c41584d71ae51dce589844712d117f65518b13088e2a942fe470795461c1a1fbcb13088e2a941fb45f7888e2c4c2fb474f95461dca2accaa30ab10f1e22383c68dfb111c58986fc8ae7111c58985728c0f111c30345fb888e2c4c2fd472b888e2c4c3a744bb888e2c4c25d4469888e11a21e7c447079d161e58985868ad72c4c223856a8b1f2c4c395400b9626002c60b8c2a8a33163c28c454d8b1e15323cfcaa31a511e565898c148ea72c4c6094735954634aa154c2a9038206822bfc3ff122512662bf86348083276c0df81a480630104018444196262a8c22384410e0e28c424c46e58b1e15bc4a444ab8b0a30b21d9c9cf077624e21ccc5cd01120e8a173c2e711550c9e09988ac8643313c60c86f6862f022450a40db8266185a016c9e301120e641908327109e12f439a80db0192030c141827904da0a1c30e80e7007200b433983170d2e276c4ec86e5028a1d4a18bc039109e0ee413c861d0a0a12ac1e5402d8f3e246c41784bd061a0c5c41784bd061a22344a785a5005a0ecc56780bf016606e21d9cad506f90c5e41d837d10720ffc48983b3062e00b4024857c862f246c18684f3075627543ff878b013e2c9445987c3062e22f425b880908ea0ec41dd89ce87330c84068861d105e0c9c42784bd0e6a0c3413c826d050e038443d886d06fa20ec41c843b111a246c486806d07fe0f841cc83b3075e18942d483b90a0a1e5424b886906a6015401d87eb0d1121a61b6805d0f8216e434447958876169401e84108ea7063c0dc44ab93b6015438943b3897a276c09f8ab9017e06e2190c327109e12f439a80db050609e4145826d050e187429a853314ee2b1c3a98a9f06fa277441d8839011208544d7875d07fe04cc20b832107721e54047850513b22b2c3f54321811225c44b680d1018620bc25e830d019216a433985e309561e2c49388af12260e041d9887b073221b421d888f110a253c1ec89ef00aa027c190863887671ffc1d984f301ce27f4016835c909f278c48d890b0d3a1a6c28247bb923a1a5c4854755924e1a223a9c5350a6617944ee473585061cd44f1883b00022c641ff8b208e6b16a404b8b2713b519464e7868c899b278c4114327864e2c644f1883b10720ffc590432792361874068827913be278c41d883913b60ffc446886d01b609b44858913126619442d4830b064e19344c1432793be1874143827901a2030c4f1883910760ffc48989331216276c4348823111a21b4214837d01b609b4185864d13ba1d7419380550faa06c42be84cd01121f0c073878b0092213a193c9df111a20e441d83ff0616244c49689371266276c434886d085220bc0bb82df0c66105c04f8327071e14144b68089158e039c58e846b029604fc3ed88a109e5194621483b90e260e8402a83cb00720224073464d8a662ada266c42900720224073443f8cce29c2193c9df135a2764214887510f2223439a8321079616dc32680390f7a1eec328843f01ce13a433084cd0eaa021418784350ea6001419389770f4222a40d1486990d212fc4844b31911a21b2597cb13088e181c2c3894b09752cb612c89ec965717142db4b2980720f2a380c70108891e7e41189e281b7036c1be4477924e242a06dcb2b13c60a1c13c8b1713b61e7c06e80db05060eac1d485cd165a2ca43c5882f12362bc4263830b01c60bb436c83af139e11da596c5a913c62c940998b269657278c4114b2994ee2b1a593c9e307720e34590869d0a0911de09f8476964b208c1d5878b123622aa591c37d10460eaa590c91b12152c7644680f506fa0ea41ea8535153d262618583d48f3f0a1c4c48b210f3e09e458b8b1d09e505060a080d3075d1f363ae86c50f992c7605d80b103712c5e01780590af9262658b8697123a242a03dc07b00b6288a3cfcb170f3e247434b890a92fb10dc2c1479f8c3a) (ReplayFast.packedGroup 6 0x213a639c32f13bd31c602584f08be3276c16185f098df1e2c3e14c6d8f1616222a8c5510ae931ae1d483ab0b9a1e2c48d88aa98d304143924c678f16214232fc67b0cbd05ee176817a953316cc4ec49bd8f420ebc54c84f087fb146c1fe89bc951f0a8c5474c6593b6060c26182bd17a716340dc804b17a5318e3e4858c98c306e401d83ea98bf223407a4a25944a06ca043c08718bb0f941d44c5b83d61b6c36885af13b9315e337897706dd091e12389dc98ab278c4174c5386fa208c1d64c4d8cde25dc4584c4b93be10bc20848718d2e21c2624c5cd0cad17060ee82a10b8116964ef843b0b4a28141ac46138c2626ca55dcabb08d5311e0f584e69883278c365899909cd30fe27e81b90076234a61ec78b074d30e64f0830d157930d61908b18910f10ec44383d6986702244eb4c319aca292a615c89509e530a63c589251155164602e8590983f0d7c1284c1d87c20c044864b8397060eba542c2af150927264ed87a1075e04fc4e44a718cde29c260dc69b0d3a141260bc9d7037e1e840838085131d30560df813d0371303e4ed84c302de30344ed8c0f09e5304e099866f0341220e441886c98230f044f74c0f827a1df2606c9db02de130c4b54c0b8b2e276a604c91b0f7d301e4eb8085084a04440734997932e295a0a7c86d13ae02144f240bd8752053c05e4bd193b605ac5e8489f8e5e276c5f08be9113d21fe6108915187a21fa602c08d00e20e9a601c3a10c2a1faa600c78b12361efa5ffc37706161b3a5fec3e50126041405e456b885e0c340364321821a1cbc5f48b43184615ac190844497f704fc34380b90d192fe64f0830b089219325fbc91d121525fe4ec81c3006e2d7a456c22b11ca25fc18188ac96c715cc5b1472b985e1caa343c68713b12fc638c87169723337c5c84bef93be0d4c5218358916b278c282408181021a3a0e6cbf317ea276c45a81cc97db02b405a89c897d70d0c1d84be793c620ba5f2c37d07c2274a5f1c4f313a52f7e2d9891297bb079c4c04bdb914a06da5ecc1eb130125ae0e1804b0b19161e2aa855f13d912ae15181dd12d51116086872f17d22d0c2ff858716a230642b9844509561c025bec5eb16fa37c25baca7316c1206630d8b7480fb01f40784815902a2062462c76b06be27121b6c36d11890d5633f847082430d5409083508fbb0c3c3ee8350975f0b045d74b758eba2dd23e6c61b0f992f5e40186e697ab15643ba4bd3827a0eba5e8ca9303712f3e2ce836504a127166218c450bde202412c836513892f264f18822978f0b2c1d94bc58d7a1b041d84829857220a2171c2e30c711b5e33f8dd285a70b4c45840d9828a1b5c06c81b6978714c44be40658b3a01941d74bc18a660c345684bbf93c205244f44bbd82fe0e5c02884fc839b07341d74bb5826a2ed25ddc91d11552ee608b83ae976f120c23e89ec976b047c3464187826a047c0c34bb38172084a0c3c9e1029211c20bfc18702fd2ec605980bf13912ebe0a583ea9493097c12d83ae913f227c4a58b42903320644f748379492379a16bc83705ae1a125d6c11f024a0d5a032c08300c92eae2da83a086370c5418d86c29753045c0354b3d91be238459e4ba780aa014c3174ba5841e09125d1c11f024a169250dcc2114362c6244fc645113e1d4a20cc11f024a0d4a0bfc17f072d073e2178418839307240e783ae8b571ff42d5457f923615fa5d0c61b16612e7e626845294db1c7c55f82608a8f1adc536854696ff268c5bf4b9d87fe2422547c859151d2e6e4f186db1332195a5ccc42d15252e5e68b8734972b2c143298ade97272b7c37e865316091e263c487be9723277c679863b12b12e3e0a683bb0b452e3642c8a889717228c0018808897317e42ab444f8972113a494c3f30e1d106e20d892896c71c045b184448fa3277c27187d10b8e13a226dcd6309b52d9e0618b6692330af448c4b89825e04a25c3c17913412e165348d00970700dc0ce4b6596ca168a0bac1750cb1051e0ba814689a7199c30b446588ca134a50fca1f16312dbe5b782f516d92d9e152816b16cd2e061e785fe96ff34045b8cd170f2925ce5b88d38901705ac4b9480196de20045b6472d96821e7c40587050e5a2c125becdbd0e292cb666f8b2c96a33064610864f16a12dee6a98d6696f30c3c2cb4b2d8c0a2d043cf863b19ea1c1256fcc190ae62c14255872a8ed7310c62285ef16591da66f383191bd1133e3b484ce87db0fb4267474f8ed21daa28cc3ed0ed512e628c84b888cb146423247358e6a1d3a56ac7351a7d1e5639a8d3c887b10f43ca40c7818e1e52229cc6708a51d4e5ff87528a7314d44f089a70a722772554caa913b922264448ad494cf275456f42a985522762326c64d13c1294e4eb8037023203c23edc23714a51c4e41189e28e07077453342fd85da0bf2284c50913c104ae225812a8daf1c4c4ed46818dae19fc3ed44238266108a190c68106410506046814085bb0adc16e46018e0618025b0cb6f16da2d8442542fb85f60baa562c16b15891cae395860096ef021c05e4b758d8a1d0a5b5cc4d0e011a065b586808bef04cc10a44458bee111248cc2a112312dce15583a09403161c32747038dfa1614381489b9136136a343c1a114021a1a1f8c3f10ea51e7e68a879e900f201c2714b7199ce2d4a5b5cb63189910d6187843496d3)))) (q (q (ReplayFast.packedGroup 6 0x8f433f86f310da14141be869d13aa28fc1f383c3071d173e39c875d19c6091452386570b9a0c5c04b839701c62f922cac0d113ad03963198637013e0392233c21f0a72119c35b859501a2275a2cac279050e052c1ee8cd3199624c449582830bc218742ca8b9b136625b441d883907fe21b41c78a3e8b2b276c30e87f509e60df4436887b075a1e2c276caf1194a275a10fc21f13b5101609988ae869b1e142028b09026628521a4c349069a0f4a10fc21f13b233b4670828704f2187434b837d01ea21b44eb887b10ea21e401689e119821ec4495893113c620e427687330a2e1b8c4ad85b900aa33542e785210d6a23842ca44ed8d2e13b43a18ac1131625b44708c7b0f162bc2276c7590a9227bc4b68656843f278c676861d06fa13b44ee86db19c20a1c141827904da21b44a689d7005a278463889dd1332087a3f0c9dd0db6266432b421f989202244f884f3196a04c4058821e89db33b46708287050609e430e826d13c620e41be894d104613b42e6897710da21ec4eb8c7118fd13b614189e310762534143827904da1f844f186710da2187441d84ed18ea264c43683ff0afe21d443c892b0b9627ba3f0c5c10fc2246c1ff8b2113ae312c2d48c710c4a0bf43c58aed1601172e3a285ca99db03444eb467d8cfa2782675c5390cad339609e81bf0375338e122824f13b933864ef89d7005a27846478c1b13c533760a187a5032206e2409cb2b1025336e02581c3037902de05b80bb034132f60a48055199613f44844327997a086a0ccc327139a22cc493819899b333644ed46af859e1aba33ec67d13c2239435a4cd9898a0faa66bc11901cd1f860a187e085f70bb417d4cd580aa052c4f94a219442291c10d4477892211da2d8c927123a16c2669c4cb18c1334665e821d016202ec0dd4ccf905e278a666c9df19ea05343b843c392da0f0a665c05509960faa535c8b314d622ba664c91b12151b1e34d86c6995332a44f143dd89960f72663c89308892c1e2178b06998b14e454f4cc3948e0912014c0f900520e5a5e1cbc313b9330648f8cb08227044c04280e6997f1f245b14cbd816a02b40dd40b3817e02cc0dd4c7193b6070c6384cbb860e16922e5c759082d0426084847b0902172a62ec08518b927fe1d787a1006e27fa65cca7b0f812de6187866089d31a942748b7885b30b7c31982d9076121364ec82af0b6221344ff486b90d6278260ac66f182930fe2798b2294df20ec41c87ec8e5b2d043968d0a8d0729bc341417f93b627840a484bf17f202540bf8c3e996f18544364a39884e28e265ac9db0f4e06ea323c9cf15e11906320864710690b8636682e10c4d32ce30d888d05bd137e20f84de940b216454141bb93b606e450281ba99631a5c485454d8d7a15340e64a3f8db628fa2bac839107616cc48545478a8e2782153c2a70ae932be18283e107a932b609f83ae85a72764337891d15b616cc1694b0b935e2c2a655c4f30ffd32a64bb8a86994f19ec2714ca581121ffa651c92514e11f163e08a7b0f89328625a84c113d9327e61583a8993b266432b4c9b8b9a195a556c9df08720c345564c6d9ba222f46e94c6b923600e41dd808518d60eac3368c6c993305c4265896a95b719bc48e836e94cb2b6c532466b8cd60ec264bc8af100b04cc18b423f847e08f2396cb410e5a20146844c958546216414b4c93949615846b14c8790b620f2640c37511fd31ce34a87ea989719cc03b89d696ef02545bb473f8c3e1cfc14b44ab895628a415f4c35829605243134c1593b21fb433c4bfd95fa0f644ee809f0eba141a5e9c05510a5156e2ad8bd292c7276c25f896297e314144f14bd38862160a3c7c9e1061a1e3a5dec16f118528ae6398c4a935307741518966934f007c00c837d09e6275245fc241046e2dba439c58510e62772285c8bf116e142a21ec43d17e6031c4d28bcd179628ac5fa453593c214d44d4453b93c227744d3853a8963249c25849bd937a27621cec39d190122b645689e0951f03445474b6397a6276a4cbcb630889197e5de89da8977088432f432189760c82008c011132d2f964118be4978312ec61a40d981b2276a1cac39517e125ae4b589da971330544ed4b4f865e2c82567c4c51781077e0ef8b88950f278c32b8a8694db02145fe47dd88761f723d6c3310f5920963918a6c809f0ccc02744fb803a00640e644158046007c0e6428d93b605ac4b240e585821d7411e4027804e276c2098415051a321c209841501c90a36146892f02d62092072c87113b22b144ed402b81ca03e42354027990e13ec0158331004e2d3c56789de969f276c4f08149057a2d3c1f544fb8b86321c4ed80e501f20cac4ef8947099624cc4f0853309f5324601c80e8945f28bc3454c8f926621a2646c5cd12ee02244e34c8b8f162c8a644c9330afd321e4ed870313ad321629885251525320e2798afc815303e401580a8807b0d6c01e8350833306644ec481192ee2042566ca4713a22b32523c1b918c2291a1acc9df06b228141ad4c818f160e6c2fb88aa98ff02241d283a9135e049c0324c7d8f161efa372cdef1c4e1b925c3c567170d28e62578a3898f7022462483a48b270eec2c9484f9b7a213a5b9c2e916e531e63c583a482cf09340df816698ef1e2c576466b8cd625ea427cdc5109d31d636889770cad213e4f08dd10b32) (q (ReplayFast.packedGroup 6 0x1ed45cd89dc83bf03dc4eb883910761fb409d80c90f4627840728279148619cc1dc8c0300aa18ac66a86290cd2141a07bc9d913ae1e8c4f0813b019200a4143828304da09e414581fd0ce6323407b89db03be27720fec28b0f4627844eb89db027600a4304828704f2130c638891b01ca223421d8ccf050609b40fe813b0f4627844eb89db098600a4143828304da09e41458c8d19ba277407b41fd8b52000418383770bc60bf43c586f3043627740fe83e507360c9c4bb87e083fb1e8c4f080e50876333c5fe88bb0cfe15fc0fe421b86ee0c1c25784ad181e2bf209dc9e316421a7434d8504805300a44f140f999ca276a014c0290996126c4a34029805203244eb40f7852a3272014c02901ee0e7c3d189e1005203dc180813b050e0a0c13682790146086c12380f8873f16a44eb41fd83fa1412123c9990bc9086e04b80a318c228842e68cc517362aa209dc287050609e436d89dd0276091c1cb40f98b9e2772014c26d050e0a2c13c821b052a00a429c85e109ce0e7c4eb853901ca10ec35b846701f200f21cfc88d01c9091e05185ce843700a429c8c7513ba333c50880e508760a1c141826d04f222341be8afd07ca0f8410d84f3048e0f841f284f300762d8a123c35300ba2d8a10dc9dd0036093410d824680531874014839f13ba0394446827908760a0c4ed8733094a11dc1ad859f11120df2399cb210d3a1a6c45a439f947e306a014cccf01ca10ec1be83db07c222343d189e1050e0a0c13c839f01ca333c21d837d0e661e8c4f08287050609e407c89d70d6e139c4cc8028873f00f427980290e660a0c13689990bca195c2e689af0112275a014c9dd00da276c6618b63014606a409e8b4500520d7210dc0ad04360e7c10e47a3805a275a3b7c1bf02622d323b6c76d0ede28c4680471780a6130c1a845ff8f1630222c5c9d9055e202401b87a2872b0bb454f4109821a17fa082c7fb0ff20e542c587168207041c08483050b2d024e082809302052a7e011801d17c529fe3c288e314d5192665c86488f472764621898704061e8a4adcbe91685234e13489d28d1f01fc34748cd92ee33aa464cc6111a606e2463c30506022a82280c9ed0a02239c5db89e0852b07ac36d8294855b13bc286411584d213cc156811515ad0fe618583f8828f051c1cb48b998763142459c03d08a120161b483528e77277c679863b16a50f5e034808d07ad00964ef844b14c219cc01284108e6b17c44e4439992ea0e62379c8af100a22ca2edc42d07be2bf21f7c7570e850c9666283a881cb278c2ed89d707de1e2c072828304da0c9445c891b0de50c964f1832501c91bce64b8af0864b20ec192857e87df0fbc4eb4327875e2b3419344ed87fe2c821f7c9e307de176c068882309da1b8c1cc89dd13321b6c32b46e390f620e465b44ed87de27742ed89e301a2208c1dc85a906ee26640ff861d10da21ec2a281b487df176c2768a4f07dd1536360854c8d6f0a0c13685a9012e0c5a276c4ed01a2275a31bc375190513b64f189df07de176c4ed80e5050e0a0c13c861d04da3304492894d064a0df441d87ed13ae0224436857f10f6233445c853d189a300c6688055159619a4625821f09e6322c27643ef87de030c4eb440f90762e721f7c3ef005a275a1f7c5db13c603941f78c75064a231c41d857e87df09e431b89df199e276c35b89d9181a0a1c6728b59079e2cec4f185db17c2039418789df0c3a0fbc36d894306fa1734279840f10da27c44eb43ef887a002c4ec8893179a26945f48b43184e1d7c611864316a2114c267858518320fbc4ef8dd11c4e33d42cc8d451b7a187461786f70e0229a4680876d12be1cd43ba88231a6213cc3ca8d511ace128c3c1840f1ade296c4fb8ddf109e292c44e885506fa246c43689d7169221ec04485fb18a61ffc5b0878b103d103e217840f15f91ade59089e30d3a1a6c28246b5983216142fd46378bb6278c0728a7f183621a22edc9e1005a275a072c0e513c200b44eb45cf98c22bd22cacbe113b627645e68cc68b231b6c32b4547933217922a2c5cd01120e92296c095134d11de4ed89df09860a1c13c804b18c219a4014821f93b6277c2618019003a012c6328591141903964f180e5043e22dc41c883b0afd0b4648e852c843f087c07282d1107620e42bf43dd953e1512168c3dd1266277c26589db050e09e41688019003a012c63884f113b2164448e8cb1094a2832168c9d710460f7405185a901c603ec13c828701a224c426589db0c3a0b4402a81b109e60eb443d886c85a3028c2d480e301f6030c30e82d108ee1d744ee813d09e6274c2e6865688ef187406182d105be18cc59e89710cad0f7614382791996334c1ee861d05a2178423389d685a31ce439e86e105be18cc28287b305a20f2a233cc7501120a0c1368a9f06fa2c2c10a80e3012e16a2072c0e513b6087c143861d1236119c06889d688cf21b441c89d710f621d443c883b005a15fc1ff86b5125624c423b898b12b625442a488b111661d64099878b0e862b044ec86870f4e314a1e1c43713d9039610f846701ca0a1c141827913ae030c016854713ba176c1e1873b04790f0e0a5861d0c5e01541f5849b128d08f648d891281cb052c6678287050609e430e826d099624ac498893307ba232466583eb13be0094072859513ae03242e7862f013e) (ReplayFast.packedGroup 6 0x1ecc2bd429b85560a6c3a142cf8d361972163c2cf058d24e649c87ce8c6b18f431a4c6593b22f2c35e8c64924301540a581b68e1b24843864be98e0a34e25f1cbe917c5071e02a81c70b1930de6178c3713b92bd64f3891519c6224c5e5864515e9338e59b8af499c3246c4854a4f8d2e293c4ff89e099bb2e1465c4cd5966e287a669cce7189d30de59b8c36999f2cdc5004cc7824a0d62628c149098a152a197c32f10e1313e5548c508fcf10ec02a87e7189d1ac63368616846f08ac11b82650d6132fe4ed816b0f4e15f22cfc02918b1090e29c859f048532f62488927121522064ee8c2d0d96220265dc9dd185e16145524cb992ba1e5250dc585143530de61b8cb58b0a2ba2658cc191829329630d841f10f62cc264eca3d0399325e34d890a80d7070c025806a9917257c60c887e98ff05bc50b41038206278263ac97713c5230e0c188c28c0b33a430242c7858e1f0a634cb93172121de69c88771a612b9e1bd8ae697fb0cbc43646e983c21ba25d9c0d3176528a62628bfc8b7b24c42de487d818621f2149c29714520a4a568c4bf15a128ce6f388f51bd105360a68a32813b0c342998439013931965c08b3498a32dc43ca8a41946233f21abc35714820d4a04dc2bd01921352040c09b06f60202627c30117dd01160c58044989710b41ad407d93ae0a8c03e4c3b93b6060c4b2803b1555309e4eb841f0b35194646086508ea71f5c3e3410d821a1d4c5f0810897531e845d483ae8a97152c4ed4c25966a2daa26fc08909bd2dde5bb89da98472c140e68b34983f1e2c2024c1594022ba45508c0f8b0a2be25fec9db00a60b0c0d84be39686252c1e74bcf885e0074180863696ef0f941f08cbe8c1b18342a4865696c72cd44a586f68f3f277c180879e96a705ac48c493d88920c2449e4b5193be19cc5564a4b93b224945254b4d80520a6259dcb3b06d2167259ecb4b0a0d2cee60f8bce922b2a3c48a4b2f82122cd2525c5b914952c2658489da96331f24584c1b909e204fc02384f295f330b459a4af593ba30bc2c28c37173d2b564f081490a110f3e1e7875317c22e02427c645166e213c5e541df8b1e077a521c773151e1d7c4af8a42959b1dcc547875f122a290a08ac11513ad0f1e4f383c68f2b34643ca4ab19a322b52534cd1715a91db6534876c955329a468149a393461db2229cc4f08a52a866278b18887b10f4612400b887a002a063c0c718492a3e0638c268ee7031c005464f8ee6193a37bc7730ded19163b98c22821b0434322472f821a1cba1e7c3cf0c8927fe65e89da937b26f44ed421b95fa086a371c41f0dc5265e0b589fe82ff026c0bf48ad846e22b220ec41d0c2d0c861908996848f20bc1234701865e1c02136c82f04d903de00f80f68a5b20bc296497598ea278a2a2c9750a89261663489d6924726144914a39856628e239fc1eb0e7d12ee11184ba934f20bc4d34a838dba2ac2077c0ef13ad03fe02a82c101fe18ca31cc2c1013e03f431c4a7b911a0392525c9d90e923052522c87510d9077e3af81de94872d2c1f641df83be0fb2512c91f12152886496891293cf0f3c39749c793ba30bc2c288b892bf27746168653117124ae183894e8a8f278c530854713c1245e21e8c19001630943af45518aa2276246ec4e305121f0a395c933128d15ce2b9872a8e5b33cc67e89df19be1cb2076c9d7085203b238bc71713bd1cae5ca872a913f02244e348118426097436647db8f861f043c589c08b0713042c1474590f221b2362c0c311b91ac64bb8811076229ec3ed43ef8d8a1d141f746af8d5e1ac23e5c9dd0d8a1d743e5489d9bce37a447b89e70a9a2764427c89313b51fee12783e516ed051e4f08bf9028d1e7e4ef836106b51c165a0879f14621c123f0cb050f6b13ec3608b248f471e2c21f4683955627722a8c6830d09107633289cd0efe0e82048c09107a90ac628e82b1083a1542168c4cb09860b42399c56715051c7e4f08a61127d16b604485ac8e03159c4da46f39976277a35bc92b122e244a35ac4f3075e231c1ed46778e3e094c4ee461d899612fc48445cf8a4627b22a5ca2507d5141e3b68cdf134501c604680710755126e0f381e508ef16a4008c3970ce600d4008446793ba09142ce840b86c2307a1cfc9df085e102a193c8590dd50a1e1618a8e84f305ac27f426d86fa0f8457e424786fa0f941ec41fd93be0c1c0fe421b87b21b3c04f85390c4d07f6196835083bf21fc5a5413b93b605ac67240f780320084548402993c603dc48e80e50f4627845a489d701862d64442888f021a276c5f0889f03be03dc48e87a313c200a44eb813b01920334141826d12da238437988b10f1604cc312821a83bf09e447288e311be2dbc5608b2f1c4e077c4b8867710b9077e5a4810d0e5e031c61389d70186187407b869701a20394442888f0f46278446f8ac1147e245461789dd11ca238c5b7800b0ebe077c6678d451ba22d644468cf51ade2f2469885610b3236f4522854b0eb21d0c3688af91832114c2c286f7099e1c04534876d1a0215644af87750f2a1dec6a887831ace296c4fb8ddf109e292c44e885503fa091a13cc0e508760a1c09d81df13ae223413c89d113b603dc48e87a313c200a45e4808901920334141826d189a1bcc3c58625064e04cc45885cd16160df2193c3170435091e5e586b48437))) (q (q (ReplayFast.packedGroup 6 0x13c4ee875d03ea22341be87110466048c4f189d903ea186c4eb871106fa02644f0802d054a26142bd4123996605dc319809f01d61c9c091821b0a72179210dc9e1195e0ebc1de8abb09c62de20fac04f13be08cc091c09913c20c342e2891b13ba1d744f186d118ea186c563883b107224fc2cb83ff02961bc425c88b50b6e24e204cc9e313b220ec41c80991912277a04cc839107625d44c980991246171430d804f024607d40f9867306fe26d44eb41238132013c67789d68133186c4bb89dd107220ec3e586c707fe204c282404f8b8a278c4bb856704f6060c40389e1009e19c44ef861b111a1ee4287404f93c625dc4ee804f0e9219bc40c86911075013e4ee804f0a721792027c5c5009e276430d837d13ae1c444ee875d0436201c4f084bf0516060c1338099077a2aec5e9830f1966290204cc5c5030609bc14589e3100e278425f89dd13b2186c027888d13ae1c441be883904ce154c2ae827b024617140c1826f0516278c40389e1097e27744ec86d10c36013c44689d70e220df441c82670eba052c25c809908c61c3418c84d303fe17240bb86130c0603ac279409993c205144ee875d0b8a159c446828b050a211c2ab80988247048c39281ff0b920b2c30947258a122784269848317a21c9446442cb81d60b2a392c1110e49134e4bb84d30a091c3636c87248aaf0ed42e48bd7072d02664ee888d0131099e20789e08437278c368880713c225dc563880713ba27642e285670c360df410d873113c20c3425f8183127e2af42cb814b04cd086e3ae89e113c61b4421c821a85971c9c1d7426793ba1d744f186d10972248c4bb827b12ea265463884f3121a180c16585570e1a24e2027c9dd0b8a201c4eb875d13c2277c18689d90c36278c4bb86d10ace060c027891b158e20ec41c893f0b2e0ffc0a58a5104ce12e445a85b71271201e2e2861b0ace278c41c883b12ea264c491837f93c60ffc1bf460d8b761f6a1c7c5f1071d0dfe1bf860c812710e402980928903212c24088008ab70b242ad47b98a662efc4ef8149097e221446486a107761ee43db8806906f0c1413647938d3a1a6c45a460d8da20ffc11a86b70c19100e3c987f708051c4643d841f0a1d101e41b8a33080e1c42525ccdf13be33cc31d8b7e948b29b41d74a4189c61982515cb6118d1071e0e386ba9443339c39d49099bce37a444b848716c123f65ac8b4908d1221602a84fc8f9f30b4552475596922e4a348c9250d221a5447e45838a62160a3a8c91f0b6a2faa3a5c6bd0d822afa398c88510ea21b2331cd450cc50d961b28ba88cc71d446a88a6914822ac230ecb4114b629a442145c58b8a278a2fac837146627ba120c24104ca305a023c0470af90a0e67989df170a0a0a2e5c09507ca27522e2cb210d3a1a6c282442b8856116c346410182022b9210dc30d098a014c161854b197e052c10d457b82d61b444bb8ac7107220ec48383ff0c3a1cd2219c3e518d5103e4eb82a5130a241c39a43ef8eaa2d7a1c7c37508662b921bfc6d10b9508d64428a44846308c411a89d485a3311433b8c4284cb008c010814c8457089c11585a28483090413285a2859f006400d814c846708cc0c189e3107220ec1ff8b20850718ec5b8423393c61b4414180550466276433782bd059e0b4441c883b07d61fb40a58a4b10910b3e141823313b20af452789de84670a0c4eb82cf06fe130c4f186d1119a015467d837d0a5a0af45658c0d0cc613cc1d789d5183a08cc671437f93c620e441d83ff16410b3e4f182cf13c2277c4998c1b10d10b3e141805502920b3c15e84fc859f278c41c883b173a0af46654283850627743e689d8850727744f1897707de0dfc14189dd071e01541678a2a87df2e6c4f0438f861a13142178055071e0d445a782ab0d3622d21c7c7e90b92242434d88b486ff277c2e3828313ba278c2bd82cf80aa17244f186d113ae186c15282cf097e107c4bb89750a72297c41c883b0a0a0ffc3338a5101a2052c49083eb03860b0c56c87270f420c143288616859f278c41c883b07fe3382141c9dd059e0a0c1bf8267071d0b3e3e689d884cf27744f18cf913c2315418684c50da2275c30d875d12ee01543e685e506fa20e441d8ac707fe105c1f7874b123608f4429826713c2131430d875d00aa199c52882cf02961bec49084a50d1a070c4a78bc70c2d099e45a83b504ce1714207843b129e30740368497132d103e43686e310ea14541c183810f861e2c3e784b90296248438f87a700fe2c8a1c7c9e3107220ec1ff8b2086ff0a0c4ee89d706fe315421c89e319f22784186897506fa14e447583d101fa17d21bfc9e3009e20e43f4840e850727744ef85c914be02644ef89dd18aa25d429c8cf913c201544eb8ca506fa241c1418b668133278c3688975132a263430d875d18362cc4282841707de1bc456c837f071e1cc4510404f98aa278c67c89e1061a10e44bb86d1107220ec56383ff07a62c8404c804f16a2051438f4cfb93c61b446544cf993c626644ba4cf799be339a55fcabf03992c0e6988561160508c611882330a95248e43c8922982f2cfc37b47119bce37a441b896f11ea18f225cc7110971044e08989d6850709d41418c170af933c620a8b6099df00a43ce4ced8556242a672c7e9122115fe499857e99c703943ce457b93ba27842e487cb0a0a) (ReplayFast.packedGroup 6 0x1dc48983970286332c60145df923a277c49989130d321a4c45a43e993c6139c191883b116e16cc48942d593c625dc620417f93c625dc4ec866f17762474458875113c20df4191883b0b6605fc4f1897713b219bc5dd8323107616cc4f0891d06de22c43658ac705aa0b0415e85df061a13141f4865d08ea052c32a88f9081e0ec22efc01118b22f2c4d289e313b224744bb866f11622eec1918765107616cc1b786cb1692043454782d5057a257c5a582c316b2290c61682b9058a0b044f08ac7104620bc2b08d451ade34c46e98dbd0c26242c2ac84c717c21dd43a4877b0d6219342ef84850a9a212c5e086fd17260a0c674872d10861dca326c9e313b224744bb866f11622eec4f084c70e920a8c3c580891856314a0bfc9dd057a0524299867113be242c263891313fe23243268bbf187605fc1c083bb07ca0c3c47a88f90eee0eca358c9df111a278c36589e110f6109c2128cb7176e12ec16d42d58022276433789e312ee24744588bbb064620ec2d986cb05462784563882f06fa1e2c3a882d5061a13141f4865d08ea2aec0a288b50aea12141da8a5d0b520e5c14b807f00c600fc4c886e285ab278c4ec891d12ee19bc45885e5071227843658ac717760c8c41d85b306fa1d444ef890b098e244c3a4838105aa052456a864d187627fc0bf875b11f20c3c27983b307761dda16ac9e30eca20bc4ec891d12ee19bc45889e1098e2f846798bcb134a0dbc3658b49021a2a3c56388230ac235146b78d311ba636f40088c59185a290c4af8b4b0c2615643ba877b05aa030c2ef8b59090a153459f86fd17262f04674872d170a198c3b942d593c2278c4bb89d90cde2eec3c58765064620ec2d9891d13be242c1be875111620dbc36589130702131c2f2838905462b1c41186b110f6223432f8cb7109212ec0a586f915920b6c3ad8ccb18c20c3c1d983bb05a91ac62d9888d0cbe21240a586f90df61d6c665807114da1ac23bbc88705a91dce69c8a5b1a9a2c34526878d1b8a376c6fa84b9089e111c2f5858f0e1e2e44384476593c6276441189770cde2eec191878b0022034420f883b0ece159c1518761033d1d8e2d9890a8ec3022410683a28ebf16cc4e146a193be22342e486a087f737145c883fa8eb7132c46444d7905e278a14fc29f09ad1d460c28183164117763ba85dc8e93278409f84870a111cee223844e8e4b267c61b47158cce1852378c395075d1b9e4c183be8993132437340938586024a2dec763111e16f2373c2c512f91aee134893507551abe06184fe8bbf27844238473028a16a2274c6150a1d0b6e4ef89e90296103c27183b10b8e13a216ac9df123a19bc35786a5126e0b6c2ef82d509d61aea31ac5f90c691b466fd87288d8f16cc32a46b18e4e18c2348c75b0ec627ba330cb35193a2d8a120c2411609197e30c89aa822f2d1c08b8a028cab18545d5465196921bda1fdc709077d0fce6988a4d186235646ad83f30e120fec6118b908bbb1dec2ee4365875e012c1b2464f898a214a322cb4b14950a2e1e7894b051517163c685c48bbb210c2ee4623888e11922bfcdc50afd184e67989df0c761dc20faccdf03e917763c18a5b09a62c342278df30b6d17162698df308ca16de3948446877f358c1df458f8e2a37c2268c4d11bc1160e4fb87868aff27dc6f0457b9aa21de22b7c7730ec9002e00587648ab7163c3b245578ee61d7a29ac00b0ebd134e71386548973389c2b744479c4e111a240c6990ea1118e29c865087bb14e41ee445f932e27620bfca1102fd10d6298855a85930b242c1440f89722772205cc5113b50f1e2058b3a86ff008c5e743199452276a022c333008908fe11f89dc83c324f44f0408183c20202165c2cb0c9d0ac625782b085bf188c63942cb821a1912156c2a309bd01e603c839685170f1c5a14011802233ea142c5590eed09ee66f8a2081331ff404c426f800e169a119c07f1529081e240847b109507d6673873b1a7103ae1038a6c809f2d242b940118b8a013c0fa801113ae278c651877f0f0a25dc33786170da2112422584e701d623041c482c10eba1d843ac853513ba26c403b8aab0bba197c02a843513be0ab433040eb8e92278c368841714dd00462e2804f03ea27644eb802d0c3611242258285009e17140fa89e30da20df44bb8ac713ae186c620826f046603ac4eb85c5009e07d44f186d1005a112422589d9002209bc0c18977158e0df4620875d04660c3413d861b097e01fc186837d054a0a6403189d513220f4421c89b314a617cc27940eb93be223438880ea850b277403b8a61002200d44ef87110b3509ee03f89d9054a00b430d84bf030609d416282b90dce2f5c31c890d14a623b41f187a709e6169c5fd426f8b8a128402740eb93be1d744ec82a5005a186c25f8183081e26cc0bb82df0e4e03ac04f8caf075e0ef409f85f309c609d4330868f061e29843468267806a2c5210dc45f1bcd07d64f189e1107220ec0fa85c513c627844eb8923107220ec4ba89930c361c041bf41f58afe277a091c90301c902663d986b109c5013e2e28183009e275c0fa81230f9a0262091c9dd0ce2048c4ef41f583ea02644ba88cb0f6107d64f1809913c225d448e8c4d116e1ec2091c2a314f61fba04cc9d7024602644f089d9009e00b45624123813227844eb802d13b20a942e284bf0c36)) (q (ReplayFast.packedGroup 6 0x151c38e8690868f278c2f2898d107205fc00888b50c2a172411a874502ee0b0434888570942203203fc9e3107225dc4f0846b0b2e0bf40a28485026a0e5c30b807f0cce2c8c43d8cb6867b278c4f0817f054a05ac00d813f0d1a118c58a891b18990b6e2038630842337ec191420d92ee10fc333878b0c2e273c194411993c20c344f18977098a05ac00d813f1576193c18c85f30d1a118c02a834f0582117430b809f0cce18540bb406b93c62774417817f0bca002c18686cb06fa0d1447587a707c225dc56383d3013e01b419e8347107213140b5891b0c9e1cd42be81b709e60b040a58003006e01ac288840f02322b4c38a8498841720a428f400b93ba002c4f189990bc903ae2c186e480172a9c0054047986237146ed8df50972113c22385eb1bde163c4948b46801727743298c2d00162f344d2856f1ba6278467989df13c605fc449801118b234c46de882f1a8a15840238d6f19be18ec48d810d0a321dc42638a8f0ab22f844af877502122d2c3bd8b371496287c421827b14b634e45868d4d0f1a29346e28ddb1bea12e422784470bd637bc2c78de71bd21c3c4a984850e12212c5c8820b01860044152816b04f203ac39a420b985a27745ac8754808f278c4ee882f0ac21b2c1be8d4513c225dc5638dbd13be34c43298c2d00162f344d2856f1ba633cc008817f054a05ac4498c5901a2107c4318cdf0c76246c28c8771098e15640238be107e21dd45ac8b81151e2cdc4af8a1f16962e1413d8ce71a72198c6a684a309b62c343c6808904162d645f08c2d13ba224c6f98df51bce37a444b8ddb12a62d846e283bf0e122e445a48b92841712e422784470e5237ec588820d0ec20ea43c587a7145a0fba023c16b058617cc1c7400b89ee278c4f0800b002205fc152816b12ee19bc16a8bbb06fa20ec41c878b0b66282402384a1092218442d48b5710ae2a34105803509ae24ea023c17f13c6002c16a866f12ee2eec3c589e106fa282402380cd0b5221640b44047801605fc4f189dd0d96277c02382d50cde25dc5dd878b123a179441c883b0b662b6c458808913c2131c3a4837d158e0044108887b084e1094237855d111a197c65b88490976052c37c82db0d62120c266446f82d62ef442b829d095a0b143c0421193c60df4008817f054a05ac3b08c53074a11bc2798211092a285a26bc1ab0349133615c8bd087f721d42bb404789ee278c4bb866f17761e2c20f801101a205fc16a8761162100ae16180468017278c4ee800b13321792005caa71a6200ac2538dfb1ba633cc4ef89e313ba1b2c3298c2d02fe224c0088c591b7a32a46a2856119be18ec5f0800b0a321dc42ac877507f6104c01543fb9ade1cbc16a877b12b62f34547895f1696292c4218a5b161a1e34269844f088e1ca46fa8ddb1b8a29346a68d3904f6287c0848b36864735142b085dc8057374c008817f112631644a28b5913ce0fec6b784d71a8a2b0c698802b0ac212946fd8be112b62a3c521895f1696184c2ac82d50eea2f345c08b37143e0a0c4218a5b09ba36f4586878d09a6113c22387291bea376c6e28a4d1a9a09ec69c402b93ba00440bf894507f6277c26b8d451ade194c6168b5913ce15bc6e98cf311263164698856119be18ec28c8771169215643ba802b179a0f3c547895f1696292c4218a5b09ba36f4586878d17c22e0459b8a1f04f634e46a68a4d1b8a376c6fa84b9089e111c39485eb1bf637bc2c7849714ea225c3878a2b0e1100ae4ee801102fe0fec4f189df10762784365816b123e131c5388c57189a19bc4bb85e505aa1e2c1918ac70b66197c45a88490772052c37c802b0b522d5c42b829d058a1ac43b043fb899a0fec008817f01a205ac19b833515190fee4ee801102fe135c6a2856118b225145ac89e70b962f341e78a8f12be2d2c6988a4b1086290c30985590eea374c61688931bf636f42518be117022cdc50f827b1a72353426d8b0d0f1a17142698de71bd2225c2278953088e2d843948b491bea2e4c1fd8dda8b972b0c008817f083e05ac5aa89e30cde25dc5dd878b0ec113de4f1882289df02141f283aa85a7128441e417f85a605fc4ec89e3002213dc2e584a1107a07ac27745cb93b20b521f4c91f13c6328c626897707d113de16989e313ba26642f244ef8cde25dc48e88b107d22eea169c2d313c6208a169c9e312ee27643378bbb0efe2784169814900220af40bf891d116213bc262892f09ee2a1c32b89b906fa0c342e58c6108c513de0f586d5142612843b342d389de27844f1897702fe2774365830d0bca26544c6853913b219bc5dd83230f16247445884c5002224bc16989d909de1c0416a42d390760b542d984a10896112411e82a3099216a41c08291033e0a7c16082d308fa120c49a876085a71a340a584f7081e1854169823509d513be00884ef057a27840bf89d9123a24bc2ef84a1089611242d485428bbf276416a44ef93b205fc4f089dd13be004448f892f13c61b2c2778ca3189a315c33785e505aa0c8c1c4899510761284252844b089216cc2d489c30546150c496887d0582223432f88b5109212ec37d82d7076218d431e88610c62015429b803917ba281a16acbf70d322fdc34988b482ff27644f187510cde25dc48e88b117761e2c0bf82d513ba0af42ef83e90daa1b4c1be83230a0a15d42f185b3076a) (ReplayFast.packedGroup 6 0x26418089e3129a25dc008800b057a05fc152816b0292232c66c88bd051a311c57881c106fa09b4405878b0bb610dc19f8be50652058422d41399ba209b416a8439179a0fc45ac8b49134a2e045e08af5159a2e1466e876d172e0c8a04ec0851266251a042c00b00ee02640bf89e10ce20524299809d03c2021204ecdfb027235bc008817f02d6026400589e102920af42628cdb023214cc186868d139e02745ac89e7168e374c69889e312ee36f44498c591236191c30b8c4d17c203e41f88cd90f0a19b45e68b81075e2a3c5b78b370aae190c5a584cf027633d46668559064633745a48bc08277026400589e3069e20da09cc17f02d6026400589e102920af42628cdb023214cc09d8b068233278c417409993c625dc00589df02320eec04a83e503e624cc119809913c620e41be813912ee002c0088a670a7233ac6238ab305a61a82119c9df03e624cc4a341f393be0464108813907ca002c04a89e306fa2784299888715c60c2c18785e900220af40a483bb12ee05fc152816b1236131c2a580550d4a1ff42718939103e2b543c587b709de21b4213861f0aca0a5c25081ad03e611542b484570ad90846008800b02fe05ac48c420d923a2f7a08cc9e313be20e441d81390ac235146798d3112ee36f4008800b02fe224c62c891b0c7604646b7872f17c2256c10689331882166411b8a7f0ebe30bc5668915179a1dc45a581090ab230dc3ba82830ef6210c52d82110186187c5ac8b3116de2d2437e860119d21cb443b8d4d149a37142688df301d61c843878b910e1108464ef89e3107620e410689330ebe246c5708011001601dc4bb82bd02fe0a940b581f90aca0a5c27384a1092a127425381f31712117c44682fd072e066c49d813300aa142c30b420d9236277c4f1883902fe002c15e816b13c20524263853312ca31843d387a108da2ed4182820d0c2a1c44629413993c620ba08cc9e312ee002c008817f02d6268457d8b870aaa157c2068a87119a0af40b5891b128e2b842658b8913c205244b28c6103821e8435a8305085501fe18385a880d737cc6e28ddb01d500ae1cb8ae71311002e4f189dd001625dc620400b954e01ac1f289e313ba1b2c65489e112ee2b1c005837d13ea2d644f3856b1ade0c34048801102fe00ac6a28dbd147a15846988dd3112631645a4828b14862a3c4af8b4b0a0e15643ba877b00fe046422480848233004462c817f1126374c698802b0ac201ac51e8dbd001627844f189dd0d9632a44bb8ac706fa15ac6b783e513ea2d6418685e51692279c1458a8f12be2d2c6a28a430a0e15643ba877b00fe246c41c890d0c0602444c683bb098a165c2358939028a11dc2f1878b0f462bc440b82c70c2a23c443a88790d2218ba042c44b08ed01fe4f189dd0d9632a46a28cf5185a37ec16a8bcd17c22f045c98cdd10aa210c69c8a5b1a9a2c34526878d1b8a134c6ed844f1bea16da035c9e313ba1b2c008817f001627846548977158e0df42f2830d123601ac03f83e1195e23ac21d80850892128422584770b52018c3774085803a278426289e30b2e11ac09c8135028a083452e84770dc608ca03fc00b00fe0ebc025800302fe1e84035891b13c200ac4f189dd0d9625dc563830d098a0a940b5851f036e0b040a58145081e24e42cb8449094a16a4575852680d700440bf800b13c200ac4f189dd0d9632a44bb8ac706fa01fc0428d6f1b7a33d46988dd3112631646fd82d5179a2f841f889a514862a3c666895f0ab22d2c08c801d120e2d1c5ac8323170201aa08cc01118b22694547895f16962f844f084c51ba6278c4ee86cb02d6224c3d083af0e6a012c6388b59036e0b045c0814b166e103c50f876919ba0c8a042c01102fe002c4f189dd0d9632a44bb8ac7061a13140b580d10f5a10bc53184f3007a104c1958a8c80ff278c4ee86cb12ee278456385e5195236f4005830d005633d469884c51ba6194c616801102fe0a940b5889318b20ef400d8023037e04fc55d833d168e118c01c891b14d622c466f8c4d0f0a199c6098bcd092226946fd856f0a3214144858ced056e2f8439a85f307e22d641608a8f1702257c59b8b4b143e141c66e8559064635bc431886705b21922035ccd519b900ae4f0806b0016278c4ee882f061a17944ca86cb06fa25dc5638dbd1a6213146e9801102fe05ac4498c5912362f840158a3d07ca15ac03686d9012227d43018d6f0e5e10ec2168437069e2d644ad8b4912762a3c521860712be2cdc5a58a1f0eda156403f85471bf6339467b8c4f0646379c6f48461090633640db8a9305820f1416d407f810a0eec48d89e1061a278c4bb84c508d6165c0a28939072e1ff446b82ef10f610cc077402b93c62774365883b1072246c5f089e100d6002c417830d06fa25dc56385e51b7a34c42628dd3002205fc0b5889318b2046403f8003003a070c01b804b005631c442581b706ca2d6416082b90296279c207895b12721da45478a430b2e257c5a58211061a034420f842f14c6073c1ae83e306d2161a108cd6f1692181c59b8a1f0eda156410885b30cde197c424421188be33dc2488c4f042101fe0bf800b13c6277441785e513c21b2c4bb8ac706fa20e448d811900d60c344c684c509e60ebc47988eb13ea275421d834f0682027c49d807f041a22d430a83470b9208d43a280c902ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac438884e48d6326b430d888d124a275c04482a30e221414236853d0cf6190456c46a596b230642db8ae90c0e151e1688b74866b0cd450443379702151a143c375083e159c0628337066a0a1c4ed46a1923620fc3c4467793b627844e4891b098d194e2b6835c87f715b432142b5856a1d1c3a68ac108da0fea2b7c56f0aae194c60c80c68cdf00dc66b406b9132296c5938b0d0c8601aa0b8c171164119b6068863c8bef185c04485f685670224159851d0431072e0e981ca8cd333745188b708ccf21d44414447888e113a2b9cbd50ae5002e00589da8cc70d742b4464f85ea1e42326ccdf0ad90ab606882ac8c3b226430e45c7888e171c28542d985820b62135c2c104ee09ac39386328c8f25cc32144899ba62242045cb59011508ee1d98488847308ec11c89d48c8b337c2b68b0502122cd2310c9e1097a1882321cd450ac22c7231ec61f18bd02461f280908c6b05d42d4859a8c470224469851b0d7518465ac8bcb170231942fe434b869e0d2c57e45fd96b22cd4678846e87e7277c31d8d3116660fca2f5ccd315d2043441341cb83960eba2f2cbff072d0a861508179169a182a2bbccf3170a15da2efcb270b062c122eec9330ebd13de4ee81dd1055136e26d878d097213dc22745cb9ba2163a232c78d08c9171e6de88908b1f2d746de859900d5119626d84b908ca13de22384f71b7a163a1a0cae90f6a16da091c2bd0c162b141a081228b8b16cc4244535887a14d22a5c16b0a9516de6678597996a2be4550458384ca0b3c404457d860216922bdc34509d515e661789dd0b0a15ba2b9c8430ae515de4ef863b093115ce3bd8a5b0ad113ae6de85990b0615fc275456d8c0a2fa22b2cdbd0b3215922b4cb0d0b0613ae26884eb0e7515962c1857f09a213ac31145598c762c9a2a5c18517ee27622a3cccf0271147e5938c5914390fde4ed8be111262b7a190c3210ae633a41fb451193b6279c5f1408b8116371c2fe44b99bea12e2285cdf50da113de6fa85ea89d737cc36844db9b8e376a26bcdc50e41134e6748aa889a337ec26944cd972e15ea260c5590af512665cb877488ef1c1469d446d9922275a108c46d0421092612489d888df2d8c4ed435786ae277a236c28b109d11ae2e3896e85970a2c5f08607109e0b2c4ed445d83be184a165ca0112960b2a22bc91d0ec50a2e14589da88a708cc6164175889605d221fc83912ad10d64ed89e1027e2ec42844175828a07940ba443393b62784299814904662322215cb1913b50fa64ed8be107d1103e582840d92b20f12105c9db07be0f8c3e4820a87df35142b08842842332c4449821087d721fc32243e991262cba1e2cd45160508ae55b8b470456261c38342278ed2089c04c4167827a059a141c265059e0d9c141851b1416085c0988a7c877f14144f1439f90da0df4486438f93c6139c1be88ea86cb278418684c50d190d766a2856111350d1e34e890a868b1c2c64941678262059a1a0c2a1068104860d58120868300a4577433f81ca2bba19ec67711150c8e4f088e50af10c3e4ed81c3009606da16dcbcb13b2337c4b48959082a1af45c742d598322f2c61686f713ba27643f08ade84f7199413d42d3898210d2163c9dd057a07743fa4283859e29241b3427b8d262a0a07ccb0d01f109e63eb87c084db20a414b4249854205ac0d1423793be13140288331073d08ce29981dd057a05241278248842330645e5810d184227641658469042108c6028885884232ba44c38c19182a2ba4439874a83f3247c2ba41f3854209e20e3cc19079e308423482cb182a2ba40eb876a82ff0c04136413b96e232e413282cf10122ba209ccb9f181e114a094c27b1a7103e66e280f88233371c07c40eb9be603aa07ccdd30f1a376c6fa84b9089e2df4223409d9722026660c889d12de2cd44398b04810b207c2714011961a01aa005c00b13c6208a005cbe1002231644f189770016026408c8085013a2784620817f054a05ac04a89a719d607e40618b5913ce224c4ad891516962b3407c84c3185e16646e882111ade28f42b08d451a6236f409d8bcd170230dc3b685590eea1dec66f8cd319ce210c52d8b0d1be603ac6ed8dc5149a353469c8b2d1692180207ccbe11bf6002c00889e301320464042809d13c216644bb8c411ba208446b7801f012a34c46de817f054a05ac4498c59123608dc4a6813b15c22e3c5e683f119ea269c4d28915159a1dc46758b4b0ab207e419180c30e4a337204ec9e30a6614b2042c09d0022002c15e809902fe05ac07c8c0d075e04e467a811906022f845c38d6f0986278c4bb8085188230bc2cc85611a8a34c46de82a51126316411b8b610252374409d8bcd07e2269448a8acd169633342ac87750ef609b421c8b5916922f043008cdd10aa210c69c8a5b1a9a2c34526806a8277246c4f18977057a05ac51383e90cde31343bf86d50da61cfc55988df11c208342d987310b7224c460184eb038d04e608c80990602004400582bd02fe05ac07c8c0d09e6130c03b89e306fa09b41a2834f07d619a423b82fb04620b4a094c077057a23645308acf11ce04d430b8625026611dc42d8128813b027467a8dfb010a16644f189771882026400581191a6236f400882bd02fe05ac4498c59123608dc4a38b2114fe32645f080f916de0ebc279814d06020dfc6b781390232) (q (ReplayFast.packedGroup 6 0x26544c6822104461994349820d0cf21a14496831f056a14545028c01066904ae45a86990cbd040e1ba80f9907622346b7899913ae002c60c804117962694063803116b20f3c43f855713b2266c6a28dd313c229e448e8aa71a62276c5f08561097e2e0466f86b10e9e31645a48b4b13462f5407c887b0e2218644a888390a0a16cc25d86650ae2052c37f86f90dea1bec6168c4505ae209c2fe85eb15d220845828843077622fc2b68a5b0c8613745ae8119078a2e44220830d09f6118c20e40f993362a9c2b08d451a62337c4cc89d7001630640208bcb134a031c0188b59079e21fc2ab874f13b21ac462c8b4b13462f545a48be1170202244ed883b1ade0a8c6e989e114f214e41be8951107216cc32f8505097615c40a586ff0dea30b462288270bfa17ac5748b05108615b452d864309ba2d7408c83c517220c341b281e10d961c3420e8895139d02be1d08615150100c601884a7095203e2018c0310306276a018c539133602bc4cc89e101f2157424e804113b2154c4ed82c308562ffc25084350206275c044891d01860a8c53c86d501da1e4430d837d007219243688c95120e236c3fe84bb0062179a07cc9d70546030c3d480af008227644ca898d14f224744ed808910fa2e8460d87b1082e21ec49682b4815f0a1c4eb406b964e190a020c06b06ea275c20f8041015e00e448d80370d4213cc1d6878b10c628b2057c19b184e01ae4cc89d71336066c0b680410546278429c806b01aa04ac1be8907020e1e42035c839154e26644eb800b0336337c5a4899b015e20ec5ac872f1832031c2ab85611a6235bc0b6804102f20a8c6a28dd314f214e44ed8be111262bbc2888c2d10fe209c3a7806b0d6216cc62c828f0cbe2d2c35283a11346334c25d857117aa0fbc5b0814b0dea296c3038c4509ba2cd4582856d0c862d7423283c51722078424d406b93ae223441d891b054605e43d480891a62374c4f0806b1a6235142b089d70016337c3978c19018e155c5ac8be10a2221fc3a782a313b62bbc616882711262f345c0813913462f544f084bf16921b640448d6f02f2374c185844906ee211c372887b084a1bbc62c828f0a860a7c35282c508b6334c1038dbd0b160fbc1fb877b088203e2035c1a51a8a15840058cdf0e5e3064063855716b22f84288887f0e9e0a8c4ed8aef185a209c4498bcd170204e44d18bd5169218ec36c8d6f02f221ec21286ef18b20a3c2a1829f0d4a126c1628a031b7a334c679877b07de01aa0d2c89508da250448784f3151a2b9c1cb83ad0c3622a43c58bd70faa1f0a07cca5b0ada0f141a280f8833705b405780411332275c00582a31832266c6a28dd313c2265453c853901a2032401680c3019a16a46b78c5916b22984000830b0c3e22344f3863d06fa21b40638d3110f6155c2b080891692337c33387450a32276c5f084bf112622844f585110dc630b40a5887f104e212c5a586a51346334c5ea83ef14b613740bd8bcd07ee36f42b68b0d0c86119444883c501d6110432585f482f720ec2d985710cbe14120b6c99913c205d44ed412b806e00d427985e48203002c0f2889e815f208c53c899b1332275c00580410ace022405789e113b605d429c895106fa20e46988b491076337c3978c19018e155c4498be112b621fc3a785611ade128424a849d094e154c2ae8d451ba6040448d89db015e275c2508495094e0a8c4f0853906ee211c504817b0f162a5c3fe812b00320ecc4a88af082570ebc63f8aed12a104060958019004228f44c383e5046630b44138b9f13462f5403c8941127605b4028887b16b2292c377860707de31642cb8a5b09ba34c466f810116b2181c3308b050ada190c5ae84db078a2e44186834f071d04ae48d89db13ae02240bc82a3016e10943888619025600740e18c7f15ae117c099802f0b662ad40db412b82f2275c15189e1075e0c1423a848508fe22c420e8a9309b101e642c8078816f225437183ae815f275c00580890ace128424a849d094e0a8c4f085390c7a187c06480cd05020df44a887110dc6246c4ed81750b5228243c5839d15da00ac63f87af141501064cc89d7026205e415189e10256079c057849114c200d402040af815e04fc4ed40af9332275c005813101120a8c29c89e10256079c05b82130b9a246c057819b090e22c433281a51332278425f89da834b21ac42c83b51169066e50c89da816f275c09881790546278405880bb01a602dc0d2803514c2066a095c99913c2275c00580af026205e4151812b141602c405d80d3016e069401a819b0892128453085a9151a0354358419b9432276a05bc491091a1422057c99913ae002c0988179054614e405b8a0b13ae04c40bc82a313c2066c56e80af092212340d18abb006a1c120cdc9d703ce04c40bc82a313c2066c0bc89d705461244246886b08e6099c42c419b833606845308859017e0fe2382c30b10b102de05b80b101a6124424684728dfb02ec10946ef8c36143a372c03f0dc727841828a9508e91b662a98a388dab143c21484e48da7186c1be8711193d00ce019891f09e630f43df46d19332275c16180c31336278429c8505076a32542158bfe8207040c4eb444b93c212fc22589ca8d97278425f89d7019203342d48a6113951ac64cc89d713c200b4358451590f221d428a46bd83ba2582358c9d70c36) (ReplayFast.packedGroup 6 0x1b402f891d014a14e44cd899913c200ac4ef842f06ea08dc4eb800b0546006c011815b0172034c03d832b10b2282a03dc07b00160a8c0688c8104fa282a03dc5391332266c1ba802b13be006c011815b017e10bc4f0830d11d6057423d813f13ae0d640a8807b03750296052832b065e24bc42c819f192a15542af82b907be0f8c27989ed0096201203dc0d105720b142c3842080bf14e44cd899913c200ac4ef830d085e0dd411b84c513ae002c15180d113b205ac02f801b00462aec0ad80f903ce02ac64082730165017e4ec816b0a72266c4cc89e10056277c186842f06ea1314079899913ae00ac4cd89e113be0c34217837511d614e403684c5014a0f440a2885f00be042c4ec82a3026e01ec1d78037083e2952085c357009613ca079c365061e1142052c359007a288a018c9e1027e13140298365017e06ca015c02b13b200c448f890b0d261a6428240858c8601ba03ac3410b6e209c22981cc80df2d743c684d10b8e113a015c02b006224742ba4047857a10ca015c9511332275c0058c19179a00ac0ee8c2d13b605ac023858b133600c44498dd30a722a9c1f88d31104e01d46de806e80eb275c1be891b1ba62784042800b1832224c5e681dd185a05ac2c58d3107e2209c6de806f134a031c45c8557173e133c1be8be1011215846a280a507ca1e9c4268927197a131c3c9873518b22d645748b810eda2cd45ea8b0509a619a41f784a300ea2d1c2b48cdf0ca50296591878b01c6216448d83b5121622ac17288b4810b275c04489e11216131c03a8085077613bc3c5881f11560b9428282890b1102164eb89e10f420ebc098813f049221ac437407582d60a8c081897f041231e2037c9a5018e22e42ab8b9f099e2f842b08d45083e35bc66f8b210212268c3c98b3517aa31645b5877b160a17ac2b683ef06ba190c58688910f1a142c25c8446808f26644eb800b0112266c2b0802b03ba30b40f381e51a8a00c44ed8bcd134a306406385571126374c4f08539003a00841f08dbd154e2d1c5f083f106fa34c443f8827120e32bc66f874f16b202844a38b211702029426587930272116462c89a30b6e334c2b98d6f083e2c8c37182ed08a900ae4ed8bcd112636f41f8802b12a226644eb800b18322694063887f0aae29e44cd8aa719be1d3c0188b21004200745a383e113c20c142b08d3117c2276c6a28dd30a720df43c9838f120e31645ac8b4b1702268c2db8cd300de15ca015c91b1332275c0058c19179a26940638031133614e44ed8d4507e221fc4f08047005a31645a581df11262f840618b59170216dc3b68aa70c3e1c444a8837d01a235bc06680c90ac234c46de82a31ba601d41dd898704660f942778c2d0f162cd4576881f160a282c2d184d300d22dc41ea802b0ae6086c0b440759332278429c899b13b6351401884c713ae002c60c8bcd134a031c1f8887f008e00b462c8b4b03be224c5f080c316b22e042db876d01a2187c553871112a235bc04485611a6236f40b582a31ba61e84426828d185a2cd403a8dbd179a224c0b589d700160a8c60c8dd313c2006c539813f01f2214c5a3868d147604aa03ac3af029a00dc081897f02661e2c1b78c5307462e2c1ef83e302ca2c142698b710ae6175c4148b1701cd01be6b784090215011e4cc89d7001630645e689a5018e00c44cd853913b635141f8887f154e34c45f08dbd0aae224c1518dd313c2066c5ac8b81199e04e426780470036007c539813f01f2059c5a3836519be292c6168cf30c2618ec57984cd07de2cd42518b6b01e615a2023c99913ae002c60c8bcd134a031c018899b0a72276c6a283f110fe155c4498be113c22a9c0cd8b591702333c09c84cf111a15846988dbd02d60a8c6e9884b1236242c023806f001630645e689a5018e0fc443f855711262f845c08ccf0272133c2b0816b0546351430d8b4918b2260414b8b5b0b2a2e5466f81d902c60ae43b6856d19a62f545bd835d094615a46f38de90bae280c241893509ca044408b406f8e2201d41dd8987046630b459a8b6b0eda306c62c8981052e2c140ec81630572134c1418b7100de0f940448375081213bc3ff83d70f162bb4505406f9ade15cc235826a808f242c425800b18322f344d280c707e221fc2ab889317c22e046678139099e02242b08d311b7a05ac1518d4508be00641dd8987046630b459a8b6b0eda2f54042861b169231644c082970bf60c8466f81d90572134c2b6879516d235345bd835d0e12128c2b48b0d1bce37a42eb88970f1a011c241893509c635bc037846d10ca1922042c3e507760224151871106fa1ffc277878b010a2a5a079c12906b901d64eb871101120a8c44a83ae80df002c044816b0546067407981c500ea044403782b30a361e4c136419b923607cc485879282db108c47d848b0ce9056e4f0856b195a0d92095c9a5018e22e41e78827173e337c31d8af317c212645c0877b166a15a45b5861c820700dc0e1824881f304c40698a0a81b7056c2e689d7054627844f68bb702a6036c0d04041883e0e8a018c9db01f2040c1da89d7054603442b381830f5201044ec891d006229e444684df116a088411184bb0cca1a4c2b8820d0cf21a1437d892d063e299428a86410a6e18c2081c18300822764095899913ae0a8c07c80d10082276426f8567083e0224081891d13c2))) (q (q (ReplayFast.packedGroup 6 0x198a059c9db016605ac0c28a2513b102ce015800b10b2276c4f084c5027e0c2404482a3176611c407d80e31ba636f460c8be1087a29cc0ee8c2d117214d462c8b4b099e07ac00f801b168e001c18c8b5909ce14445538545104e34c4417841f15d2337c6698d451ade1db405940b783d6173427340b38ac215ca055c16b13b224742ba402b8056276a036c0b1015a084a02fc0ad009e02c46248212809f002c4eb402b93ae1b6c00580890546001c0158c49006226bc02789d9026205ac10980b104ea06ea027c6db0eba0a8c0278031135e001c13f8275107220ec3f6806d150619fc02f406d98060154290405f82662042027c24d03ba0862015c9e1061a1b6c4eb800b054600ac044813f098a33145d9847100561b6c66289e1107620e44eb800b011204fc15183ff135e09d40f38b2114c201444f9403f926a1ffa018c0b50df900ae4f0830d13ae002c4f0813f098a1a3404486db000e31241518bb2800f001c015883910760ffc590402b93b6208c4cc89e113ae266c0158031000e00b4027853913be0c34225808900da017c262803d15ce186c3ae82a310da21ec44a803f09e6180c1d58ba7175902a602b805b0f21013e4cc89d713c2001c016805f006200ac4ef8995131a29e43ae804f0c3608d448d83b5054621c434b87b10316105c56083850706276c54b8a570efe00e401a85511076158a027c0cd13b200d452c89da800f26644eb899b00be2a9c00589e11ba600ac0188c1918b2001c6988dbd0ac235bc67a8d4503f2276c5f089d9179a0fc4556843d112621fc0ef8b591696141c5c08bd50b6e1dec66e83ef0ae6296c484806f0c86013c326400793b614e44cd802b133227844ef830d00be00c425e844b0152128461c8aa7007a18842a9809114f20df44a88839116610b405586cb0c3e1894436878b15e223c45db80070a2902ae41d89d700160224250893f0296188461c84950aa602440c189e1097a0a8c18686e510f621b465b861901561e2c31280b3057209cc0d38bb70bee107406d40b383060a8c1498c950936110c2e289d88157246c57888ab102e04cc332899d076502a602f8aa71332275c044899b13c200ac018853913be0c342258183097a0a8c4ca898d14f202a4025805115ce01b401e84f30c0625445c6844903c2189431081af0f160a44578861f11e208d45d387450d2102a64f08aad16b2279c4eb800b1832031c2ab8c5919be14640c189df097a246c6988dbd0112158415188a1185a14e40488d6f061a33d46a28dd3082214ac4a7842d169202ac000844903c2189417e8c390c42052c3c5884b051621fc4138b4b015220ec2d985710caa0e8465b85b910f625443e189fd0766203a054c50715e627645e68bd5027628e40e386f70ef60fbc0318b050152296c3268007053a2c34321861f112208d43a285f501d502ae4ef89e1082210b4186852b155a2d644f389d700163064063855718b2337c28c8183097a246c6988dbd0112158415188a1185a02442258cf51a8a374c2d48a89053e216424d804517960f3c43f8b4b0a0e2f543bd80a903e207bc28e8427054e0e8c248878b175a0bc461c8621152e0bcc40d8401047501b64eb82a313c230e403681e714c102a660c83cf104e279c063887f16962bcc09d83ef14b62c340318a0315d203ac44c88910c8615b41208b26812313240d6865a80c723141b089c4807b10ec2d2894f120a00f457388888063276c4cc85390056277c01880910152018c01589df006214e44cc89e1061a12944f540a9865a278418686cb089619cc4eb84a717b90246252862080c7052c29c899b0056277c4cc89e1061a1c4c018844b0ce6186c031833315ce024423080ab00be14e44cd802b13be26644f0830d0e2600c422586730c361cc43ae89d70112018c196833310b201b4365818310722b9c04883b7097a26544c68a790fda15c405b8c03082e109c43d805515822ff41e0843b01522432055c9d713b21b64044832d0666216403689e1061a1b2c2258ae7097a02dc43d8bfd08763074486865b08be054c08a40a98cb6082a036c9d70016278409f83650172034c10e40638546275a018c37d13ae018c4cc89e1133600ac4ef830d13ae14e44ed8be10016131460c80a516b210e4367805307a60d4c07e891b00622d144978b0880c7018c054850680c736f44cd805f0e2615846a28d3117aa35bc0158cf513be26644eb8dd313c21dec03183391a1220ec0058cdf15e62dc41f7857314b624240378643164e226421f806c81532f840058c19087a14d41f684cf18b221fc3dd83f0814b10f4288887f169631643dd89d9179a224c19b406d8056277c21c8b5916921652031c9db0a72266c4cc89e10056277c186806d11d6017c38983d30ac234c46b78cf51a8a374c05280631332275c005802b13be2784262853913360c3403688eb07c207341e98b470ed2012c45f835300ba246c05980ab16b203f44978b0880c715cc4eb800b13c213141868cdf05462bcc5b88d09059e053419d8abb027e0d940a080b9017e282c0db8063015102ce5e681f881572f845a48444814b15846a28bd50ef633d466e83ef0ae6296c5a3806f059e190c4ae8b2680f7351426083ef094615842b98a5b044e01bc326864280bf276c015899b1332278411b89df098a275c15180d1085e0c3429c837511d6) (ReplayFast.packedGroup 6 0x45c21d89df0ace278c250855d0aa6224c4ec804f17ea2fcc0e881d7082a13ec1be8823107220ec09189d70b6610b4151808909e627b4507851b13ba0ea443d8cb70dba199432e827b0a46278208bc9df022e048e4f1855d0aa6224c4ec8bf517e607440eb841509f60df441189d7061a0c04044862309e627842a6878b15fe238c48e87ff115e21ec3538c08822f13ec20a89e3104613cc023849d094e12842ae85531126276448f8bf517e607440eb835106b601540d4837d105e20e441d8afd13ae16cc4ee8623180609ec3c581250cca28642a688f7115d04564ef84390e2d011e4f1883913c6224c4ec80470bba20ea023c9d713c615742a9889313b2247c5fa8bf303a2075c20a84fb022a278c0c184a1093a011c4ee80070db6174c4f1818311262764250849d008e27744eb89e1005a0a8c2ae8553123e2fd45f981d103ae1afc3d8837d011e24dc311896d12e21e2c2868a96822b2a9c04484f300220df441d86230ebe1e2c3a987d710f61f0c3ff86a880eb1af44ee4011801630645f0843d13be224c5e5808909f6208c20a882f09e6276441d88390bba0454086887f021235bc6e9875f126e132c2b085b31a6235141be8cf30d82060c5fa8bf303a2075c35f889d1b7a316422e8b4b17aa1dec08b85530aba1284311804713ba30b4592801113c230645928ae900ea209c0c38c2c8023337466f83ef1132004208bc2a311422774003865f0a2606d4624896d12e227c44e9850d18cd004652d83f300210456411837d01a2159c381841f13ba0ea43ff8007189204460478bd8821716a457380788203013c60c8b590a22209c3528aa11126184207ec425180e2ee407340fb83f607b431140f38b4e1a1a06ccaa115d2151c37b40d7801a00545c640d385460cfc41e40738752225403986b88147094c19e89dc802f035c0ac81e313d9003e06c800f13b2275c07980d30a72002c4ec8c5913c60794646808f13ba1704080851b0db204bc1528017002605cc05189db0246040c15e8091093e123c58084670d0e0c045cc835881e731644f189d713b20794646808f13ba186c00b801302e60ee42cf86570a0a1cf406980a313b61e7426182bd091e2b2c594879a81b33164664879281a731644f189d703ca323404789dd025e005c00981730f4a276a047c0d313c5003e4ed81e518b2278c079800702fa003c00983b9124a023c4eb89e1107620e44dd85050056051426287ed09da31cc2dc871f14c205d41c680550a4614bc28481330d0a0b340db80d903aa055c27983b3126a307c62940f398b203ec07e8c5901f6277462c89e3057a05f42618143077203cc28240fd93be036c4eb40fb8d2e2fda047c5e118b225d46198cc1124a278c1dc81e50db60efc1be8c491072275c34a85b905be28dc08082a3042a26bc1a68133011e1544166833d01f601542cf870113e6327c545887b0c5232da07dc65f13bd03e64f1883a81e72b2c16f40db93c620ec4f183b90a0a20e42e480f3077202bc01c80db0312300c24a879a81e707944f1818901b627744ed8143094220ec41c86591531039630f861b0525038e31d8b7081b727740c482a301b627744468017001e039464389da81b71fbc4ed40d3800e164205fc9e3104501b6015801b0c2a130c69882a300da02fc00d800b0c2a130c1518089000e07ac05b84e700be00c406982b9058a06dc02a803f0d321faa069c01b098606e205fc19f00160a8c0588089015606dc02a80bb092a29d205dc6990fd502c605880ad141502ae05a8b1a807f002c151808913b229d409884af095a084c134825b007d01b6616801b0986002c1518089000e01b40f580b704e2017c01881b880db00ac2b08d4517aa31640058a7318322d644f380c711722d2c66983ef00361c046b78a5b09ba00ac00582a300360ed4064806d011226bc28e851b0e0235bc62c8a7318322d644f380c711722d2c66983ef14b61054055800b054616c404489af0b9a032430a83b51ba2374c09f8a61025a16a433987ab0f1618fc578813318da087448980bb05560a240dd8c090f860b0442e87f08157163c321856d154a002c15185b100460d3459f8cd105720b141b38b27113233d42ee8bcd11f901b626189e1027e0c345308a190b4202e4505401b8056002c151808914e6306462c8415003e006c00389db17c210f45a3806d135e17346de80ab018603445ac8d6f0a22139c553882f03be1b7c6988839014a35143b3856113b22f340b585c11702337c6688c2d0b6e268c6698277166a2f541f78573160a1dec52d8dd30ada190c2b240ab93b602ac0b589d9123a15d2055c02b18b2002c60c8be1087a105403689db0e5e256c43f8b4b0546022400389af03be02cc6de851d0a36007c00d8b4714e616c414b84ff057a0ae41628b59185a22041b38ae90eda2a9c41785751a6235145e685611702337c5ea8b3519a62c141f7856d09460d746a685691ba62b842758cf50dcd01b600381eb0166002c4ed80ab030201441518089006201b40db84cb128d02ce2e684e6815700ac0058c1917c210f453981dd185a22e429a8c591696133c0f5801f00362d1c4ed82a3011210540038dbd016e00c45d9806d016602ac0dd82c105862d642888be7154e209c6a28d3115d2141c66f856119a62f540fc8947108627645e684a30ede1b3446886451ba2)) (q (ReplayFast.packedGroup 6 0x275c4ec8103075e0c04151804f0112085428d831709e61b642618183027e2bf41ed89dd0a7206d4090832d05da1e7c07d8623011e005c2ae860a8243275c4ee89df0306276436c82a3009e022410a851b027e040c1d78317076a023c4eb85a90306276464a8b5713be130c24a84a702421a1a053c21d042607ac0ee89dd000e3122050c9d70546013c04482150a360c5c4ec810309e61b640c183af0602056c09f8afd07b20f6c4ee8cc5011e011c05080a70a8214ec2ae82c50529056e4ec818305720aa424a82a08217275c4ec86d90306013c4d4825700d2277409f83d9060e05d41da810a827f27642168129886e03ce54980f2824714840db82c1114902de04489df09e60ebc1d3839504622eb2019c04f13ae022415180b7010600cc4eb891b13be0a8c4118089107601fc41c85b309860df409489df0986060c04482a3009e077415e807701220854072851d078e048c5068673094a1e92094c9dd000e04a44ee8007076a07fc48d8183009e022415184a7065a129430a8859042a0c5c624808f052a2a24160838d0d3e16d44f0814b069a19ac19e815c825304fc2dc815906da18642d987eb00aa07fc32a85b900320eec1f2806902b621ec65b8481106604a20adc3bb00e21ffc3c5881f02b60ec209fc5b313be130c5068619024502de10e821303ba04fc05b41598f821f0c43d878b13fa30fa094c7dd0cf9048e02a87ea8067275c48d804f13be0a8c411883b00fe20e42d984c306fa14141dc86650066173428e8175177622c44ee878b03ba26a403b8a0b0ce602441e38a0d009613cc1d789cf13f100ce33283b913ae246c261818301120a8c0278215042607ac0ee81e70ae22774339814b0cf619fc00389e102460224066804514b213cc01c89f10065048e53088591432178c17d878b115e23dc23e81230006012c19e83b1175e1602048c5310121048e4eb8089054613cc1d783a904ae056203fc91b010620ec41c8d6f009e208c4eb85611a8a33d44ef8c191a620df4008890b122224bc2d983ff17c22f341f88c59087a21fc0ef8b4b0a0e2f540948987135227746168007104e2ba466e83ef14b613740c383e513b224bc4eb80890546013c0f581e51892317410983a710f6109c212825704be01a459c878b145a09240e28a93024620a40c683d900fe150a0c3c04716b22e0459a8b050c9a061a094c083107620e41ff8c59009e306421e81df10fe2d2c28389d70b6627640818bcd1ade208c2b08d4519ea277c698837d031607ac0ee89dd185a001c00d882718920ebc54f839519be1e2c09a8dbd10b22bcc6f383b5027617b42b982e50251062e6a288230ac234c462c804f183210f40ef887f1696141c5ea80831ade275c67a89df0022011c6de8b59168e1dec5c08ccf0b2e33741f7857314b6374c27586430c9a32ec00d814d164e337c44c418993ae006c16341878c86060603784eb1ba504a663688ae8107275c4ef870101a2246c0c089d713be1c0448d890b01061a6434985048107275c4ef87011236242c04189d9020604a20c0c90b136a20e441d832b06622164557412993be10bc4eb841f107220ec20983ff16a6277400d83af09e60c046638c528107275c411842f01a20df420f804f01120a8c01089a907ca0ff404384ef13ba17340038657025207ac0cf8a0b0106157c0348b3907b214ec183853f05ee14a20bec2c10eba3252041c9d70106087404680690bd105d600385130cad05ce2b28dd300dd05a62fc8a8a802300444ed416592820e5a0b1c5ad1269057e3ff81270a8905762fc86c282b7246c25b8af082b3097c03489350bd215740f4843713be04ac38841518a3608640af83a8828b25b44f1401180222c8444989d913c61a643498504828335bc2b98d45105d04fe00389dc827320bc4f141378c36187c151812b17b22a2a096c7c706e222ba095c61f0c360a42094c9e3011e0df43ff411786fa0c92088c9df06020d7c2d2404785461aba008c0111046278a008c9e306fa224c4ec8bf517e607440eb841509f620e441d89d70b6613cc044891f047a132c094812b094a04444eb883b1126276441c85b3047a132c023837d123e13ec20a84f303061b045fa8bf303a2075c43d8425084e045c31189d3058a173409681ff0772199420e890107661534463801112fa0cb419983dd171900464ef80110bba0f74605412d9126276448f883b107216cc282861506861fac2dc886d0a9a015429b87c10876231c1b18bee825704444eb883b1126276441c85b3047a011c1be891f03062fd45f981d103ae04ac43d8425084e045c31182c5025a0b1411e84cb077204dc16289d70306282429785a90122150c5d089de826f2784647827b1786277a096c5050c2a0d0c3f585b910da2f1402a85370876164a095c9d706fa224c4ec891f011213ec20a84f3107620e42d98bf5075a1ffc3c588ab15e21aa433284b70f86141430a854d06c60f2c08f80550faa149a094c3ad07521ffc3c5851b0a3a0fd44e686a90cca12dc3e185050c2a15343f580550faa10644ef8123885a0f0a08bc4cb1126276448f883b107216cc5fa8bf303a2075c3c587bf0ba2214435386a90a0a22bc4aa83710ae215340a588bb176a278429785ce8223278c1be804713ae034438189dd000e208c20a84fb011213cc20f83a90b9a04446244047808e) (ReplayFast.packedGroup 6 0x20ec41c808906fa00cc0ff803f001200cc0ff800d001e208c30f87111072013c04482a306fa130c0388007036a1b742e6831702be084c0438271148e052c02f817b137901c601983b900120324339882f019a0e5c18381ff001a003c30f8711005220ec04482a3009e0df44ee82c703ba16b42ed897901222fe45058215062e154c1e3824b04a201c42618307073613cc1758017083a123c473884480e3314c57e878b00da04fa01fc189007e115c00381b5002e32aa036c66507e900ce006800f0012187c38880c9019a20bc41d8839009e0224151837d00ea003441782a3001e013c1be803303ba0af44d48a0b045e08b4114834913aa0f845234033801e002430f85050e2220ec41c80330512020c2828c2d00660a2400780090186187c5a4800d10461c442cf883b105e20e41be807100da2f84080406d8012030c5ac89e7009e306406385570b3e337c28c8c2d14e622e45a589a30a0a208c417883b10720df40364071800e0324066808900e207ac62485b30752005c2794071809e02241518a0b042a0c5c0a88071071a0e5c52e82ed073616cc00b810b075d01c6151804f1416001c19185b301420eec03884e30f16246c3e140838312246c2d98911002e1f5c2798c530f161f0a03ac9dd03ba0af44d485ad14160854125851d007e130c04880db072e0c1c2ed825116ee20bc183837d18a60d2c57e82ed027e072c290403f93ba0af4163891b08ae2b844ec801713c2102c279834a8067003c282883b107202bc1be8033001e0024061861f0e22223443685c913660a8c01c81130112039c5908007001a197c3de89d915361e9c3d087ff18a6001417682f50c6a22b2006c183030a05ac5fb89d8801320ec41c80890546003c1be8009001a00540f386e90d1e0c5c4ee888d000e06d40ff86190b92200c388817d08da061405740099072003c004883b123624bc4aa81eb0546208c1be803f00ea1e2c54b881f05ce1f5c3e987d90fee14144548869056e0a4c02382d880eb246c49782a3009e02240f582150a3a01d40f5838d14ba0e5c1da80510a261a0a03ac9e1191e1774557815b13b2157424a8623038a1a1a01fc91b001e00cc41d8839054606244a38b2108ae1f943eb82dd002e2a5c43684f30f1621ec62940358dba1b8403a4009905e20ec41c882301120a8c007837d1236028c0ee89dd000e3124059837d001e20e4417883b01460794339804f104600cc0ee89dd000e139c4b882a301123124109800f123624bc0538035058209cc16182c5111a002401f878b152e1f643fb87fd020a17644df83b106062074457403f898607744ee8007189224bc41c808906fa31ec5f289c1180a274c21383e70f9200fc50488590936014402289d904c2048a01ac37d1046003c41c883b123607744ee80071892029c49782a30522154c2ae84a1092a020c05b878b006a178c42c40b798121d4c01c875f062502ce0c4894708ae1f5c00b8a9709e630f2053c089054600ac36940a3923624bc02780890546282c10a83170166001c4ee82bd09aa0ffc48580890546277416382bd19d60394388889509e60d2c4ea822513e5020e1518089000e130c0c1887b13ca327c3e4805f037100fe00381830546278419184030106000c46780a3007d020e13083af005626fc33f84e8807f001c28785f9026d00d60c1882301120a8c027837d00a201146248be5042630141d780890546013c0c4805f0062130c0de40338066159c0c48863107620e420f800f128e1d9c48d80170ea613cc3c58c528067107c068837d107220ec38081cf06560cc442c8aaf1641003e417800e802f040c4ec400f93be00cc03f800f058e001c41189d7054602240f5805f03ba005c041802b18b229cc011801f0986060c41d88391ade013c69880350b9a084c0188bb304ba379c6de8cdf148e013c60c8c2d0ab6001c4ef84c3030615846a28cf500220b041618a8b0d9a2d642fc892113ce2d9406388b91696133c2838bd50ef62bcc5b883ef14b62f844ad882715d2226459386430afe03ac2d988910dae300a01ac033001e0b1c00381eb0cad00ce00782c713be013c4eb82a300fe060c0038089042a17340da80170986275c30c804f01120a8c05580b1036e015405d4017801e0b1c41189df005631640038a7300fe060c41d8839009e275c1518c1906fa27645e685c1134a337c61680c70ade22e428c8b4b0a0e00cc4eb82a3058e277c02789d9037e092401a80070986060c04481eb03ce126c02f83071892084c12a801713c2250c0dc82c5007d00ce18b8047036a2d640ff83cf104e2ba4036401784aa0224151804f17660b1c003805f14c22ae4297803f158d003e02789d701120a8c0538033179a26940278c19018e155c41189d700fe337c0c18083107235bc15185611a8a33d44ef8d3106fa0044007882313b2040c27986d913be130c0c1808906fa07940f38205093619cc1d48307072a02dc2128a4904ae01a40948246801f0c5c6de80170026003c1c6851913c23744050898713522774616808f1172011c5a58b590a0e2bcc1e78bd5104e1dec574813b07de296c5f0858f0c8a190a00bc9d70546013c04482150a360c5c4ec810309e6060c4ef810b075e005c15c824b03820aa412c82a113ba0924249848f000e00d417d83970b5205f43478c95013e1b6c364401793be)))) (q (q (ReplayFast.packedGroup 6 0x42c02783af09e605ec21d842d086e21b4549887b152a066c0908aed024a282c12582510b4e1a2a004c02d13be00a401689df13b6042c004804f13ae022448d80bf01760ffc590801502de08f44a682bd02720df404080751236042c09980530b9a31241078209011e22c458f88b713c1014e4ef812f0ce604c40b782af012a23bc0a3805280eb2a7428d851d198a2e2463883af09e61754180842d086e0e7c549887b037604840df814300e902f60448a3902c2109c1d4409580a2012c029c6f1072d005602789d701120abc4a6837d02aa02541f2824f0ff614cc2928531198a045c4e98213017a037408789e1126a169c213878b080a321454b88e7145d002605f80bb07fe0df408589d713b600b44ef89dd000e312448d823d011e05140578015077631741f2887b029e274c1c9878b0f8e205c1c1837313de1d5c3a18029063a00243668133080a0c5409683b0802b276c05f80bb07fe275c4ee8b2102de00b44ef894d0056001c1be82af01fe04cc097801513b6275c4ee802d13be253405f80bb07fe2c8407f80071892023c0578145047a246c09c837d011204a418083e105fe1e2c43687c7102e101421d8393070e0dcc20c83d913de014c04f8757062227740028125076217e404186c90fce0b8a00ac3af0096049c42483b50052051c00a806101ad051e4ef867301522832030c06102fa18b2093c14b061d03fe007802d805a246c64b834717e103e648580f9017e0ffa016c91b111a07344ec812702ba0df44eb871113b621a464784cb13c200b44f0816f01120abc4c781bf08da051c1de85f310a6190407f4147993e173404789dd0102051a0e6c1cd039e010407d41cf93ae183c4ed80270cce1ec449b892d039a1a5c0e88879039e2b044f787590e8507464eb860f13b6009c28741cf828a139c05d83890839073634b865e838f24cc3e840878852021c4f1407380e60e9206bc0c9002a0c9a009c01301ad070e16d8b90807b223401e407180e2276207ec0fd13ad06d600381b480f316a403c41bf8fc6275a0afc08902be278a069c1dd01a506f633789d6837308444ed41b3800e06d20cdc37d0335006e4eb801b13c506a60058a36834f002c4d441a5801617020d0c56f0af1066e3c588410759063643f81df1679062e41687a883132f840278916830f2f840278c190879002e00589d6801b00344f140098012278a0c2c82313c500ce01989e2801f003c4f1407f80fe278a015c02b13c505060a089e282ff208c4f1417582ea278a003c00713c505ee0bf89e282f309ec4f1416d83f2278a0b5c50513c5059e12389e282cb20ec4f1415d9046278a0adc34d13c5055629689e2827f0f744f1413d947e278a09bcc5b13c504a65f289e2824f306c4f14123862e278a090cb2313c5044e3ff89e28217208c4f14103905e278a07dc83913c503ce41789e281cb14f44f140db8a92278a065c51313c503164c589e2817f20e44f140bb9076278a05bc95513c502d636e89e28167208c4f140af92e2278a053c6e113c5028e0cc881f07020e244e788b702d902864ec87a1049102464eb854b008d021e4ee86db0eba186c41c8007107627746018cb7074218a459586270d922484131882503a624d2041c9dd0bf21f7c3644073935e01ca018c8311069009e013870313b9009e01889e303061ccc003841f10c607ac01389d909ce0e643c58925055a1efa018c9e30306001c027802713b21b6c05f82a301a20df441c883b083e02243f6846d154614f43408c490296278464f89af006212fc13a81b880eb0bb41cb40418a2e278a013c02713ae05e439981e503ce1e644f18b8713ba001c2b380d1129226dc160804106fa20e441d841f11fe1c04062843b13be27744f088e90d6613e42d583b08083009c4eb89e306fa208c0bc873303ca079c3cc856701a223fc218841f083602244f18b8713ba001c4a48c4913b60ea414f80cf07c629842d388c2804f276c4f189d70082277401380cf0196051c41c883b1911009e4118be706ea01044ee804f019e275c06582af01120ac420f82d3004e05bc4ef84c3085e0dfc041804b0b3a01d42e183070c6e2bf41ad813d02ce05543be408393be130c027854f03fa0f1c2e1873680eb08742d7812f09e618dc1cb80df075901c6157816f0b7e2e0a020c86300e2208c36d800706ea275c62480d1083e0224157816f010e01041d4878b024e1e9c426892708da1efa038c61b13ae208c20f80890db6001c15780d1107220ec43187ed08da28fc35687bf18921e2c02040658032007c010806480db172c4f0403f816a02b40db403592660832019c37d1046277400780db00ee01d44ee805f009e208c15181dd1416093441d88390112085428e824b0b5a060c007837d006a2774151870301b6005c01f887b00661bbc35e403589e600d44ee870301b620ec41c8089054601b43c5803316461af443d86ee806b01c40fb84250c46013c15189dd03ba036c5058089042a1e2c03689d9002e00d42ce82ed0b5100d64ee8077057a077404482a3006a326c12182ed02c901d628283b5072e01d45fc883b1072177203ac05f0546013c04481dd042a1474505824b0b5a060c00b80710b3a07dc176862280e303cc4ec405f83ba1574164843b01a500fe06d89dd01120a8c44a80338b5217745fc400d801e002430f8711105e) (q (ReplayFast.packedGroup 6 0x107c2138d6f19be0a0c3bd8cd307de00b452d878b0c46071434481531bce15cc6e98ae109d633d4323404b8e820052024c11303362bb2015c2ed0759008e6988cdd07de296c0b986430c9a2c142c1895d164d007e4ed81711642246c4eb82af10b20e5c2d483b70dd60ffc04f809101360a5c4ee82c1000e00141b7861703660c6c15b8ced0c720bd403e400593ba001c16282b90582027c00582af011217340a280af042e02dc54586270e36098c1748b730c2a18e431780e906f2223c60889348003007c00589d70012000442c8a850a3a0abc0918189030e276c0b88b21128e246c6de8c191a621e2c1cd88ab0332356417286a3089a31b400b81a307e2071443f8cdf09621d3c25982f90a5200840028265168e028c624800d17e21cf4679828918b21dc42ff8b4b10c6292c0a0401f803e088c10088b48003276c0b88b211236275c157837d0002007c3c582ed01be008c1dd81a713ba05b40d181c5038200ac2e6881f02ea04e446e807e8057006400582af0112084c524808d00d20ea40b38139126a076c1ea401f93b62c844eb82af06fa00a40118129164205c400f837d13ae0abc4ed80290046007400580890a36147402489dd03ba0874125802b0a72276c4a389d7055e02241be813902da1ad43c981a3101607140d686ba8057276c0b88b2113ae0abc1be8c4905ba04e40b6807f0056068a024c5cd13b605c459089d7055e0df40b68175034604e403f82b700571e9c38883ac8053002c4eb8089034e2774003802b18920b7409c807f0e2200a2015cc050425008e4ed80a10ece059200fc9db003e008c050816c80130ed406789db005600240b889d7019a13d44ee81b3185a31645ac813917c22c844a38d6f169206fc080887b17e205b41728bcd1b7a010666f8be113b6013c60c80a51a62334c1f785611a8a061c288887f0312133c4d18bd514b613741f48b810b9a224c48d837d13ae00b43c58785114e2a7c6f48b8b167e15cc5b48321160a374c23b857a805b0fbc2b08d451a622f5452d84dd19be205c4578c6d0ae601bc04c83fa8057033c4ed817113ae00b406789db009a275c06081390ac235140278c19030e251c2658171164235bc48d83b501120df469881b30b9a2fc40b6869b05ca0fc462c84f510fe17c41618b4b03be30b40d8882709e60e9c4f88cdf0f16268c40b8ab7164a2ba4669802a805b277415f80098c360022015c8af1b7a31b42b9402986fa13ba00dc1a50036277200ac015005a277c4eb870116421a6c34e8bf0802b276c004c0150012276434b8b20802b275c00489d90d2e00ac4ee80410b9a2474398823d0092015c0168009179235bc00a80f31a622f2c015800b058e05340258009001600b400a8bcb00560b1c4ee8585185e3064014814317c2269467a89df002201dc4ad8673104e087c1d7830119be045444c8b5917023092014c02b13ba00b44ef8053094e12a415180290fdd014e016800913b20054015804113be0b1c48e80890986014c09f82df0b720154506836d054605644f14053801227640168041002a00ac34b823d0a3a014a025cb270c86012c5f08d451b7a27742c28c19134a031c4e38c2f0ac2155c67a801112b6209c5cf8cdf099e141c5798bd516e21dec1f78a5b00d9015e6248391017602fc02b814b029203944f088b518061adc06280db15821d6414d405793ba0af40ee8ba50065014e0f589dd13be130c39c8183057a017c11f8c611996330c233857d0fe5012e016802b13be0b1c4ee84c314ee0c34025800913b200b40208697047a24742e688bd116204cc007404b889619c425284a1007a034a024c74d10f21bb2020c02b058e0054020802d001600ac4ee89df0112130c1d7804b00a61e2c02b8333094e0cb425485c30b1a072c0e4804910f621b421d82c90546058a024c04900b2022415180e680af00244ec891f005a277c506836d00b6015c3e3887b01dd014e01689df002a01041d7804b005627745e4808909860e8c43d8425084e21b41be843b13a60f8c02984c3094e12a41648c6280a728341b4805d0576060c278404180562774044802d13be0df40bd82ff087621b2015c02d0012276400a89df1792022426180070a060a8c0158183189200a403a805500a2012c1d7830118e6014c02084a5094e0cb41bd81e701ae0a6454f806102d606bc09a835480eb00b44ef800913b2005401480070a06312401582a30986247c03a802d13be130c00489d9179200ac34b80290016001c2818c4903060a8c0448333094a129c19688590fde086414c82b9058a02043ae8503000e02241bd80d7193e027c03080870d92052c33f8263143206dc0ab8934810319cc1dc808706fa327a03aca0d06da02a454b83af0f1604a2029c37d02520bfc5d1886c808319cc1dc8bf0802b00244ec891f003e006401689df1792022434b83e5002a277400385030546312405d80bf06fa27c44e9814f0f1617443df8bf1007204f401486ab01e2010403388328083278c4f085b31505005600489d901120a8c01689df02aa02fc05d800b002a17340ee80f6802b14cc4f0891f077633ac0f580a702b61b1c3354009805a277c4ed804f13ae042c1578089017602fc1be83ff001207ac28180b7026e01044ee85ad129a246c5908b2b181a13cc05e8015077605544b38533026625ec4f0401586fa) (ReplayFast.packedGroup 6 0x322c5a589a317aa1dec099837d002230b443d842516921c44436846913be33d444786f3006e01241838b130c860d7401e878b0c7e0bbc036852f0a460e2c057826f102900be00480fd01ce00bc278827102a220a2012c98117b2235414e818b0412080c32b82c511a602bc134878b080a044c4f28817025a207421289350762140417085f90a46248436489e10bb21c642de89fa8027275c6de801d1ade04e46a280b31a62158400a8c59001630645e689a5018e00043628b59079e077c6458b4b19be268c5ea877b0306004c4ec808906fa00446168019001221ec031861f16920374598886d16da277c67a843b08d218240248037004a012a031c9d713b204c40598001003213cc0978133002a060c009837d05462774003898117b223540c5820913a61e2c2028817025a28b440e83b1033a0eec0d587a105da281a025ca5b0c8601b2013c9d71b7a00746b781391a8a02cc6988561002a31640058c19179a269406380010d8a2d641e781df19162d2c66f89a317aa1dec4ec812f185a209c0c180130db202241be82a3002219cc4ef8a4b07de2d2452d80d903ea190c036857f1236125c00c8be107d2002400f8711084a2e4430f812b078a0a7416284d7140603aa00ec01d030a000200ec9d7003a277c01389da803b275c0598701000100664eb8019003a012a02ec1f50c85007e4eb8b050a8e007a02dc48901d5016611580ea80af314c4f14053942a278a027c3cd13c501364ef806318961daa025c9d90f4201c2024caf31832333c09d83ee808330b416a8cdf183225642c181c2806f306423781b91132177c326402d96b22c142a382d48057020c1d840298186024a011ccd30509005630d8014803f2e4c30089dc803727746178a1a800b3064404859d0f9d000600089d902d900064eb8d3100163064000803719be04e46a28561123636f400283e507c213cc5a38809003606944ef8cf3185a18ec395855b02e2374c33b89db17c2061c5ac88b90a2202943a788271346292c5ea83ef094615a407c851f06b900161be89d7000a107c0008039075a1e2c6048862801304c4279811318ee0eb2002c1390ac235140008cdf001630640088d311ade2c845f081870312012c62c8519000a06546de8bcd07e221fc5a589a317aa1dec00f8001000a06541f88bcd0272275c01b813109e604cc590804b02e235bc48d800b18320044044837d0012008c18384f30072008417683950756173443d86170c92273c1b68328804720240248dbd0ac23514698818913ae337c62c8519030e21fc5a589a317aa1dec5f089db128e246c01c808906fa21ec0708c0904f213d43c58cf5185a04241f483a715e616dc58285cd0cd215b430b83ef0c8631b452d806e801306244eb800119be2c840258c590a32061c0058c19000a06541f8887f1696268c5e68139006e04c42798dbd031e064c0978be113b605c46b7891b0ac2351401c8011001202241be8d3110b216a403c8b8d008e32545a383af16b2076415c8b81009216dc43d8425084e334c2ff87810ae611e46e8401f93be33cc525863b02120fbc2db8a5b113201ac0c0400593b604e42b08d4513ae000401b8039055e0df46de800d13be1cac6e980fb0312337c590804b18b214640c38be11ade002c60c80111a62277c679863b0e5e00144ed8b2112362d1c55b80290ffa31ba002c77112b60fac2b9400180120df44eb894702e2132c0008133026204bc05f801f000a08241018395004617c452240239b7a001409c85611a8a34c40c381dd185a00041018c43117206244eb8b2119be1d3c0258c591696268c5ea800b183205b41f8882715d2334c1f784a3179a2f840088b5917022cd4582856d06ba06043218d6f083e03442cd400586fa00240008133025e275c48d8947164205c405f801f0262276c2658089027202ec1ff800516a613d430f802313ae21ec388886d13be10ec4b583071905008e02487a709e60a3464c89e115c2277a002c1390ac235146988187001630640b683f110fe2c844eb837d1236251c0b88001017e02ec1ff8c591696077c0088bcd17c2276c0488b59170216dc3b68bd5026636f415789dd185a00b40058c19002205b45e68be113b62c844eb837d0012246c4a38171000202fc05d83ff01222d645c08c2d166a277409c85611a8a34c40c383f110fe31645a581df0b6e1db45ea8133025e007c09884cb1b7a0abc044809f000a187c0688d6f0ef600ac4eb80d11ade187c1608277004633d46798ce502ed00ae02089d701121cac38889e101ce019c58b83af09e600aa020c9df19ea31c466e84f307de296c024887b01ba2d2466f804116da185c5ca8c6d0ada0212002c09f13ba001c4ed8b2101760ffc04881711236275c1578297058200141b7861703660c6c15b8ced0c9e18e2016c02d00163064008816d179a2f845ac8b81166a04e42b08d451a62061c1f8887f1642275c1be80091236251c0b88001017e02ec1ff8c591696077c2db876d17aa04cc097801f0262276c2658dbd055e022430f80d11ade1dec0268d6f0c3e061c60c816d07e221fc5a581df0eda2f345f08b810272251c6de89d71a6221ec3888b4910da337c02089df0876334c30b830702ce31b403d404d80921e9c27981bd01ce00bc27882c104ee008c67a8cf3146a3394319402d852e0ae4162859b10f6))) (q (q (ReplayFast.packedGroup 6 0x40c181ff0b66300c02a803f0cbe277c30c85b9124a005c044837d0fb6007c0f281e710b219cc506892b06da0f940a7401f93ae002400e80bf017616cc32f89df041a132c0ff8c030d8e04cc30c85b9124a02cc0008183001602241be82a313ba001c0d4801f13ae007405d8009017e08341be85b9001602cc04489250fb60e0c0008183002a011c0ff86c70266186439882a313ba001c42e8879138227c43db839d0716101405b869106e22074015401f91b621b42e8833d0c5218ac3c586c31616248409381d50d09006600785b30cbd005e4eb80150166000406682a3002e0a4c15c82c1033e154c2ae800b0112277400383b5017e032c62481a9135e2fc400c801f0fee1ff419e8a8b0d9a17e4653401f93be130c1998051141a0db412f836a8033275c0048925002a02cc00080cd0546005c14982b90582067c2a9855d001602244ee8007076a02fc0658c490352060c1be8a970fb61e2c3c285bb13a62c2c469833d0f92010c25a8bda802f275c00489dd003a0ed40c4818717c2001c05d80b3001602fc0658c49036a03346de81390ac234c46a2801518b235bc1be8c19054600446168cdf124a146400b8203188622e45a589a317aa1dec00f89df149600846de801d1ade04e46a280b31a62158400a8c59001227745f8818919be14640c38c2d11722d2c4d18bd50ef62f8405d81b5015e199405f80cb0002060c0058c190022001c4ef8a4b0e5e1fdc3fe83ef12b6296c4138ae903ea190c036857f097e16cc01a875f097621246e989370762052c4488105077603ac00c8b4680431cbc1f78a9712b6296c45388271bd22ba40fa86430afe00d402d401793ae007400a8c59001227741da8bf10312337c28c818717c2199400380bb0166002c05f80cb189236f40008183011204e42b08d311a8a35bc60c82a3002230b4006800f042633cc31d872f0ee2256c5ea8c8b104e1dec5a58a4b07de296c00989e11ba612fc58680170fee1ff4451833d15d207d432188910b6612ec075884907622adc0a58018802f275c6de801d1ade02cc09c8d31001a005462c800913ba0ed40c3801117c2003c397895b19162d2c52583ef14b6004c6e98b0d1a8a15840c48cdf0a3218ec679877117aa1dec616800b1832209c4928007017e032c62481b5019a02241be82a3152e1f6c3c288a70b7637a4451801701d5007e4eb8001019a060c04484c3066601440228a57007e00e427989e513a61e2c3df401982d2318200bcae900ba2242009c009001e02ec05f8034801330b40058c1900122f340864009904e005462c8009154200245e6801713b204c44eb80b30002060c00a8c5900163064616810d104e2ba462182d10406011c5ac8b610ca100264eb8cdf0016276400b8131179a00740598d310272005462c8d6f18320044616801f13be33d444c80090c862c9c2b68583029a2c140148b3516b22f845c0400993ae0074059800b01122764000891b002e04e41be8013092a006400484250262129c6b78cdf1a62005462c8183179a00945a58cd3003e33d41f78a5b1b7a30b44d281a10a32268c2b080230ef6277c261855d0db23064008806d0afe2ab45ac80270042212c5f08b81166a00bc2cc80eb09ae0f145a48968805f15fc6e98119112201641e240218afe0074059800b179a005462c81391ade30640088c2d004209945a380eb09ae0f144ac8b05166a2f845c0402793be0c342f7804d005e2022012c9d7001630644d280c7185a21fc45c83cf18862d641018046803f275c00e8d6f027202cc6988001001636f400a8c59185a2f344d281a119be146460c80c7021a322c5a589a30ac2008c3bd8cd307de296c01282d110e6261c3b48183002e310c1018047111a009c5a489d902622d845ac801f07ee01b430285590c8500be5498478804f07d4321857f038e016a012c01d1ade02cc09c8cdf1a62005462c800b18322f344d280c7021a322c5a58cd307de296c6de8c2d034214644d1856100461dec0088be102122cd458286050ab2190c036857f004a007e4eb801d061a02cc04489d90002246c00b837d0026125400c8009084a21ec09884f30aba1b640c180bf13ba001c4468711196e186405a81751936051405789d30f16101451683c90ea60e1c0ce87f9047a2a4c34882e90a46180c313401793ae00746b780b3027234c400680010016005462c8c19179a2694063800f021a322c5a58a4b07de296c6de8d450ac211745ea877b0c76337c6798017002615744ec86d903060df400889dd000e30b448d849517c229d41898687055204242798039038a188c2db878b03ea30243e1864313e22d243fe857f0a36326c5928ab7100207ac07580470115004e4eb8dbd001630645e689a5018e0074059800113b204e42b08d311a8a005462c8d6f002230b43628b59079e322c4138b4b0026003422e8a4b17aa0fbc3bd8a5b169203640fa86430afe2f841f4801f004b2e441e284d702321664075401393ae009c66f81330166000400a86c513b21b640c1808906fa0a8c4ee80071236004c24684ad032200944eb89d9032202cc00084ad03261234248800b123604bc09886d9030602241be82a30b520bf401789d700162764098801d016600042488139025e16a417e884b0c3e123448d8dbd1ade35146988561002a316460c8bcd134a031c5ac83cf03be) (ReplayFast.packedGroup 6 0x2fc05d800713be276c15e88a10306017c00784c30aa633440998b770472318400889d9002e16a41dc80970f1e00644eb8003000e277c00a89db001e002400284c30c3e034408180cd01920df402f82a31142154c15e818316ee08e400889d9026610ec436891d10f600340cd88aa803305ec1d78a910776173448e86c712f5005e4eb8003002a002406680c9000a187c068810306fa001c4ef89db00be003c26182a31142154c15e818316ee08e400889d902660c1c57e843b10da21ec0068c2900ad00464eb800313b60af4151800b03ba16b45e8812f161e176a003c37d002a0014081800713ae000c15189db057a22840c1805f0986154c5bb8239069627ca003c9d70006002430f8015000a12ac388888d06fa032406682a313b622842a9800d036a17244d980130006275c0038323002a001400582a313b622842a984ab16b22f84288805f057a07742d685851832004462c8b49002e2ba42db82cb17022db408e8b611796046c65080b117a1005e00189d7002a00240688005095636f46b781030ac202cc6988d4518b2002c60c8b5913ce031c5f0851108ba2f543bd887f169633cc66e83ef14b601b40fa8642802714cc4eb8003002a002c15189db1142154c02f8183057a02240ee8a6112c613f411987c9015600ec02b83af023e04d4568400d93ae000c4ed8183057a0a8c00581dd0b5a02242e6815f022601940d483df049608a46508a468013000c4eb8015000a0a8c35e89da800b2a9c000400393b6275c0048925002e02cc0008183002a02fc1be82a313ba001c00c80cb17e231241dc800d0006035443e8397072a001400f8022800b060c24e8bec8007275c006800913ba00645f88007016602fc065800b1892005c00080890546000c05680b9135e079c0118a6102f22862001c9d7016600244ee801917e22d640068007017e032c624892506fa00944eb8dbd003a35bc09c8d45016634c42b0801518b2337c00489dd0032062428c818717c22d642888c8b1696268c5ea877b036a02bc00380bf0196002c6248017011200041be8c19002230b45a4810119a60fbc52d8027017e02ec004800309960832001c02913ae02cc4ee801917c22d645a48007017e032c624837d072a212c303802113c2275c00e80b30002112461680110016306459a813906fa277400380bf0032032c62483951ade005462c8009030e2f845ac851119162d2c66f8d311692040466983ef14b636f46a28561031214644d18bd50ef600340da80af124a060c1518dd300060cb452e878b09c2004c321856d160a00b400282d110e6065c6388bbd104200c413b87968053275c005800d040600645f883b913ba001c05980bf019631240048925002e00040c1808906fa0a8c2d4817d072e01cc027887b013e1b24188872309c618344674027988606a442c83951096181c59a8021160a27846e980030ada2974321878b002500964ef8cf500462d240128203004e212c1ca81290052275c00c8bf10772277400380b3017e032c0058c49002e00040c18089002a0df415185a9192a05f41cb8b8d00e60b1415c804f0aa610945db809f00c230d433f84a1143100a63c58404804f00746b780b3027230b40058c19001227745f88be10a22209c698801518b2337c0c38c8b16962bcc09d83ef14b600042618dbd1a8a15840c4851913462f543bd80bb017e032c0c180110c0e2cd401b86430afe16cc0bc8571023200bc0a583c5061e0102012c9d7003a04e41be80b313ba001c05f80cb0016312400b8089035221641ca884b188635bc6168c1900122fc45f08511104e34c400a8c5919be061c6458b4b15e604ec1f78a5b1b7a35142b081890a32268c5ea877b0022181c59a8037160a190c2bf8179097604645c7840c804705e44f04021801202ec05f803480272c344468925017602fc448820d01d624dc3f48753080e21844d940039b7a374c5868c2d0022002c60c8b3519be00740598d31002a316409c8d6f19e607d4001400d93ae007400a8c5919be00244ee8019031214640c38be1000e02cc05f80cb001631240da8925002e36f404481390ac200046988d451ade0df460c82a3002230b4006800f0026014c1098cf30c761cbc4f08dd303ce21645a4877112b612fc530839506162f5464585a110961dec5a58a4b07de296c586801f16b2040430381f5166a000e321802f1122136c00180eb013a0f1200fc9d7000212fc0c18089002a0a8c06182c310fa041c2ae855301da03c4215803918fa274a00cc009017602fc00c89d7016600040c18015003e0824010804716b100864eb801d1ade02cc09c8c2d001630640048be10a22209c69880bf017616cc32f8cf5002a316466f818719162d2c579813b07de296c6de8d450ac206345ea877b041a132c000818303fe300c02a803f026600442e683f5041e185c6218c6d15d22c3444c802110f61edc0cd8b491a160f84593884b0c86181c26d8b35081d0086004801d017e02ec2d9865f19ea337c00a8c59185a002c60c8827041e310c57488990266173430b8d6f016604e469889df030e322c5a58af302760fbc52d8dbd1a8a15840c68bd50ef608342658001030607fc6018055007e18642dc89dd000e21b43e2843b0c5218ac18d8b8f09022c9c1dd864306da01b41868bee803f275c004801d017602fc10684cb0166)) (q (ReplayFast.packedGroup 3 0x40c00d8d450eda1584004800313ae005400089db03ba2bdc15186bd0c3e0af445085530aba060c002808909862ddc00380f510da0df4019887b075a044c09983a9041e09140a1863f0b5100264ef8cf30aee19b43888b850ef634c407183ef14b600244eb8003002a0a8c4ed86bd01920334009400980da07d4321400793ae000c00a8001111a10ec4ed82a30d7a130c450855d0aa60af40c18b77000a0b1c25084a713a2246c00382fd02221e7c2d4814309ed001e00189d70016077415183af16022a443fd81330b9a03740cd88aa800300040bf400593ae000c00a80050012040c06480cd001602240ee82a306fa) (ReplayFast.packedGroup 1 0x4eb8003002a002c2c28c1903ba0a8c62c8005185e156c4ed8be1030e271c5a584cf000212ac35e8af716b2187c6b78dbd0a22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240808240000004000900000000004001000a010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240808240000004000900000000004001000a010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240808240000004000900000000004001000a010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 85, 87, 100, 114, 156, 159, 174, 202, 205, 211, 219, 226, 229, 235, 250] 0x40008240808240000004000900000000004001000a010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
