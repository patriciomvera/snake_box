import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x115195) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0xe618c29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x6604c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c718c7)) (.fork (leaf 0x17626c4581b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d459893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc48831) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x10f1ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452895) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda19426845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da344668c5)) (.fork (leaf 0xde1b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1131a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x1762bc5582b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d42a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac3284d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1541a815)) (.fork (leaf 0x1101b9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a473869)) (.fork (leaf 0x16629451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c48851)) (.fork (leaf 0xee1d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a859)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59833) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b45588b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba35469895)) (.fork (leaf 0xea1cc2a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b454831) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc54831) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3446684d)) (.fork (leaf 0xd618c2582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x10a163) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c658c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x114a27)) (.fork (leaf 0x1722c454889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220430841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x87)) (.fork (leaf 0x1722dc53897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439833) (leaf 0x124818))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1141bd) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 29 1 3 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4b88f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e2b45588b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235469895)) (.fork (leaf 0xea1cc32835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3646b857)) (.fork (leaf 0x104a07) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea2e45a895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea19422825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2cc52895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1161ab) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc35863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4581b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba16c2a853)) (.fork (leaf 0x10e1bd) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc51833) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21d432855) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2344580d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x17a2d452835) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c457831) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219431825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22e454889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4888f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x20238440861)) (.fork (leaf 0x1171bd) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 29 1 5 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xea19431845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762cc5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xe619431843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1181ed)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45282d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc56831) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x1161a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee19c2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11518d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5)) (.fork (leaf 0x16a2944a835) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5582f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d439835) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f460881)) (.fork (leaf 0x17a2d452895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b45288d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c457891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2e45a895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x10c163) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x4f01e)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161bd) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12581a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x1ca29451825) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xca18c22825) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762b4558a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10e1dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762cc5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622b45582d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a473869)) (.fork (leaf 0x1662ac51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x17e2e45b897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x10f1bd) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc56891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1b435863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca33462845)) (.fork (leaf 0xd219422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762bc5588b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d432835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba1540e815)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15629451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467851)) (.fork (leaf 0xee1d439863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10d1d3)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2e45a835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2b45582d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba15426845)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a31461845)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b42682d) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xea1941a825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd965fc83d286c71e2461d878086c3070411d435f822605d413d435d8dfa30b437f435b91b623745ca4355965a2abc3bf874f0e960cb4136885d14ad0d4e0f0827a843b383410e8e0e86a3233462588ca869f212c5858a18868b08f45bf423984722dfa1a1c74706832cb43bf433f923209b2174c28b0ac5090e1218b7e85c30ba4170433d965e1dfa19dc2810e7e1a0433d40c1849a019406043398d4a09b219bcb7f049a070411f433596fa1a8c37e433380122d1c5558b2716c10cc64678c4711a50cbe57c8c5515e90cb64fe89ff04d90c9646f88d904f50c8e5c085af11be229218ec97306390c861f483d3063f0d541ab8262863b25dc13d42e185c2098a18dc6a313fe19ea18bcb7d0e0e30a43804315909229a450d431386a20d3c1314311a016406a150c2a11ce10c3e1508e6e861b0a84736430b854239aa147c28f1b0d0c261478d84860f0a3c6c14305851e360217fc28f1afd0a5e14b8d7885fb0a5c6bb42fb852e35d217cc2971ae50bb614b8d7085330a646ad42eb8532356216cc2991aad0b5e14c8d5485ab0a646a942d3855a340a168c2ad1a010b3e1568cfe859b0ab467e42cb853e3382152c2a519a10b261528cce854f0a9c66142b3854e330214dccb305660a6c65242c785663282162cb750d1d0b0e5ba85b0857f18dc5a687e0857b0d2c13142b98cc619945ca42af908e29a450e42a9908e29a443c42a39d06218c74242a19cca0004733429d932e0fbc1eb417d82fa2df214ccd4f0502354214bcd6d0d5235ba148cd5d177a357a147cd7b050a35f2005c00b1a5634ea005c2b9052e0ab468282ab19ee0aa467382a519ae0a8c1488299053a0a84147800b2032405c633400b801631d2147c28f19050a861508c8c853b0a7464d4299853232aa148c29119750a8e1518cc8852f0ab4155829f054a0a9c68b8d191a12340c6798cf519d6338c6688cc3055e0a6c14b8ca3194a327c64980ab19210abe65982af195d0ae668d8d2885670acc647827d19210ace14b8c92855f19245bd42ad99f20a0c67d42ab853e0aa4672429f85560ab414f829b052e32d465b8caf1946329464f8c9301263242156c2a719890aae1528cd285530aa415382a3198d0aa61528cd4854f32f40018cbe854b332c13f8ccc85470a4414f8cb885230a641488ca885330a7414c8c98853b0a8414e8c8a85430a841519017202a3192151c00b18e50a861478c80853f0a4414d8ca685230a641488c9685330a7414c8c88853b0a7414f90152026318a14fc00b18e10a761478c7e85370a4414b8c9485230a641488c8685330a6414d90132022318214dc00b18dd0a661478c7c852f0a4464282970532403c8068c5c8533002c6354297851e31e2148c291052e40448078c5e852f002c636429198f60a3e5bb8c7680172dcc634400980123034005428d8012302c005428b8012302400542898012301c005428780122ff4005400780122f740054005800a2e940034285800a2e8c0034283800a2e840034003800a2e7c003400180022e74001428180022e6c001427f80022e64001427d80022e5c001427b96f22dd45c8427996ee2dcc5c7426d96ea2de45c6426396e62ddc5c5425d80162dac004425580162da4004424780162d9c004423780162d94004423580162d8c004423196b2002a111cb57001508865aa800a84232cf4005420f9676002a106cb390015082e562800a84132b0c00542079582002a101cabf001507fe55e800a83e327ac00541ef93ce002a0f6c9e5001507ae43b800683d321d400341e790e6001a0f1c871000d0786437800683bf21ac00341dd90d2001a0edc867000d0766432800683af20bc00141cd904e000a0ccc8210015065e40f800a832b207400541939036002a0c3c8190015061635e800683031aec003417f8d72001a0bdc6b7000d05d635a800682e71acc00341718d62001a0a8c6af000d053e3568006829b1aac003414b8ce6000a0a3c66f000504d63368002824318a400341158c4e001a089c625000d04463118006821f1884003410d8c3e001a085c61d000d042630d8006820f186400341058c2e001a07dc5eb000503de2f4800281e3179c00140e58bc6000a071c5e10005037e2ee800681bb176c00340db8bb2001a06cc5d7000d035e2ea8006819f174c00340cb8ba2001a064c5cf000d031e2e680068177172c00340b78b46000a05ac59b000502c62cc8002815b165c00140ab8b2a000a049c5930005024600385910009023e003858f00090236003858d0009022e003858b0009022600385890009021e00385870009021600185850001020e0018583000102060018581000101fe001857f000101ee001857d000101de001857b000101d62b6800880e313b4004406f85a20012036c2cf000901a6165800480cf0a2c0004063850e000202dc27d0011016613d800880af09e4004405582220012029c10b000901460838004809f0414002404d81b20002025c0d7000101260438004808f0214002404580b20002021c055000101060288000807b012c002403980920012018c0450009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20540048ab513be2d821d2c3a516f50e164ff838486d30da45bf45c98e022df22dbc007104916c63818b7c8b4f1c145be45a5800220d2145c28b167d15a60028878851b0a342b445a38fb62dfa2d0c7d716fd167e4a88b8286672754199429380020a4a2cec9531705166e00185de8b3322a45c04597914e2e022cac28101c1164e14286be8b2309fc02e430186022e02012c27d0049060e0c18b7c822f0a1408b44a389462e1a24ec49d170d127e24f8b868b1f0a0433d430386062e022c6c4a5170d162e44f8b808b1322845c04587851a2d722c2c8a51701160e0048b608b031f745bf457f847e2dfa120c24116fd15f632a8b7a8af709fc2f945798cb22dea2bbc64f16f515d632b8b7a8ae719445bd45718fbe2dfa2b7c65316f50b663ea8b7e859f00242b942a785b20b3c6a38d1b1a5634c468f82a7013f341c04f8d08859f34ac167456d96fe1f5c61887da8ad72cb43a384648acf0fbc4da83d48ac72d341e845619b7a1c4c6df455f883e098a2aec27d10fe17142d2455b92fe261c5ca455989462e1a27dc4fb19610b3e1678d34881b10347ef4557881a3f72275c4eb19b913962728cec8a8f049409682bc8a872e0c42589c3129d150637f8b7c8a7b228c5c0453b97060fa41f78b811096255a193ced7064e3b6229cce0d0f2a383a29bcb8709662ac420984a28a673c8c4bc8f248a6338343cd8e0e8a5b00dc453406d97020c0403683028a571c840d4852984f6001413c45279c9610b472445239c3638345ec8e0e8a3f3b5c4708ed88a3326045ca4513873e01f43bf451187a22edc1ed450f901a1f52286c6370fa9142e2e48b7a8a13134c24d44d7864a135c13d449b89462fac24d450792ea25c45ca450196fe04a4125824089ff184c19e442d90262dea0eacb7f049e0f320e9c1d503a6098a168c6130c9d0b2e5be86a708450ab609483cc855703d4216429f81ea09640aa42998d061a1c12c802902a90a5e5c080cf01ba227a148c27d0b490a3e34f878f0f05029e484890504d9002e14884ff051e0a5c1528d6b05320b44165800b053e0aac1568d4b1a9a346c2808d071a7a029c66c450199c233d42808d091a7e33ac3218b7a8a03340c6788d011a2a34946958d3685970b2c6888d1b1a450b4668d82d11a4a34e40058d4c89ff04bc6ca42919b4e369427f82911b2d13fe1528d6705fa0c24175c12f1b250a9617584ff059e34e415282d11a4d13fe6a482cf1a5634d2167c2a51a36348a153c29b1a190a9614d82cb1a250a6e16784ff0a020a9415384fb053514062758cde89ff139467744fb96f632b42e48cae89f3395c0038e5889eb3a440028e9289e73a7c2798e9f05ce3a82279cb8111023a82278cb7b1e9e27847a844ef89de3ec454a8fae89df2e047d784c71f6113b67fd828d1ff90b4e801800920090b461658d1505a613941558cf285970b4427684eb059513b62728cf089d733640398cda825f36246c5812f170d13a635388070f0d139e706822f1c1d1396674839f19d5138e7688ee51dce3b5c76c8ecb17e23b0a26fc6a7100e0d0a26ec27b050609e226bc845115113564e089bf172913163c8878f064912d64768b948943232c46a85bd091609ec4728b94891b16f413d448b91c623a413d4489909228840ef81e91199121e5bd86070ca2044c3c244839f26120c7ca448196fa1c040a780df04f511fe50e8c43143d11f65bd810b022a194223cc94d1705053e5be8423029e1c0223ac32b065209e2235cb7d10221a8421144699e463c944c48b8288cf06a40a9446595e2314457c42bd868e0af2034c39100d20e5a231c1290976055a095c12b0d962dfa230cb7d029a05cc37f41b9836e06e4131445f895612dc5c9445d970e12ec092849c88b3047c22bc0ed0312056a22ac21501da07f2229c1b900b9113e04a809904c51136219843104c5110e25684b9172511064f08b7a887f2e0c42589b5120e2c2c21e410796f6194c083864e847708ec1228bdb0fc110f64a78b8288733e4c5368f94886b26144c5827a885b07dc5d681fa88471bf45be4421970e128c5f7849c86ef15341bb441793f6127210fce0d043e383a208c05104f10cfe48d833e881f220c136440d9fb23f6c5898b8288131e743cb8b94880f2dfc40487470fb510163d08b9487ff29bc5398b9487f3370c6ec421b9c1a086c70743f78d820cd21a0c69f06810fd63038784878f1a941e343f3982619621f8cb7f0d861f7a1f3c95717050f964308aaf06a10f8e5c3842707c3134c1d343d9902218343a7836a879b08ec5bf43c9965a1a7c3bf87870c1a06141e3cb2d065a0efe52d8c4714bd0ef636383b98d0619ea1d7cb8709362ffc24f43a789362e1a1d2c105021a1952144cfc305123f121d1cbd504750e8657a8c3d15f50d563538354873f18545bd439d9df63c3a1c9cf5b050e3d721c5cfe507150e3e4eb838d86920f421b9c3731fdd0e2e1b98fec8713299c5328b94870b1b04351833a87072c9c58f8b94847b2dfc11e8bd104710e065be847308da060a1bfcb49164e203c5b0437d94b2316c52e4353822209ec5c0835303ce227a1bdc7390cf50d4e088835286f32adc24d4377837614521bacb811142312c44f43739fd20a2c7f543718d4e295a1b7c81106d50db63a9875104d90dae59686a70efd0da63ec8c3d0fbd0d9e3a7874b04d9) (ReplayFast.packedGroup 6 0x1d9635c86d68ec72e0c58e85428ebb22544478a208eb7025c04d82628eb32ac424f475790a22e0a3aacab109b6232a180cb81097600d4180474d84da1c14148472f83a2073c336472d8f0e1e1434d860706491cae34f87868e530e7c2bb432983120ca2393c15717760572331c39f0aed0f8608f83e081ab0c943ce866281a703540698b928e4b1b4409482d88e2f0b6461785a28e23071c0e2866c8e0f2df455782ca8e0b1b3c366826c8e071acc5be87018da2127237fc12504c51bf65be8aa90e22172237dc803101e0e2237bc1070ade037435c46f584de09120edc8cb119e076c24046f38d921b1c13646ef8b560a42347c0970d1d0fde1a5809707ed1bb607381190b2919565c185f9163a195236fc109022615f236ecb1d1096286a1dcc6c7077119565c1884b0ca91b6613d832510ae235236bca21143e211c345827a83c7287c0f18a188dab27c44f9826c8da720f42d244d789ae2e02258c4b10d651b2e30387910d7f1e2461587848bbb27c42ee4677813a19da2aac54d0aaa2bc235ec24d013a06d412246bb84c606e407046b994d229ac13d46b78c06175a35ac9f5084e2c345794033831a00cc2e6402b85c6026c01545dd90821772359c49d179216322afc41d0abd1ac640187e506d11abe014809b023a0092356c2c105251aae077815a8d2320243f0468f84b2019405e4267849e099c2d1468781fa165233ec4c301e619ee0a98bc302a919e60c4818d04f119de137824f0236091233ac4250a4a0dda1fbc07d00ca0fda339c25901ce0552015c02b02720092338c62d0af519be4e18b828cdb0bd417b82628ccb27dc4fc826c8cc70d6c3cb83248cb727dc32cc85b0b49195e7978f171dfe3c1a32acb83136a10f2185cf6b1e8e0c2a329cf271e6d19467818f188c9f3c0c78a464d9dba3bca322ceb31d8d0bee7598ecc859b0b3417d46439c2638a22d9ce131c5d15961958dfc8a5737a46fe45279bd2380a176c2ed1bb104be0978db489f7366c6da44f9825e36ba27acd9b1b5d13ce27785271c5513be26e84fb1c29137619584f91bfd0cae19584f51bd50cae17684f31bb50bfe000885d11aa224441a42ed85aa0bfc6e242d5825e0bb46d8412f85aa04bc6ce43298656239c478832909b913b638c81a10a5510365bf86cf101a18c43ea437b8d9a27cc14086a30d0a0dea1e3c08100f60f1a1dec28113f21d441de440b902e1ff2163c9e30b650ade20582b6835f15940d7429b853634c416384ef1a890b5614d82d509da34ca144c2890819179614485e48bc317842f246419f223e8231ecf8f1f4118ae7c88f9e8c533e3c7cf46279ee23e0a312cf711f01188e79f830e8c433c84799461f9e3e3cca30ecf211e61186e78f8f308c333bec78846179da63ba230aced51dd118067698eea8bff3b5477545fd85463afa150ce35054117de71b82a08be7382c70f45f19c12387a2f7ce0b1c4117b66f08df48bd7378c6fb400b801637422f4c00b1b9d0a6e2f4829b1a1d17a66858d2085a73fcc16943099fe20b4a17ecff31fed0bae7f88ff6854b0a946dc42c9854a36da005c2a5001636ea153c2c91b3d0a962f482eb06120bf415382a51ad117a61648da28bcf0b246d042d39fea0b4a1b9cfe706e510367eb840c8bcb3f5420645579fa6155a2f1cfd10aad0a267d682888bc33eac14444eb9f5213aa278cfa709d513967d284e4861f3d34187430d9e960c321c9cf49072613c47aa439387263d82151ce8105450c1e73f8306860b39f418242fb9cf20bea150ce4705410be672282f885af390c16b42cd9c7e0b32293ce1109f737ec27ccde709eb375c279cdc105ff36b4176c12f1b310b566a182c6825f13bc09782ff05da35846a082d4825f04bc6c644ef9a5e13b66858d1c8567327c1594311993a0aca169c31105a613b480042d385a64022188c31109de13b47ff44ef85a6401a144c2891f8213bc7db428985123f2a275c4eb1f7e13bc7da44eb85123f22272c4e51f7a13bc7d944e585123f1a187c30f09e23d62187c3931ec90c3618684f11ead0c361c98f6286170c2c2788f5286170e4c7af42a386160c341518e8e861b13d474e430b89e63aaa183c30706160a8c746430b89ea3a6a183c4f31d510c16182830705463a2a183c4f51d310c162798ea685f70bec18282a31d110c1627a8e9685f713cc75242a185420bec2938e5485f713e473142f9861e0be42938e5285f313e473042d7861a0b5c2938e5085af13e472f42cd86160b342938e4e859b13e472e42c985920c1c1538d6505f50b260978d90858f0b1c18282f905ae358a163c12f1b1d0ace16684e509d60b2415982c709f5177e7dc8ab11f7514664fc86850e7e163a25acf4507d63d0a250c9e116f5122e3c687910f261e3c250885704f616f4467848b09690386140813301fa0382234cf231e4a11a428c45dd8002221c42e88348bb72dfc09481d48bb32e0c585853a8baf09fc2fb85f280bb09fc032805c8a1b2dfc406850c888311044c783d68bab0a0420c80e901c1174e5bf8b4d0a1917465c085ad10fe229a1dcc2810771114e13f807d00b90fde13f8452850f0a1c4bf89ec82630a0409880ff01c10e3e1fb8b7c86ff27841c7400980120dfa154c00505510c6e140831a8937126c5c345cf872e2f9c1cc423f96fe0f345e3823e8b9b055c5dc81588b97))) (q (ReplayFast.packedGroup 6 0x2e4a362c6c50ab9057e073815e92af093c0ab41a7876a0ba20d1c1a3034e2e4a4aac93b1ef91fae3f387eb129f04944a3463f96fe18fc03f8077129e2dfa4a9c8090efd25465308c2914b520fe58589ef1299175e5c1883f0bad251e25d8946929f1f9c37985a0929b286c6118a2092971d1c5968afc9293000c1d88278928f00d40aa4945961a2bf24a1c25903e925067618ee11dc6147c7578644900b166406c81e704f5012605e8049017d1c365bf809d114d06a65be88050e1906866de8dbf034206a413c405382aa014c0ab490f96f615bc60c857491af171c2b748ab824e055243bcd2b053520ce29288768ddf18c436485c30ddd1fe65be8aaf066a22ac1a847e5850a09ea2efc5df1f1a190448787e4896b177c25a88d71dce3be477087f88c47177c3f245e7896a188a185c8d7096a0c2a272c5df09c90e4e25a839289df20cc2f342cd90620b32182c83106090ace41982b309de38ba183c831060d17f641885fc859320cc16442a790660a9a097c2b3106604ba152c8330549159641982b30ac9137641982b309b913e6159883309f113ce41982b309e524fe159883309de38a2176c83305660bb216ac83305660b5214dc83305660a6a195c83305660cac70145ed801617b22f5c00b0bd517862ef85e08513177c14445e58bbe1792275c5df09d513c62ef84f08c4f235c313462591ae1892186c4b506190c3e25a8f41061d24f646b8f6c9277235c7b7493982021652018c1550062056a287c50f16fd24ce0948b86926304f409f8262925f10041e8492d84f61ae442b8a5c9257093c0948154924f2ac41d344e190ba13822cec59f187e1672491c90b121a09b2448cb2d05cb2c2c448406f85ca01bc13c467d806a096433e491f970e136c09c83a68767171c55788ca875738341168e0e85cb0eac1d98b9285bf0b7c1728262923b2dfc126823e922f2cb4353878692271ae44f783be8fab2dfc3a38b7f080e202461787d4922327bc35c8a1e921f10e47cd4903909209ea47cc4bb025223de24e8c03093d23d612c80bc91e727444d748ef80e610f2061c0bf175a030a10bc06b042e07f2261c0f3006a130c0af48ed864e3b2c7568eb691d71e04619877e91d3128422083db012e19b2437c8090e8a21ba105c87b10fe09b20ffc1ff0416297a472c09d049a08fa471c2e311c30fa41b2c36507a917a658588411431002e41985e9001621ac6d4400b8592002a46bcf6713ea3da2419cd5d01ea357a418c831170512d625a88331701234e317860d0af5231e2b08d96917f00a4259803b81e60552013c03b004e0092355c1890d55121e1fe83dc86732dec30384870efe170c19c48a99152297a055c0e5015609b2319c62f0c6609b245ec0290049032606480db0ae522e605580930aed22d62be80c70aed1b5e5c0827b0dae211c0f485988f63181c3d848b18802128419288290db122be26984a6915b00b4012435d86ba2df2455c85d04d905460a8854080bf01e402f48a983be295a28bc53f0a2e1452449cb8716fe027444985da8cbf197c32e8b949127224c5c18b0a914f2dfc1278129068922965c38129114712cc24e48a185de227e20085109133215c154482797020c9441347f99dee3c3478d87f891272dfc0e08b2d112327bc57a4883965a2072412c8250b3121e655888ce90ef152c28a487589522e4a11ccb7f04de08e2439c109022615ca385c70b04f51c3638685c890e304340828572898b38343cf8e0e87eb0c9426283f490df18343bf429b9a360a6a104c20917290c4617282df10790ace1888037056521b675b8eca90d736f40c88dbe90d33c8c1db8f2490cf09e433c802f0e4d21965be869d14be06042d3485f8f4609ea42dc2eb061120ae5be82cb0d4e20aa42acdbd0e4236fa429cde51bd921465be869b0b4e05fc3c4484f96fa1a6c3c3817f0b4d21362928514908738343d18e0e850f0d6c14344359e4610d4792483f821604142ce483b8f0a05443bf411187ce044421e44e1907616920e5c4e116f907260e481cb04c520f60de81bf04c520e65c0884b152a036241bc8cf188a23421bcc3790a8120d66de87191b7d20ce7a1866f1e8920c673988511ce920be0908784905b212c511482b8192169a414c4a1066216f45bd47f98c42195c3118f3b0c4a0c343fc480f8f1a203a413c27b09ae2114412cc0f0b2d208e25088cf1043171c5bd481f8d1629ac50b481d8f1e1caa40dc5f904d9206669f8d3d019a034413c48178b1e09b2409c27b063a21544b7480f8f262e52405cf1b1e59017e02f859090033cb479d4239826e08e201fc03f0d5d1ffe06780bb0ae51ff6192827b10aa23523fdc68504d91fe63148f6f0fca3df43fbcf8b1f351fd609b8b7c8fcb178427883730bc60bac1c583088fbf032c06e85728fbb00dc1ba47db8f2209ea3ecc27317251f5e1eb8bed07a51f1636086c504d91ef66f68e008d671acc5c347b78a7a30fc2c2476f970e134c3b743e58b8e0f923d8c7910f091ebe2fd89588f5b16ac13647ab96f6276c5bd86130b8e15da3d4ca1902f628823d3c5a905211e8634d878f0f0d06160c281710f0d1e762bc8c1b0add1e6e42580d98b1203642cc4797970e04a43cacb87096610823b8cb8310962c7421e476f970e04dc1d3476b8b76172406d856e8ed31a9c3098b350efd1d9e44988991441) (q (ReplayFast.packedGroup 6 0x2c9e0038b92964b38646f2852a96472c2c5c14b218d0a271a58dc5c7020e076a112c225172516d62da87a68b6716cc16b4451961e11444258a2096332dec4eb88d6962f18344434b15820e2a12553c84b154d2c4e48389b29613194c7614b059fc22cdc7f145eb9606377c2f546879c0e148a114c22d045209e2074c0e90d0d2c0e6e981c31ba91d265c384bb0d65070e0e1874916fd2c0604e83e907a52bfe250851095f719bc5c0495192a22dea578c54d0e752b4e2af849c92a3171c4a8488992aa3e2a443c887111209b2566ca6914411bfe09686fe9597190c1664ac994d22532563c85711a12b161cc8bb307352b0e12c821692a312842008aaf10ae25440f488cc958303d450d4abf9a7e34f4335866917292af625e849e95772e1c20d84b0957303ac0704877813e21da52dcdef1c02296a55bc98d1d9d2ad6131807d07211cee20d834910991ce639c873b04d92ab65c18479189e167a554cb8307aa0f444e1834d07cd1e5e5c3841b0f2d2a9e5c189b507cd2a9625d849e9543034c2b746f5826e1bd254fc0f501e6286254dc3df07a92a460968125063d1da64088768951b2dfc1258b7f03820ab2455c02911551f961d889850fc9279e01b80350b2d11d676b84751db120c616b8e171c59175607a8154848306d412042f98e321502080c1010ba90b5e41882d6854320c42f78e070542386c2fe8e310c2e0be41ce898d0c363b3c2f38ee50c523be44f38622859b20c41664a8b90620be22fbc8310bed2a1e41882a090f313b42a047e58fca09e21cbc4d110f101461cb83950942218c46a404f80a2013c0ad46419f0a0c1c7c586410c4610e47cd46958d2a163c0b98708950b275c0ed4a7b8d42146223dc10308f5011e1cd8047072129e612586f494ef0bbc53ac4db075d29ce2998f1290a7386c291853910a529c629285490692070428a4a6f970e12ec094849c90a3214460e884e829f2df42e3880d029d298e76b88f11db1296e10d8e1694b32e1c25d87028f571eac4088b7a94a314841464a4f9112171446544bd897a2a545c04a4b94ae315c52c485b90623e142938e171c5a0b5c75b8ecb1dc23bdc7838f171e520e4c1838f8b0c8214ac32182cd0c8a1934327830b1ef63e247ce84f105120dcc42d838b0aae13947cb84389493001413d46f78dee13d2488c5c112211b0603d80810d821a0c3508a3a8e832d344a542138432084c5c9473f8e7e1d041364a478d4a163a418ce3b04c238e2152c831054a29046d942a5854a372a520cdbd1b7e36ac5e68da8947b3bbc1a68eec9477199440b4a318d1a212c515ca1718ae2862513c9330e022dfa333c6610cce09ea512c1b7085624e2506c03704b20572504c42d101208f2024c24d0091280e2e1826c94030fb41ef8b9285770aec14949fb9436310450f49ed8c5a18c413649eb831e062c5c949a993520b9c1e949e9826e09124f3cf0b1f363c6c7c58f2d133225524f2cd9709f6371c6e4886b13c736a427a49e196fe027412783a396fe0e8c1a243eb87d62e022c1cb330b0527765bf824b107a0f324eacb7d0b8e244237ac1b50de9274e7948f2b0a663c4c32749cd96fe093422783cc93932dfc126809d079918d65bf8635139124465be88110595240e04e88e28d132c2c35c8911107e1a2448149cb9c1a08a470749c9849a0f322f9c80905b117be2f985ef1c1a383c7028bd91bf1271e5868a18938b26d448389ae937b093449dc1c104890e3e5be8aaf071d1bee04e86390b4104c607581308def34ac04f829a8c4f0d1c49743298d1a03d4345832902b118965bd86fb0ded08ee11d85a0861f0c3c3134305861e189216bc2d706090b261648dca90630a946e646279276189a183c93b1efd0a8e183883105463b024c8c3071d7926361838eba861b3cf418640a1814226420e5cab7039518ee31d8b7a8c7318e45bd4915811226322bfcb7f049a20f42bf49058866224247ac24d013a04dc37a44c384b2130a2d6c5ad11e9138643d84e091f323e45c348238802208a414c40110510f861f08b868e071c0c5c3465b922a196a3dbc73b0bf219c2358c6b116fd1b1658589ef15e512c65c382e30961129655884a48a5b14b45c044858b561b12241cf931f2a120c242459d8b3a2e0a38bc7b71701180e38b8b7e8beb1cec30185f50ce1177648285dc85631d5c5b982b089f713bc27d49b99616078a4dbc9db16f526ce5888af6936310a42158262935b1cf457949ab819e09ea4d3c84b163a25624d1c66515e926864258b80933723fc59582e493333cec18649978b8e108a4c9cb7d100e076a4c8c0a304c5263e5888af4931b1ae43458a1a92f71a142c74979814216422f3c5e70c490bb616a82ed07f221ac6d4493d9e520e4e49e8f390725066e6de819b1b7d1c2e387870a92e71d143a1826c803f008400f881892e320245bd480190020c32442c51f1701194e76b8bf11db10c2e329830a881f2214207496d93ae25ae2e388ce91032dec4eb85768f071e146138782824f048c093826285cf0b9c4408b8092d337e429c8e011c2d087e050866c843b087c10e8b9292cf2df434e8aaf12cb150461885b08c231a2450c433d8c221d3c19e49639c1a383c29887a5172921d625788748a4738742918df91c01257e35c8a5e92bb10a4356402584c6113c012495b898a210c13d4485890a) (ReplayFast.packedGroup 6 0xa8e2fb82a292f32a1c15145fd8bee17f21b9ca870bf90bae1b982ea8c3325e430c4baf92f23c3259bc9791e150b261648b36854b0a9459b4a8b9c662a2a599cdc916652e3643e8bde8be717cc5bf469183861a42400c801170516964f885a491fb2e345c1465991fa1962068c02f01a20312228ca9508a12bc60dd8af094e310545384a7789762e0425e884b06e9245653b8b8691eb023448a46358c6218d23f9c413023e12cc4574743836a23d239ac2610fe510de4fa8436884b242439a40e9884a03a2399c9f30e651bbe43f86ee87731d0c4f986a507710b1607a82c497132e245c14a5b94b62c92479c9b511e52e9e2dd856e92a71a944a94b99838e01940fa4b3f9a7e34f45f6881892a7184c4a94a7984c2093c2d04119823219ca49fc11b14f10b3649f82cc8fc31cc43f048599c2e16ca16bc31d0d72216413d42b385660b5a120cb7f0496090259cc10f0b39188e7c28f730872188a593c3f90a4d27962958b9907f1108e2e08422915b26645d742d392aa3de47c58f891f363e5c27882d290b3216442485688beb2cfc593846882b3056c5d381588aaf2794599448d9dc62ce2028c7b70bea0e7c1928b0500a2218c1c8859d0942261424688ce8a3b14e470b438b85be22b217ec32512d90a1669f8d3d050a2062169c28909ca0dcc2ab82fd07160b4a0d1c1a304f11306260851d07da099414645f393da17ca5fac60d0f6d2fce365881d04f50a3e60c828e972f147c5cb46438c860b325f8c325158d2fbe3938b1c97db001433347278e4e057407a8a1883bf215c0ef8a6097d729a442b8a6081d30464074492d8122022c047892c84af062c12b4b77860e3e2a4bdc40105b62dda245c80f139e122a321cbab0c851cce399897a96073b5c76c8a6316052eee42e83b29283365c5be8dab10d62eea0eacb7f089e0752329cb390ca625025f4cb7f013a07525f3cecb178d25c64b88be297cb20f41224be38c72027416c4be1964a086c70b4bdf93ae18cc4e24bdd9e463c945edc3ad076a2e4a5c8cec30a3e2e420f4cdab02f236a20efc1e903bd2f66017815c92c738c454545eb92c617aa356c1bd107a0af4356431196fe0fa404e89c906220d925ebc27f05212f566e38b32956b0af455a4bd3907a2d3a5e8c51b0a292f3e2768dbe8e6b17e439a4bcd87fa0f7c1eb4bc79dc22ce25e0c03512ad238616d88e0850b0a143334bbf94ce29945bd880d0b8e15bc0838bbd85721ae25ddc4f507f12ee60e281c704c52ed61a4889e91a700dc01a85888e6b1cd446941f99e463c945b183b5075a068a0fbc1f7177207e25d9c29116f52ec61fc8dee975f0c3c1c98640975b20344cb4bab87f214aa5d4c9d516f51f967918f2510d21f925d2c55707152e8e75c8eca8fcb262c3f24ba18a562b2a5cfcf1716af3b8459c8f0690032c2c5ab42ed9e3620041764b9d8b7615025cdc00512b52e666de8dbf03420a0c5aa45eb9b2e0a9c1528b3710ee27945998df30d0e38c4545898d1d9e17ac2f78a870bfa185c1ce8f13054212d44348b611d96068475b832b10612e5e7898e0510a638c4545898d1c02385c30a8ecf1c5a3b9416b89791d6e18645c8cecb09692c966f78df912d238045924b8f9c5a0b5a3fbc3f91bde380212dc25b14a113ce27982cc8c4718a44aa87f70c452e364258b0b02212e2e0f583e697133c2478b89d31dfd2e164f5825784ae055a4bdc6a512f50a464f6826d0b860a425bccb7b10120ce431686b681d3073c0744b7786920fa404e83dc96eb0c4c42643fb84be0fec528460f8c1e1eda193c3271d592dce1f6828c95370fb45c9464d8c8a19320ecc1dd03b20f9a1ffc3ff130615a24d6c3fd153507c658889ac832b06540f8438f96fa171c1c74b718d520d72075c0eb0b292dbe350858e96db215c47388cc96d7212c23c4b5d98562d7223fc27b0d7205cc23f48419b5221045be48c783861d1c1e6824b16fd210627c88c684d309a41224659908219625b4c16b0b992d9e4ef89cf07112d96051883c96c721a413c8b619e460ec47924b5f838a2d3a463c3f9118e027a5aec08b011e2d425adc111064925267918f2510d2252421a4b59811202345a84b57909610f24b3c84915991696420885d0b491c665be871912cd077e0ef8b0496ab1c64390827a944b039c5124b539c1a08a47074b518d7229841df88570d3e09ea5a7c0e70b29031e06380db0b912d1e34f83be82a305fc0a84b41857a0f42497c34d120e24ba598cb3104f52cfe79183ad1e492cf60b3815a96772df42e3846a960b234460988d49607239c13d420984d60d120f8c1f1041128f606b85408bc7178c1c5485b86922282320cb050c810bb65828a3d10b5027e581809f05d90a8651e8b050541177e58285de896b28f458284b48c472c14311464d947a1932159c09f16060aca30cca3d0c310e7651e839c825f027c0974565813e2c0c2b244dd813e2c0c26e44f9813e13e2279c09f160613ca49fc09f160624fa16ac09f05a90a6e04f829a87f32c0c1fc432b9606027c19545ed960617b2005cb03001637846fb4373960a0dca1c5cb0507152ce651e8ef6966f2c0c6ef4b33960637724bcca3d1df1018603c806112f1094e129818b02b52cc642b86d9182623421f9c3f30af91f6e4308a608f1f1e3c3ed430197020fa41804677839219da594c21b1bf1)))) (q (q (ReplayFast.packedGroup 6 0x29da0d3cb870062308c0d38c10840b27bc59688fd16a1069e6168c3709b6136408f884b15620d240d38c2d04b2047c26d8ab105ce124417a871103a619b412c81d30eb627bc5bd8809069201942c8839f04fe2c2c2d2884b165a252c3a3834306821e14352826d13da170c39485790942044c14e8325067a2c120d3c6b30a2212f425c84b309420ff45bd8809161627bc596894b0e8e002454f8a21187213845a18b7914da299c35c82b90b7a0d442b78a350c721e1c1e989c30bb229dc50689eb0a7e146c11781a683a730ec37641a390f621fc60a40ab96fe074c5f44031970e308c01880ab182102be431839f072902ae24a89f515622df45bd88110692144461684a117521b342e384e10e0a27b40284075886610c41b140518c1a15da027c9db07c9011e2e3810680632e1c055804718460d245858b7d18222ac44f088a1009e2df4558849709221cbc0188b7d00a2171c5bd40518e5e27845be8075069227bc4508b7d06f60b9c2d283490a9a2c2c4258b7b06fa09fc2fc860f00a219b433a88f480eb09641fb866d16be039c354821702b613b44b2404f8a22128403a8b7b0b8e20341a88863052630041a4851116f60ff425089e116162df4425804f0692228428884a116fa2dec2e3835110ba27842a68b0b06f627b4057820b0bf21d8c3b8836513821d6c09281cf13de002424e8515177e1142057c84b06b5013e12c81bb15e20ddc1fb852113de0d6c00481a300e6013c05741a39096150c21e83651382222c31c8bbf144102be37f849c809f12b425e8213153e07f2018c283069227842a68b0b109604443378b7b0b8e203460081a30942276c474844116be039c33980af04b2013c01881fd04f20814034435b93de2df425088b110462dec535869d0b8e20340048a5f0a82118458f871506b6288a1bec9ed16fa1c14136814f0b6a0c9459840ab970e011c61189e109a2133c264834916162df4608884b1562201c428825906ee28941fb85210a3619b44ae85110eb6098c2508b7b06ca04b401485c71386150c24e8c010e0223bc53b89f913ee03140558aa086c72dfc0508a8c86ab218c4b0839a808f308c6088b8706aa308c6088b87008d0d561a48ab1185a21442d28b7d06c60d544ea8b7a86c70d244508ab1185a21442d28b7d06c60df42e38b7a86ab201c36787050c0a0d521becb7d100e1c1c46786cf064a25cc0a8891686c72ac4450885104b22df435384a10a22125c24883630b7e230435c837c86c72df440386a70e0e1504382827f0cda039c0ad871917e22d5219ec59703b226aa0d1cb1d109617ec08887630b3a2dec08581150b8e15e42b986390881011e55884d1185a0d244288747161615245be880704b2212c56d849709221c4428a884d0a42146c023874716162df4403884b165e0cf432d860b0ff9011e0238349185a201c47e866f16f6171c3038c0111d211045af86390d5215e40898362808f068c3378b7b0b8e26dc1928823119e2c14474886301ce2d7c023815b0d5221e20d1c491092e0b8c6168747069215245be880704b213442678ab107ce2dec2e389b7064a208c2968b050b9a014c43181a307352b6e1a488510e8e2df440385110942208c5bd85c718020c94380869b02a22b6a4dbcb7d0d36054456d8c188ffb26dc3fe460b8c1625dc59c878495b72b6c3c34c0188fa21c42ce485196fa201c173851109422dec2e388510c1a18b42bb485196fa171c43d88509327044440283e6867b09fc19e8c010cd90ec60a8878683470ec40d1470196fa201c4678993064a1c042598c1890a3082c382846a8cb72df440387470cb61c144284c4393ae20243658c3e96d300a45b488bc987f0c9436c85bd0661308e5c38c23183530ee073816302b530e65448a65144130de171874884832dfc137824081c3039c0704b1596fa2dec40689d71629108e5be880d084527865bf812913c130d625089c4986726447674c2f805e173241bcded05410d6e547835a8b8b17145be47af92ee1eba3fec3250ffa16fc41b4c2d96fe04a42fb4c2987122e545448a1c85972df440386cf0b820b2a5ccc259111a2a7c4a348178e0a205a4ecc27f17321c1413680f50b1d160e5a589d90b05309e0928b4e98472dfc04e8a8c984312f425d84b3144228640bd8804983b001c5ca4c1b96162fda2eac5d50b1d28960928a2498332df434d84610a8206044fd4c17873e0e6260ac26d0daa1a1450c48ad971222b22e2c7050b8a09b2608c301170d17162e2880705950c065c082e30601303e398878f0ee9303633f858e98172c2c3a043b79c460eda3edc6a711510c2659587da85d70bac1844bed8d4e2fb25aecb5d12592c5e0d08bd4896b2dec58b8880876f365c15382a51bca37c46f68e070a46258c4c68ecf001617bc2fe8617073a12d41508ecb10d22d8475b81a1076d30262b78107018f031c13d4c078302285a4b4c969171d301669f86671a7930063548b5e97fb0a6c27a4bfb9d9e2fe67728b36876f2e3c1fc8bde875b00d41f480bc83470edc1d681a297ef27bc3a04bed966a21845254bdf9bca37b42938be096533c7479641a59b7a06946df44dd85f6147c5e342cd9bca13745658b29059908967068e0f09ce08925e7cbcf1b792a1e7c98a6d1f291b066de8b551b7d17de5bf81c113911066042874b0d8104c620c81bd0261) (q (ReplayFast.packedGroup 6 0x87e61b88e3086210cc3ad40a1970e2ac40bc87471f9a069c4358d9709a6136c26684d9165a16e41a6890711fe3144486890b1e6a3e8c05089ef0ad62d245a1821f097212f425d84911702212c1888510843f2ac40bc81a709a602844f7856b16862d2459684db16b210e47b985b918a23e8c47f8f13120e3cd4485890d069a3b0c7c284d9099a2f243a38fcd10d637e46cb82a7054a002c12c830108ae147c42589491872087c5a18b4909a627bc5968ab116b2241c485890d069a1d1c3e887d30f8217d424a851109422dec19c8b51116216f4105890f078e299c15c45f5813a09645e4849d00ea0bd417b883d03a627a43368b7b02ce01942c885cd0a2600dc3528290843f388c10f84950a2212841fe8b7b1a56202414d833909f62d444588bd50b7a082c5cc8df3078e3ab453382b9121e18e43e683650e660fb477f8de5044a20da10fc4db0a3e134c21c8f731f463c4c79a8f85179230dc03a821e862328845338b8118723ab45ac84391ee63e146fc82a7054a002c25083fd16f634ac1128809053617c419c84fb16a222c45ea85bd0572068c6f9890f1bca38143e98ded10a6388c2fe865a843f3ab412c8ec310d6365c15382a500162dec695829b09f62f546f98e050bde214c1b989630c2e26347678701171e296c4a0816f0e0a17340ad803701ea2dbc14840a18602069c26985b909662f2448384871f4623fc78984db1d863f346fc851f043e125420f80a11c4617d210fc1a709b6147c26985b909662f2448384871f4623fc7898ec31f9a37e4258849d1d5a087c71183108beb19f4756831181e63cd44358d97054e0a94005825906221aac0ad8b6302de36ac6d98bd51be638142f7885306e6258c30b898d1d9e3b9430c861b10ee250452d8b8f1d6e3b2c5e38baf1e363cb44cc830f0c820e4c7948f171e0e3bfa050c5f5049602840b3816b048a1abc41e45b9965a2ac40bc874705c9087e17b84b3179217d4125883d02ce074c10f824486d720f44f443678b721e9a0bcc1a702f2134c5c34179834e05e45bf811b0bed0c4600d831081570bdc055431180320074433417986ce069c1b58b87062205e4386463b9dca18621b5c1a716fe046c44881c317d10d9e0d38907170e136c5bf811b0bba22444f786750e9e1d2c1b388c7085a221c31d8b7b13ae170c1b5472f9dfe193a38ccacb0a720b3226ecb811d5a13741b78baf17123c6c1c986210cae3de42f3899912aa177a280c2cd0aca140238ac51f1d5d140629c8aca8623069c2808b7f170e134c21c84db1f46046c6fc88ff062217dc7e643119e263dcc712886b1b2e0a9c6d58db317aa0a946f98e0510a6258c5bf811b1a560a6c4a08a5b171e264400585ef05463b0c76785ff1e6a3e14188870197023ab428f8eb71dca18645c8450196fe092c5c3811b09661ab42438167068a2d9428046ad896617d21b5c36b119e037448745f5849617d233ac0311122070c280465b9d8637e45c08ead172d19364888b7c8c1726842c441a7834e1d1c5c38b7f0252069c0e18be886d72dec44086070ef62d420d3c1a716fa2acc4ea8b7a839727bc1b541a796fa072c36781a70d9a248a302c41b0f29125e12c894687f328142c441cb83962df455989d516f50d8e3bf83630f0d072e5c38c2d03950dbe761851f0c990816761851f0c2e3b3c77286190c36179c102436b965a2df4353836b122e20ac1b1c109092d072e0d3890703962dfc5c38ab1120638945be8d97054e36a46d98df9054a2dfc499890d170e092c695829b09ea2ccc6f98e0506c6258c5bd8811122e0dbc30389071f4623fc7898f35165a0d347e686a717023ab44c688a11b2e0a9c6d48db316662df4761851f0b8e3b3c2a081511dca0c941fc808b11522cc405b832c87f3365c15382a5001637cc2f783730c2e18643608b5507f2296c5c78eb71d962f1c5d78f1b0c42195c4cc830f0c4612cc2fac0f302b5169642183ab179d12d65be880716f618dc2e3846b096a2c52267cf25076a17d20e5c1a70396133c4868b7d12161c144ea8b7a89db12cc079892a899f133c1808b86899f133c6018b86899f069c5bf809d170e176c094890b121a072c5be84cf09662dec2e384ec86c7214c1b1885517a914d65c382e114dd0d6e1ad8b8689db2e1c0df81bd0cda127435684bd04fa1994136834f028e11aa1b1ce1b17360d8a268c74715e9133e5c38b7f0bb604a40df81bd0cda127201dc2590075125e52f88a9030a09ea0d3cb870602125c5588b7d16f60f645be89d50596069a264c8e305c6025c04d8ad2892f2e1c5bf8129006202744638890891f2dfc1278129117e2772243c2f5083a12721f2c83d13990e6e410888086fb3b2c5ab43639c36214c1d58b1686b70b8c537434185c6296219ec53516e50bb63038788853b2df40018721035902ae17a80aa85270f7c24342838e4215020d3c705065a138203ac2e7093900c65c38c11184600c403a8b870062069c6088c2309b22ac41204205966e0bb203ac075091e1254219843109a6047c558875b16d2113418f827f038e01741fb875b16d20c7c1e989c30eb62da418f8511073e2dec40482050686237c41486a5041509060dd80e1023e0904425854d06922bc458583f70a2a19b44f7851b0a421acc2888c3908a212f425083fd14ce2a7c5bd844313d600240038a0d09aa) (ReplayFast.packedGroup 6 0x346c75c82cd17320a7c61f8829074a303a186cb7d170e047c26d803f10ce22841d3890505790c260508b0b16fa2e1c08f8b4d187a2d245a1830909b600fc39c830d13350c2647f80a116162df45c3811f169a30f45a48b4313362b8c56c83e310c20c2447f84e1109630e45be811f152a2864510896716f605ec43088ff13b6112c4938a4b06a204d42de85c313da132413643098d661d6428184310866292c1848a490a2205c42ec84a1063a0d442de8b7a861b2dec5c384db074e27d4425849f152a288450c817b11fe0c342268503086214143ad8a490a2230e44e185d90a861284283831d00e6200c2c8839f0ffe1f7a264c6b704f5112e0bd80f511fe212c28184310866141427b8a491386176453b88fd087a0c74283895b00e6035c40185b70ec2250a222ca19144205ec26b43599d8626441ac4417970e10a41f04163829a286a050cb7d01423f345c384b3023e2d3420d855909b21334359848701e6056412981630692106c3888c270a2e19d2050cb7d170e047c25989ef169a121c5858c3d082e190471187d1049e1f0404e84451422028417b8677148e132459682e70966112c2af8abb125609fc485803705222dea264c5590ee2116c0ac8167107a27a2050c24f170e047c25984870d660ebc2258449115619dc0504445813a2e1c259811f0992212c3ee809d049e212c5c3811f0966121c17382f70cee2cb401d86ad107a00dc122858516f6059c46c88df0ab22fcc2228aa48fbb1acc1b2844b13861f744954641970e12cc5be811f09923ab4243882b131a3c4c3208b8716fa047c45f84b3090e21ac6cb82a71b5636cc5ea88771282239c592464195e6245428f8ec31e6a3e8c6cb82a7054a002c4358dab1b662f546f985ef171e25e475b861709c63b2c30c8bc7175e3c6c310865713320c3c320839314162df40c4818d16c63ca478b8f071dfd282e0798158882f2e1c08f84b315e627bc48a88ff1656218455d84170ab201d45588af70612282c35c88df0e2e02ec4684b0785ce01d420f8a4890572df408f8d97054e0a944358dab1b662f546f988bf1056388c4b188531c0a37e4473c3f711cd20ae6cb82a7054a2df44358dab1b662f546f987431bf238146958853053620ac5454af791fe2cac430897716f625be4ed860912dd2aee4fa841b15e9105e5c382e31576105c57a4ac99e262e42552cb87023e1ab412584b3090e22fc04e883d154a0914032816715911dbe0328aa482632e1c20981310cda1dba473c55f11cd1e663cc80d495e72e1c20984d309452b6e3238b7a92133ab41b746559706242432a46d390ba1b4a48ecb7f037e2472569c1c3123922fe12c88be9593157c2ac478b965a181c3c54ab98c7202741b44ab393962cfa3f0c6370fc123ce5c08a930c1512be43e88f2867b04dc24f425f895e097c19e4aa581e6250a550c32d148d1f8640487e0952f21245644a8d86da2bca1d6c259075929be4838c1a94c70e7430d430d8026005c219830c94b71fb42c34a498eb60f4a3ecc26b0fb128c63858708939b34fc3348d3c8f371e6c5c049b7963a26da454c2ef115126de5498a30915322a43a38867112126ce39e8b11109926ae2b7810712b515d60db8ab88ae715d460f857291cf098c0dc8ab88d072a4c34189f9069d161e4e08586904b1cf44d9458796862c1c2c34227844e07ca402c40f100904e609c88e6845720945c042278456089c13c49a190d62f524b8cfa309e1071e0e3805c8fbf1f7c2c5487980ce10cc43c49658a8a2e4a4b0c6111325256e5328a6717791ce608f8aa48b432c7460a44b78fce1ce42d043fb896e0fea168c80905a1254e09981c501fe03aa48fca970b1924461558a46861b136c48f88e7074d0b4e7898b890cae0e4c18682d291cf04cc13148a985de219c4548c1a918310041ee48a985de2ed243cc75b0641210e39e87e71085219e483834d113d20a646f882890a327f4270484d95ee316c57948438b42307c2c0483793de15aa415c94114b5180676186170c023b5c76c8a631d9e239c4c6895b0ffb385c54542298f3e2924114477b94c230ac52e477181422e1a380cb3512a51aae4c68bfa8d2f142c1a843599d9e0d62248c6970cfe28ea1bec0f50ee90d667898700834f00d41f480be82f33c5c75c837c814302845588179034e00c43558359014200c4483435989b212e426683590922144426984db16f60ff411288091a5612ec7568d97054e0a94005886b1562346c43b84fb17aa37cc2f78df91c0a214c2fe84a11e6a12cc5c0884b1f463dcc25e8bc90e8e2b9c56e8aeb11fe3144486890b069e2d745ac8f13153e0ce4458827b0416068c0a38de512e237b41e98e011dfe270c70b8a77052e2a2c5068d3f131a06240b381f9013e08144de8e228e9f0f1c49146ab8602028401881a715621aac0bc470d8d72286a355c35909a62ac43a38add15d6241c486890b16b21c342828b7b101210c424a843317922ac4288875b09422da419c844d11620174355820a8e1b2ac42698aeb16ba2b745ac884b1792127461b82f50e22242c4838add0e8e0d645e4825903a619b43ad806500ba2dec1cf880906861e14352892313da170c2bb85790942199c08983d7018a0c944e185d08d571a94289467589821d6c5c9865b87be0ff41eb45f5970a2e4a2dcc87d0e62310a22bc8090671))) (q (ReplayFast.packedGroup 6 0x3c8c7928b6108d22614298828509e507b65be886b1b2e0a9c6d58db317aa2f7c0f6417d85c63ab417a82f705de19dc1208e231f0a2e3c75b817c84cb0bbc761851f05c63ab46cb82a7054a002c5be886b1b5636cc5ea8df30bde37bc70385230bfa185c17a82f70cee388c4b1884b1ee63cd45bd8d2b087230e447a84c9065614745c783591f0a09061fb8a250cd908467b9851f1d863ab44c68ecf1dca3adc7658bc7175e18647898f1b0c42179c32b899912aa177c7bc83931096047c7838c391e2e3ca47918f2510d22d8423489251242262c61086790f1a0df40ac4135961630f409a8b2d15e907b65be886b1b56365c6f2852b0b662dec69584c513962cfc159417d9f9a10e44cd8ac882f706340178726826b2e1c5a6814d0142212c5858c3d16922d0c56c8135152a124c50c8a21170e05ec07a8b7d10960b9c1718993137e0a845bd834905ea0bdc270838910060c3435c895b064a20a42de858507ae16a431c875b0af20a04306826c826b0b9c5c382ef05c605f41a482f710962df408f825b1872138409a89c307be2edc1dd85d90a8623f4039821d064a279c2cb81ed023e2ac426684d917d6133c13d80bb11a20d5429f85f483db1564282844d04fe114c2c88b7b073e20241a186bf0d4a08444f6826d012622e42bc81ed04c904d65c38b7d023e096c270834905ea0bdc09a8241069210cc282844d0eb60f5c2508b7900fa0172120c559156213641448241170d0a265bc84a104b21c441eb81d30eb504d65c382ef09c2212c61c84391d86147c1718ead1b2e0a9c152800b16fa21ac6d58db317aa37cc2f78d2b053625046f78e070a4617f430b8b7b05ce0bd40be834905ee3dcc08f8f85043a04d42ac8ab111620f5c04e8e2312c626347678ee50c323bfc5bd8349170e0bbc28f82e31d5a3b0c17a82f705ce047c79a8fa3187e22c44ed83d71e26027404b875b1c4611344b18559131a133426c8ecf08e63b9430d8b370bce3c6c3148f2d133225547c58f9b09e20a241758ba509ca3e5c7c48f7907263ca478b8f07178e3b2c75b8b8f164a1c44070430d86120c44087830c86231674090830d8f0a0fdc35d4309820a042c2ce42a19386264a132c1991729096e5c384d3084e156209ac84b043a0c941a48433089a1d6c13f83d7094220a4198827b1226170c18a813504d908760448a6b02c6244a0becb8709720fb412d414d81422c2c5a68b87187a2d245a18b7d06120c340a68ae315b22b9c05784b907da099435984f7051905360508b7d02fa0f843598a9510962c2c4f78a21143205ec61c84390e923ab47c28fcd169a30f47b98309061a147c7618f351f462d245a18d97054e21ac6d58db317aa3bfc0a689c3137e0d9468d809d10ee2dec6958e23128213246f785ea829b3bfc0508b7d02fa1acc54a884b16160f844f78a21143205ec21c87491d5a3e147e68b4d187a3dcc1848f13061a147c7618f351f462e1c4358d97054e36ac6d98bd5062205345be8b0b01420c245a68c3d1ee63c4c186817d06222e1c3598a77152a212c1f089ef143203d421c811f074e13643a48ead1f0a12e42568fcd0a3e3b0c79a8fa31b2e0a9c152886b1b5636cc5ea8df300160ff410e8d2b053625046f78743141a388c0c582a0829b14441a684e1087a264c43f864110ee13d410d8743076d02be22583490a22100c1fe84a1170e047c1f184e1043e212c33480af069214445bd84a1170e13844258639013a026c04b844d0d662a5450c8a2110122dec1b481470c46041c35b8a02815f0d944e1854302220ba454a849f0d661d6427e80af14360efc07a814d026a0564458820b02d609fc357844c815f2dec53586b912b60c942de8573015e2332174cb7b10962864510837501ea29b435c895b0b7a16a42b980e304da283409a89eb0a7e146c1748809042608bc3c346238c462dea334c44b069214445bd84030942212c5c38c39099e14ec1b286390136025c22686b3152a288453383e70b3a135440183a50c471ae44ad85bd0add133e4c08bdb13123072239c4cf1e45112e5c3811f099a0ed6256849e86230f844f78b87023e0e9c26c8ab10d6612e42568a950e923f344258b4d1e6a3e8c61e8b49168621ac6cb8b2d1122242c1a6890d062214420bec9f5169a30f458580a1061a212c5be8b87023e0ed42698417085611cc24f8a95143228844b3817b146628b451b8af512160d34486851116f612841a8850b0b7a1abc0be827b04c610b41fb8338876b028442589f5161630e47e68b4d187a3dcc1848f13061a147c7618b7d170e047c79a8fa316922d0c6cb82a7054a002c4358dab1b662f546f985ef11222b5c1a6851107fa100c695829b128237bc70385230896388c481809d1d5a0d9477f85fd07da185c1ce893f164a2a2c4c68ecf1dca2cdc78d86210bce188c4cc8f2d1e463c9423483b5099e001c22185b68c831a1440d42a197ba0a822dbc4cd093d112e5be886b1b2e0a9c6d58db317aa34ac14d89411bde2dec4258c391ee6112c5c78bdf17c223d42648d1b0655132669f8d3d180a19ac33488d910ae0aa44c18b9488972dec4048ec30a3e365c15382a516fa21ac6d58db317aa37cc695829b128237bc7038523001617bc4b182a30c2e12847c284391e26047c79a899106b23b3c25d803511c63b943ac86390c322fac5ac8b91180a) (q (ReplayFast.packedGroup 6 0x184450c82a100ca03d40fa824d07ba2dfa012c43308621d6c2828503004a10cc218826304fa1d6c20d884b161613dc282850313ea24344838aef1246219c4858add06ca196c1c68b7b11c619bc1f684a108061bfc45e85db0a160cc4029889714320df406c8299055612b4109845680a71a0c53b8299093e0aec5b48b7c804b0f34219843104c60fa4337875b109615fc337841b10962c2c088853b07d210cc218875b0a0a27d415b805b03622df401b866f10960444498802500a62a4c4b040538cde212c127824502ee308401b884b02aa255c02980f500b228644fd83151136227424f8a6b006201c408882b104f60ad40d7829c80b7106c337884b16160444219843104c609f43ad89f50dfe22f40d88b7d0cde106c4258b0b022227d429d8c2116fe00dc400807307d210c427b850500b60dec2fc84e104d915fe47985890b2e2a5437f8029117a127c2bf85050862106c337880100e6212c585811107d227d427b805b11ea0c922bfcb6916f90f361ee8b7f126209341e643dd87a60f7431b8b7a856f2a4c2d7868883631bfc131875b117a142c1f4866f109600fc5bd837f01b2225c198405b83ee0a7c2e6805b00aa27ec0b6849f0d7200c4038829d05620adc0d843dd87a60f745a68c34898f09b42e0874c8633128418c835085930b246de82a5054e365c5e58dbe888b2e042638a9c858700dc16140d981b21112150c3e905410dae04e836a877701ec1dd421f843e2e1a2bac1bb106515ce03d8aa08adb241c605455d90fa0b9c1e84211896608422aac2550f3112be4f886d2867b0cf45c3448790862dfa220c8fb095d0b461688b7a885f10bc4a9443f8e722e1a20fc487170d0fae61b8b86879f2a9c5c143cb885e073c49c42bb8d9a0aea1e2ca9914b50f0620f857485e315cc5bd403f85e200fa114c7a304510cce485885086232404307423987de1102110c01d00320682070c0e1170d083601a8672823304643478262832b00dc05e40e181c22df41e782f505ee06540dccb7f039208e20cac2e317020b9c5bd8b4d13ae18dc4e28b8281c303845bd8b8705ce0b8c5c08b4d13ae18dc4e28b8281c303845c382ef05ee0bd41e782e716f6072411c8aaf0b8e275c1d9885d0afe10b40ca814113b906564eb8a85066a18cc08340e181c22e1c1718b8116fe2d344ff89fd17062e345bd40e1970e0b8c5c080e1123221445c140e18dd62dfc5a680e1123606541f58b7a832b1c145c382e317020db42ae83c081c32e1c1778aaf0dd62dfc5a682e317020bdc17a83c507960b9c392843f06da15b42aa85ad04fe19b43bb8c3106660c440dc824101c2309c3548a5d14ae08343b0819511be23644dd8231044226bc42688b315e215045c185d708fd06560ca8b188eef2dfc5a6843f06da14345bd476192da2dea188c86310c20c422d6c43f170e09b414083f70cd910fe5c386eb16fe0b8c5c086cf0aba0f061718b8107820f3c2d68073087d1c963758b7f169a2e1c1718b81078a0f2c24c84930e4a218c43083110aaa1d4c1b687050aba121401b83f70ce619b2392cb8705de2abc3928a4f13ae2dea392cb7f169a2e1c17b872504fe11345918a8c8e4b2e1c136828107ee19b2375cb7f0c6e2dea188c391073e2dec40683108da32e1c1d38bc50b19058e535816314bd1aee4f78b0d0ec919d65c3841d0961190609c83e28c7f0b9c28e44b796fe1bcc25b421593b62dea08bc2150312045a2fac73d161a2be21b5c24d06d517ae0dd821303f5177e12c80f300762f0c0a945b389762f022c1cb7f169a1cf431f84b68acb1cf45868af489a32cb426841e790122aac2c141dd83ba079c4664531823e127a297cb7b13da243a28ecb87097a127227ec1290da22dfa279ca2709390bf643e82fc83ab10c4219850503a913c63a385f689cb1cdc596832e86372abc52542bb8ea20c6a14ac295057513763bb877485a7179c31482d2899f3cac1c944118e7a251201ec03d082113266178278898b1a344e34491823e1c945be44738e7a09b43328685102d0fae1f58b7e88d3202447543eb8e0a14321ddc6a3102d0ede43e89c481a7034c487437d93ea113450c827d0ff50d662778b7d1b5636cc4d043559bda381c429432b955e2fb2188c5c711010c364e183ea8087010402183d0856701ec24842278a5e089a144c0f504c200dc375815484cb10ac214875a842312ec25e834f170107b64258a930d060dd42d5892282fb2e1c08f84b3090d04d636883a6814327bc05088771281028668d8b87169a05341778ec30a3e0b8c7568d97054e0a940058b7d10d636ac6d98bd51be617bc6f78e070a4617f430b813515ce23fc0508f7316163cd47d18c3d16922d0c0be813515ce3f3447f8b87169a05340508b0b1f462d245a18265170e2d340a682ef1d86147c1718ead1b2e0a9c152800b16fa21ac6d58db317aa37cc2f78def1c0e148c2fe8617026a2b9c7e688ff05ce02845858f351f4630f45a48b43164a2a2c0f6853916fa21ac6cb82a71b5636cc5ea8b251bf2212c2d98b7b1a56159461c88f5099107b61088efe82fb37945ef8a8b131a3b3c772861902fa37e40f68f351ee63f3428f8ec31d5a26347678ee51d6e3b2c5e38baf0c323c4c78d86210bce195c4cc89550bbe3de41c984dd1bf2212c5be886b1b56365c5bd8d2b18723bfc7838f171e52) (ReplayFast.packedGroup 6 0xb42282c9e70b3212f433d41098f0e04243bf43b396f618dc4eb8106870b1e2456f8780868b0b9c24e43238b7616c20dccb8703720c8c1f48b8086472a4c4f78b0d0d1a212c51181b907de242c1f4856308f20dd42d585af12461cfc35c81210eea1b6c39941b993de241c1a6868d161a148c5c08a931096288c5328a67070a09843f387f10fde2dfc04e836507ae0b9c17b82f509420c8c35c850516f6241c1a688a116fe0274485890d137e13541c183b3026e06e45698345085a0ce2282c3750b561b6c3998922870b242c4868b7b070a09f42828b7d0f8a2abc32643858a462e0454989ef161a1a344258a230ac615fc483834d0a462e04549884b121a0c8c173820b07a60e1404d850516f915fe534890b0e7e1e3c3ba43b395562df42e383b3102a28d41ae45639702212c54985fb12521ae42d783748a0b14144838b7f026e02741b282f50aaf20f44e445058a462e0454989ef161a1a344258a23136e241c1a685050d72047c108817d160e0c8a291c90712160d3448682e307a62dec2918b7f0e7a1f9c3798639101215c229dc757060114c62af84b08a47241c48145078b5623ca282c68d0fce2c342fd808f010e303a27bc8e30cea1d6a278c2e715fd13165be85bb0e1e0c5a24bc6cb103a0fd459844578b72202440e428d83822392128c25105190a2e58e879313062a041454421944212f429843dd823e125a1e6c42d100e0d121dbc4bd1562128a1ccc4bd08410df65be84a116f618c431685c70ff10d9e1718b0085ff0b9c1f142e995261312167c0050cf10aee1258be4856f12cc57941758c7224fc0ba42b5899a13645c942b191be0cc2155c1ef09462ac452b4175970605d431b8b7a82eb0aac1a482b1165a1f2431c87bf0f9e04a412788e311422e04012833316f627b43528a4706861e1c07a86490c96181c0ba832506620b9c03a8365114a1b441f7868314ee00dc0ae816703e10ac64ff89fd13da2dea155c2ab13fe27f44f68b7a85571f4c2b58b82853b0d344488b8285332e044da860a8487167c03980bc84672dfc126883d0485085e3b884a2840b0c9444c827a83e3092c49d41ef970e134c21384a28363154c55a41af96fa171c557833483130984119836882ef2b141cc839f10120d0a004caab001105ae4eb83b6829b18dc32d40ef85c610fa072c085010203d451d400993be0022059c403059d02be29f896480fb03bc0c4815880b7248c0f84053836a093410b4043811e02346028b7a804b27d421985050862140c3ad805300fa2dec01282e70cda09fc257826d0bb60db402d8ad900ca010a012c053004a21f4029802516f610cc218875b161614142818a490a8601cc057827f0416176c3a58b2d008502be029843308621d6c20d884b1616140c524866f02220f4425083e913ea098c05788a101661bfc01488bd0a1602e45108a1b152a0a7a057c503114202ba05cca2f14520d42059c84b016502be02984330862106c4258b0b0a062924337811107d202cc4fa841b1616212c2138053086610c43ad8503149219bc088821d0666098c1e884a10a8614ec1f483ed07be2dec03e8c390a0a176c37f802906da22f457e850b16922d0c0578b4316922dec4ba804f063a141c15c814d10061ee42b740af880602e4408816b01ca1ee43e680af0ff105ae5df85771442286c0718a95053209b205ccb0b15fa2d0c5a4833310962df40a6844b0cd20ba413087b90f662a5433d8623158102ce54982b706e901f603e827d089a014c21984310eb613dc2828503083627d443f802509320b8c59684f102ed01f613e806508990156192833080a710cc218875b083613dc282850313ea241c5778add11c6014c13e844d00ca05da029caef086610c43ad841b0a0a248c34185db00a6098c33686ff005222f40d7841b12461a0c6cb82a7054a002c21984310eb6014c3368d2b0536155c6f985ef11fe241c1c684031dfe0d941f682630dfe22f401485031142109c485890d0a0a176c7d188e31d5a196c79a8f1315ba2bbc4258b0b1ee613dc4fa80b30172346c69e809f1bde381c29185fd00fa12b454a821106fa1c9c07a8147055637945ef8055036217ac1128a8b02ca37e44c682451c4619fc0b541b196fa2dec406834d12160f442508951155e171c0a7833513da30220d7c1af1216243420d884b161613dc28289f5152a08441be80f5128506be12c807c83331d744e0838882ef212c5858c3916f6170c2298591073e21fc42585db101218c43c287290af208e44ef81ef0332044c06c8a8f101e2e543d281f682d72524102407d93ea055c24f807d09ee01ec04282bb0d460dec14c89d9089901f60b58b7c80a7140c282843308621d6c49185db15ba2bbc5bd80650087164435288090a25009621984310eb6141428189f50bb6016c2b180430a06141421984310eb6009420d89f509ee014c2ed83dd0cde20040398591073e212c58581110a76308413f8ae915b201f425084df16fa028408f87b3093e0d0c41d840115621a9415082ff04d9016e585894a8087140c282843308621d6c012841b13ea13dc02985db07ba19bc40080730b220e7c4258b0b022214ec61087410086016c5748ad900fa137c5be80a1023e1ecc3da849f15621ee441d84a108020d9c36c405b8a0a10cc218875b0bb62c2c4fa894a80a7212c58589b71526))))) (q (q (q (ReplayFast.packedGroup 6 0x2abc32c8b7c85bf10c4281802505bd0b4e17183208333175c19a414d802a00345dc876e821f2dec31b810f170e052e1a488a0821f2e1c5bd86370c72238c5c0810f13da0ccc5c1410f821e1f0c5bd86370c72238c5c0862d0c620cb460f8b2d0502051c0a582cd170600941088702821f043c3528b7b0c6e18e44718b8113da0ccc5c1410f96f618dc31c88e317020ef45bd8639183e2cb41408751059a2cb45bd8c1f0ea218e431b862d0c620cb40878349029a0b4c0cc86490efe163c07a808511c62e041c6836508062e0c1f783ed07010ef64f6833317050e06012834915e20ddc1c0851b13d6047c1acca0d14ee0562169cab10ea20a044718b81059a1b440128b82859b0d2432541998ea20a045bd83490c5a18c41968c1f165a18e40cc810f08360b3431c8b2d16f6307c1408751069219b428981c6859b12cc35941999ee60ef428c864d0c9634ac14d819906b225045ef810f02ea388c5c78b7b0c6e18e44718ead09de0a946f98de506aa2a2c4c68eb709c62e0428f8ec31d962f1c5d7800b0bde17f430b861910d6365c21c8dab1e6a346c1bf8b831dfe0d44012872b1e0e215c4308f1d180a3e8c1f08621059a3e14169464b8cda1c44305c51300b9160607a811f03221b8c40a4199821e2dec31b862d0c620cb460f8639155e171c3dc836d13da1c1435183bb0e1203d45c388e317020664173836517060fbc01286b3097a12cc5c0838110960dd408f881a833318e45bd86370c5a18c419683490f720db44f683bb170e238c5c086a30b8e307c55787050e121a541408009165a06645688ae70b020fdc3bb84f5180222c22c0caaf183e137c084864a83332dec31b863911c62e0407a810f0c5a18c41968c1f02ea047c0c886e30b0205641308193097a12cc0ae80371706182c5858717137e066240dc1911419205625981588c97192c61f47b98f722e1a087cb7b0c6e18e40878b870f73238c5c083331705043e5be8c1f0c5a27b438281ae820b041408787848a0b08ac28241d383a61562328c65113a51cae3dc80a08b8b2df455785c48aab0ccc13640d5864a03543954141826e05041c4c55516f9097612e83888fff2c745b547fb8eae212c18047f1970e134c21f47ef91fe2cbc1d0456d93ea15b23eec637169a05aa3b5c08b010e201c35386da8cb312cc08f855889c32c344f786bb04f6310447a41d793e219640eb84e08db31cc440486ca8ca721ac5be46458ca62f1a317c7a9132515a613f866c8a6f1cdc0dc889086371a9c18d448d978e1234584864489ff204435084fe88df2dec432876b04f50e6e5bd862f0c1a0e6a1cac06507590e06377868304d90b5e1f788e8855f0edc510407996f601e417382ef05c62e0436c8b7d187e047c29b407985ce0bbc1718b81064a1b645be87ef06620bd417b8395055e0b9c17782e317020c94198807905ad0abe4d8813907020b8c5c083b7055e09ec2de8b7a870330fc5bd42d785ae16f45bd42d785c62e0419282d7170501e61ca82e705de0b8c5c083250fde1f7436c8b7d0662142c1a58b7b0b7a30fc13d8c47000a0abc2b4811f076e11c4237838100f219e22b4c8470ad226145c1439585ce0bbc1718b81064a0cc41ca88c3187e2dea1cac2e705de0b8c5c0832506620e542de8b7a872b0bbc17382e317020c943f886d916fa134c3f787dd0662142c17b827b000a211c2b48acd152a047c251842b08e211bc1c089b10cf22e0c16b8985057a01e603c83948fe30b9c17782e317020c943ee83311426283c2c28599017609ec42b8569126a2e0a3f7ca45147e235236cc32506622abc2df86d88fbf2e1c08f81ee8fbb28dc51688d48f9b047c53a47c9961630e2253c2e3094d1efe2198b4e8393157c3ca410183920404131415b82b612cc5c346dd8d0a1b723d2cb8705c623e2265c8ff10490ed626583b4851b0a345bf453b907a017221ecb8310022c2c29d843c80db2e0401a84bb07d20b8c03643a382520e8a3d1c6ff093d1e765be8da90ac20f9a3ccc35512c501c62218b93094601c40ac479392ee25ba3c6cbad16f91e26420852a8a7b16a429e4615957a2e1a208c9ef082117fe2ff861516123b3a3c0c8d716f51df62e38aaf0d9a1c144eb885d110e232a2aacaaf13a913d625089d706921dda235c87709e91016366846a81ab237446d8555080a03523bbc66d0a211d8614d89e287cf36cc5ea42df85be2e02028cb7b13da014413642df85be0fa4524424397060f9c186824286770cec488475d8b3e167429d474d9562183a1f8cb7f101a0fc239fce051c351ce653f8a8317291c9e4208ba08e4b3b0c28f8be68dd736f46df871d0e462e5236dc6c314610dbe4fa849c85a70dbc16946d3900615f2362c0cf05211a4e3498b868d331d1c57c469389b60b7421f446d93ea2ac42368a608cbb1ae43bd425d84ba19744ad468f93562dea163c6b70d110b0e34982c7058519ee5bd86b912b62e9a158c5bd056119d64f78bea8cd32024309883a81fb03f4376464d8d323032319ca21184a2872308c79d16f5183e4cb8b7c8bd72ac425145d795621b42063c14f018d17065bd880d0c6e0e6a2dcc1070ade037413d45b18f8a2dba2c1c91912362dfc37985828b5b246c48c86f28a1b2dfc52c850c8b23241c36245898efa0efa2bfc4a113ae0f5a2b1c47d10e211e2291cb7b13b6) (q (ReplayFast.packedGroup 6 0x7ba3dccb8310962e1c26987df152a109c16f80570f461ee43328b21066609b23dcc5c316f51b5e58e884b0f5226d447d879b0f5e1b5a3d1cb8317ea2dea253c11f094d1e7617b86ae8f33197c2be431f863e094a284cb87023e14223c0cb87023e245237cc9f30db9060e28586a90df2060a3bfc48d1e0d161e6d985868edf2ac45a8446d88da127a37dc6fb170d0cfe19f8b0d17ed1d3654a84b30b42075a1f9c2ef07e51d165e385168b43212c2d045199866146230cceb70c311cee5d88b268df7136c21f4619895e1862371c923136514265c384270a111a565c3841b114517d64f785f489c30224046809109c11a4613186ff117d1a0640687808a8b27bc2a288368ce3119402b8afc8a332fe447685188c9b086c41843938c9a0e4a335c5331e263c5a0e4cb870026003c09281c88cb305046f2835487e72e1c26d86d086773adc1f9407b810201ec36a833a85b32d3416c46538cda1fca22ec3ef07a90bee75c82fa83a7074c02b8b82855f0c8415741d383a62e0432980010c920b8c219845c8ca717745c1465185c60fa45244371965a0dc2326c6511705192e1c78bab003e2f3a23dc4d308f519263ad88e289fb04ec27e8b7c8c4b082c458419f96f6171c0cf87808067047c25d8032894f12ec253447588ea2212310c3810f3a365a293cda90a4d18665fc85190c232c247654605883615345ba45ff8252092c1224027827e009a233c4b308cd17ce3668a7a8bdb2e1c33683e28b572e1c33688a48af315e43088c168a7b2e04192853d09ad0e061c08bd51666290423545a38cc215f20d0cacb03422eaa2cccb2710620f2410d83828b0f21ac5ea457590d62eaa2b9ca931059151658580571295141e2838b8088472df436784228a570274122441188d62eaa1e5c84b136a16620efc82103bd0e0e6fc8baa85b32dfc31b840684ab2dfc087874705b1091e07383ca846f284450a8374846b2d241238237046a09541c1841085370a6c5ea8b3314822ff2293c1471b662ccc3ce8d9717f9146e1c68bb11b2e1584329414b8bda052a237c46f16f90b1e48682c6825f051c09745199dce2cda28bcee7175d13ee773861889df3b945d744c7932217fa257c9911da110564c685fe87e7263476843c99c322e3a164c2c91be10eee1648df280170b2400542a5854a37c21dac2a51be50e8e152800a813f027c293438f813e14aa1c6c09f1bdd0e0643b84fa86fb21dc277429b853613ea1b0c40106f9049e1c68b868203049c08041c983922e1a072c07b01c90d7e4f684c6867702141dd42b38e960aca117c22f16fd0c663ff8b8285bf19645c342d7876a2e1a166c1250f7d0aae3028b86853b1f345c3426789a61d3212bc349053903be0778b8684a710542ba423b8e9615ca10ec3f316f507e6216839f0af106de30687450ce103f60db80fc831318e40c441df95620c620e9c87b095d067e08380c6833b27bc268418793de13920a5c5ef0295058e12783a282971e644bc4147853613ba0a0cdf90a721cfa057c73101021b1c340857280e307e40ce819f17b9015e5bd814712460504087805715ba2bac5778ae7120e3144486890b069a2e1c0a585c3030e171408f87df043e2e041058025093a17ac17a81df015e1fec0b182590e2201c40e9866d0eb6202403281c7073e1ca41f986bf05ae199c08980c5064a1742057cb87069a242c486890718a22b9c5778aeb15ba015c0a08147124617140c3811f043e2e0401284a3099a12742608b8705ea047c12c87110e7603cc12981d3015e1d6c32d41fb843a09ea0c3c5c3170e12ec5e28211097a12cc5c0820b1096288461c81fb0b8a2e0442587a9170e08ec5c0884b1442299c61c8b87004a259c004810f0e2201c44048257184e1aa40848787030e036212bc2f50cda1d6c0e3839f0e520fcc35f8239052e0d7a11dc025021e144449384a11162202408341fb94ce12ec5c084bd178a00242e1810f0b0e07ec0568a770e2e26fc26a8625100608e404e85a283f729e437d86910475061e0c384d480e303f4038414b82962e1a0a3c34d11fe241c5738aef15d62b7402b8141059a20243528343073e1e1c5c3828100f6043c13381af023e095c10884b9095a03d40a38be30a320b6432d81c103e207ec3ec4257970e087c5c08025023e052c08481ef093a128c03a85eb05560d8c1e4866d099a1dc461f88b110c6237c04b8757047215fc1c8865b13ce0fb412b80ae859b0a040a0805715d6241c628890d12160d340d78071970e2bc408f800907ee087c3fd866d05be1ddc5c08c39093a14741bb83fd080612e42288a9f0a36299c1c08071000e13520d7cb7d0d9a06ba117c6cd0a1d07ee28d822f03f506be5be880d035d05066168b8681572dfc125836080af2b9c4838aef121a242c1a68aeb15ba050402b862116f5015e1668b870d060094452812901561bcc02b42cd97020d9c5c34141920e0d344918141059a0cec1b38b8686772e045c3812901561bbc5bd42cd920e0504491890d069a027458083d317020fbc10585ab11e505064858aef15ce24345bf86f30be62dea02bcb8716f6070404e82811206196c5c08683004a149439d85170a8a1a940a08809067626f41c782cd00ae21d4359462196fe043c3ea453f8a7e2f422c7c0f51455138e4848b80877b34fc3358d3c871b12ec3d143219562) (ReplayFast.packedGroup 6 0x27bc2ac84bd0c660ccc519879d0aca09fc12340b7946e28b45b3835080b72e1c3fd807d023e27bc586806f009a154c269873d0ce228cc5298a4d143618cc34284bd16f6156412d842b085211c42c8805b0c2209f42e181b109420d4436e407d879601365c1804d0a6e01f45a6821f027501f65c1804d16f6121c36486c70fce1cf45c38b110dc6248c08781d30c0612dc3db85f90d1a1372026cb83170e04ec25d811f009a15145a6820d0db901365c3813b16f602dc026863911c5013609d8b8716f612ec05b82e302ee047c2a280ef0d26238c1f5809b0a1601f42508511057a01340ac87eb02de028203ecb431692212c4f78b0d03162efc03e868e83171d9c319888d066105de33e813a8283215c46c82a882772e0c5bd8b8100ea2e0c09d8b8116f60ccc0bb8b8102762dec0a085c7101a0ccc4f78b4316921cf459686450d4e1e741df85710fc61dd20a0cb81028227bc586813b16862d245c3811f16f602843f187b3050e1dd43b689fa82832e1c037817d028106263c7878a82ef1cac1bd89ec8283047c45f88e682772e0c2a241218e0a143a05bc637169a05aa037c06f170502be269811f0b061ad424d40ad9d5a2e04761851f0d5501be05687e7170e01bc2698b7b10120b6405788e30bea04ec55c40af96f602b403a8b80807f00fc15e88a0815b2e1c08f806f015a11b40378b4d0a121e42056cb8317022cb45c3811f00de1cf458882b713de1514537884b16922d0c47a87c9015a2dec12b87b10c8a22841928333051502b6403807d8f660282037c73d170e2cb45bd88090db201bc3f380af05b201f447182e30c72026c04b8ab90faa047c29886c916922d0c4f78b0d04ae14442508623084a12ec4a68121039a014203ecb7b00de2e045c18075815e1914377855480df2e0c0378b87023e1cf45bd880911061b645968b11046a00244f7854514de2d0c471821f05c60fac0778257094e157431c85110ee2022c2de84a100ce16e431183310c921d3c026894f016e0622037cb8317022e1c39e8b7b1012220c59686450fba1efc7d18b7b170e047c5c087dd1e6a191471185391bf2365c15383a30be23ab41b9886b0db21cf4404888316063c4c259807d167e25243c08ec30666185c0a08b7b0db21cf44048883170e047c5c08781165a0fd419984b300fa19140878057069200942608321094601d424b8c3f11622c1426684d90062000c2de8863015a116c0ac818b02de01bc05081770af21ed435286c4815b273c2de810f165a2e04404873d11060fd40048645162219c412a8407065a290c3f480ad08d21e1c407871715b6081c2cd41419f9a1514695829b076a05044b18ab70c76186c3ce87a315c21ee47618ead054e0a6c1da814112c62adc5c08df90e7a346c1c689691d6e13bc27185011b561d7c48b47b98ae2028431885c70d4e2abc3dc88168f470ccc259864516222024596873d15761344190807513fe0cb43d184968f7f27bc2a2884b04ae2d245a187c911420ccc1fa828b8f3a1ccc136820b13da170c2da833106d22fcc4e787e305162e523dcc5810e111e8e4f685b48f3b1ed438280a08f232cb439e8b13170513be789872509de22b2369c88f112a18ca2f6c5fb168a2d2c4da8637134a269c2ad811502161b4a123c11f048e17b232bc6fb0fc913be78984ee8c23100401f8ab489df195c78d84ef0c22145a3bacb670d1d1dbe1928ac704f519767618c330cb917564048050823b09f408e80290baa248a3b2c18f03162802322c90d17e911d675c8ecb0c89008e707879f1c190086011802108e91bee043808916051b5604780911605181600c801b08e9142e143811f170d0a1e285842516f600ac2de85c31826171c30286d517062e1c5bd800913de2c340dc89230ff60a043428287170e1e740be88e6850f23d450d8b21062a09ec5328a670dba2a3c32f833f01421f8c26a828718511b765c38b8106020fac03386488dab00ac586819c8cbb2fe438a86188c0b00ac5a6833e8beb126c13288e2884b10945c144a793de1342212c4a7170e10945bd85c70b8616f4404873d0bea2b5c57081b912461ec42ae8b8101421ed439945f580561cf4448455d81de11b43b744a780560cfa236c4bb05c6238c13288ae884b00ac5a6833e87972e1c269841305bd0cfe59685f4805700ac0dd8b7b067e2e0c36c85bd0d72170c5c3805703a60f1c1e541d783ae2e021e5cbf504d90cfe5c3811f170e00ac38883e285db0f2c5c042dd87720cfa065c4e30c9d02ee06580bb0b15024e3c882ec8057142c0498b8105ba2e1c0158b81170e0b8c1f5887906010b765c18a6e846b2e1c16e86fa824311b435940e989a6109c2534093970e024c2de8b7a8127024c5c1850b084a216c5bd85c316f61e7409080e90c09048608f802510962c743988057021e27bc0e987c9046a0abc2fd86b711fa167413689c10242156c34287e30ee90abe47a86b9064a1d94157863f166110965c18b7b0fb9024e04985bd16f5024e5bd8b830126047c42d87310db2170c4048425083612cc596832100ea125a212c6b90df2109222bc55d0b2d109602b81d30f4609b2049cb830f72024c5bd8457084a106c19044258bba1b642e184250d7209b436a86dc812721f44da884b119222dc46286550d26165c04986d50cba1b645bd44578e62115c59641ef952a))) (q (ReplayFast.packedGroup 6 0x6c60d88b82834337944348b6103620682174cde505ba37b46d48b7d1b2e11ac1744021804227920d8c02313962522080c101002606c21aecb7b096a0e6c3be435796fa2abc0e5433f96fa0bcc19ac1af0b89094e1298357170e28942598a91065b19b404f432988ea3c1a18ecb7d155e0cd42aa42f996fa1a7417c431996fa2c6c5bd43118872096a183ca0707f10bce42e82f2855b2dfc12582ac85e70cb4557837085e32df43538aaf0b8e20441ae428396fa16fc14142e99bf2380441885a50b310b761be862085b327bc16642d19dfe02b2166cb110e6e2cb433842bf833e0baa15cc0ad101508261248208815700ac5bf809d00562dfc08d80aa856f2e1c25585b6855f299c53282af0c450ace15c827a855f181c3cc42a990d60f9a145cf170df62d5a037c86b00dd0a2618683d2850f067c17542559ef2095213acec30c2e1c5420a407597023ab403a426f860e18aa12dc9550c5509564aa8f8c848f3c74797423b9e36187a0ffcf1b1e5d075e1d185f0839b0e8c2f7400b801617ba0dccfcd0bc1068e7e685e4833f3f342f1418b8eea2dea0bbc19f16f905be0078bd2824304845bf416d8de61e7209dc00d071504be3208b86809b1544026412b8d022dea042c081010a16c208ec0850565009e1798026813f23dc5c3407d80fa027a070c1c505990366040823a8167146432e407d87020e3202fc05f04c500ae0158b8680df04bc5ea4055873a187201fc3ef07d2141a015c03f170602cc01f806f170601544fa802b0ff62c7417784db023e01f430a8a190d0a2dec188869310b6103c36b40b38e7a266a03ecb83007e01bc02a802b0d262e0202ac41b0e7a266a015cb83007e00ac39e899a805700fc5bd8b83062201bc01584310866142c430811f00fa01bc4fa8b83163a1fec47a803f0a162dec4ed802b0c6e03840598c3900aa17b422040b391f61fec08f8861163a2e041f48035097603bc18187590eaa23344ca832911e21ebc386407d80fa27d458e87fb11ea21845bd89db05ce0b8c465833117022aac46f88db064a0c742fd860906320bc44e0825d0da501f6059807d0eb21d3413e83f7089902ce3ad88e3170101be5bd806f17060fcc425803f06222c7408f89db10c223fc59589ef01661e4c15782b10c7e068a05bc665164102ce01f88610642142c03ec9db06a101be1f58b80805700fc03e8b83016e1cc45bd89db00561c0403780b2816f2cbc265407d8e6200fc03e8b7b0e022e0c4cd802b01672dec291863913da238c0eb407d933e00fc037811f050d01d675b87251e0d01564e8887d00a901be5bd863705a100fe5c3803f00de01d45bd807d016e2e044818809016502de20989f505d2212c5c140b38fce1cf45a682bf0b5a1ad203ecb8700fa00fc037807508562e0c20987fb12062e04127809d02ea2dec58684d313ea04dc40486450a1602cc3dd80a10be6082c08e80b701b22e1c01f813700de27d403a84d30856093c03e8b830ff602cc3dd89031702028408e80b716f6142c0ba866d10121ca404e81bf00b903661b286150cde041c06c411d86960af433680290d5e18540b68bee816f2e1c03e803f00de01d45c18b7b0942240c5c080b30f7602842f988090ff6027439e8429026e08e4288849305ee19dc05b8ad712461e841fa85d112ae05a41b540b7970e00fc03a806f0826109c586873d00fa240c5c0809d047227d457a843d0ee628cc4fd40b3970e01bc03a8427067d01f603789f5170e01d42138b0d09c901d65c18b87007e01f4481806f1702009403a8b1113ea212c5bd89b7187205d44818b8116221cf459688090c8a15ac26882570fa21eec5a48b430142242c45087330d4e11cc10585b5155e122c3c58b5080eb2e1c5c1803f00fa240c5c080b300ea2dea059c0b3170e00fc0378b83162201f45bd8009049e10745ff89031702009439e89f5165a2024322856b09a21f443dd8b4301422abc35385c7023a1c2433b858103fe13a4523820b091502ce01f8b87026e245203ecb83162201bc4fa89070e8101be5c3803f013a01bc4718b7b00fa2d343f387e10d920b72037c07d170201bc4db8b82815f12f4251407d807e0d6c5c3803f026e01f413786bc80fb2e045bd873d00fa00fc5c3806f026e095c45080af0c7e21ec43f8b830c8a1682057c00910121b644f7873d015e0ac44e78b830a8a212c3e487bb1686203c48b80a0815f2cb424b83b70d7501f65378b8280df00fc5c3813700de09bc35e406f807e01bc3dd8b83013a2e1c09b8a6f11c62e0403e807516f501f605084b305be05bc3b8845b02b101be5c1854480b712a426684a2809b09d4059403f970e0134269805b170200fc5a688e305c60994368403f970e00fc5bd805b17020134269848700de04ac2fa406f8e7a18dc057405b807e1a344f78b0d009a01bc5c189b7037215cc51985650692094a01fcb8300fa2e1c02684d300b603bc5c08b7b02762e1c0268b7b09a603bc5c08b43169a1fec08f89ef161a1f8c3da850b02ee10ac01f8333016e286c31986f9084212f4173866d05122f5a0bbc11f09a615641f984bd016e18ca09dc0a102760dec19989ec82772e1c037804d00b62dec26980ef17021fec03e89ef161a0284406837b06d21b3c491813b004a10ac2b28a33066610842b4879c8277134c0778b8101420dec3678923023e) (q (ReplayFast.packedGroup 6 0x32a015c04f00562dfa028cb7b0b8e148c31889db101a074c1b5805083ab2e8c0c3418981662c245fc41878e8a0c9c2384157891a23b42434101809e2dfc5c381010a8e2e0417184bb02ae2e0c588834d06de13420abc34902032e040ab810105b6227a0abc04f16fe00ac19a8b8282032e1c0278b7f00562df4557873117020dec5c18101009e2dfc015835c82030fa417183d316f6025c04d84bb07120b2c381844d094d02de4368f1302ad02ae084825a81272df45bd880d0631020e1248268809f2e1c0278b830252020c0498b1d0ff60aaa049c04f170e2e0c1778737165a27bc433898e81072e1c094804f17061004177809d0e6e2cb44f7886716220b3457a834910b625ec3cb842b051e07541cc404f96f62e1c05582f102522df404e824f079a013c55785c705f216cc5c086ad09c1013e05b80ab16f60bc40c48b7d17061a9c5c38129013a093c1e68aaf0b8e15041c48083064a0a0c5c38b7b01562df405b82f10312013c04e82fd11c6020c1928b830d4e04a412783cd155e171c2a08389030e12cc20f8413013e0d142ac82f700f222c4598847713be0404045871f01ae245c3b880930e2e122c3ab822313cd0a0e16c82e716620a0c35642d9965a2e1c25980ab16fa2abc094809d114a0ebc22487db059a2d543e8815902c6111c3b84189970e04a41278b8106020d6c2238946830f070c3e38be8816f02ac5be80b706561cdc5578b2d0cea27bc7c284391ee61a9c5c38129013a093c1e68ec30a7236a45bd8d2b05e20e2404181890a4e125c6cb8b030d820a0c1dd8bfd08e616cc5c08ead05fa17f479a861717060b643e88e2502c6258c6fc8ab70fee20c40c38057112502de0558b7d0d4e2e1c094809d049e0f345578b7b0b8e15043d28b8101060c9417e873704ae2e0c05b884b05ce01e4598823901ae165a159c2e710fa0d92143c86d03032e0428f8a63015a202c143417193ee17a205bc0ab16fa2dec2e38b811706212c5888b87013a027c1b284bd016e1a2c3d48a1713ea06040b88378816f2e0433780ab16fa2dec2e38b8310962c4404e80b7069a242c48683d10566128443f85630a7902de5c0866f1706212c5888763132617e405b42b38cca2c8413640b790fe02dc105428b8cbe0aca0abc28b011207fa039c0730329024e5be8aaf0e6e20445be8b2d0d4e2074178809302ad0e2e3098b2f102500865ab86d5004107fe7898eff1706202c0ff838b0fc9120e21c84a285173bfc30c886d042f3bfc5c1880b03fe0a2c21a41879d5a2e04761851f030d011e5bd89d7008d05565c384b302aa085a155cb870556207c1cc89f511e90a3e5c08b83136a23f44258b1d051e27e459043cf83861f2c2ed4063970e02bc28e80630ee1061e4368186851f2e045c18655079e26d4425880484b72e045be832509ae1c5c2df8a3c830f3c4c3a2823b030e26640ff8eff173d07964cc81878bce096a055c0ab17062c445c3818713de13944814187849a02ac39b8b83170e04dc0158b81013a27243a1823d123a2dec0de81e5085a19b414786cb1096224429b818713de0d3448683d30cde0c94282820b0d0a084459e849e84df2e1c25c84ad17ba120c1374247965219ac12342fd81062abc17e42bf849604a429541799dfe05e45c1425b9112096c15f44a792462242179c90d12161712143c99916ae0a1a15fc4a3094e0afa137c93d04aa09ba143cf17127a0c3c25441a38c7a068a010c2f316ae0084565426f84de0a1a254cb770c7a06e4175819f093b128c21c42878372128c14341a3893a068c175819f09523e5c21c43358bba0cd225ac999095f2224251435d96fa201c557835c82f3202c0ff81a102f1002e164800a87770eec005449789560eea1c1c73b0c9a0e0c1e444759d86121c246871510d90b767618ba305b9116e17d877e887b11d4539849686531bac4c386c085e73b0c19442dd8e8a1c54238416f88b61c542364083810e10f2030c34b037e018203fc07f01060bca091c017024605ba154c37d05520b72255c527028e161a0d1cf9d034512a67ce84ea894f3e6c0d144a39f3625c224ecf7b1f11126e75c84ae83733e8c0dc423b8c7608ea24bc4fb04750e761ce823a891b18ec30d448789f6186a23ac4fb0c3911ce5d8868688e3123428b446d891a3c2222dcbc71e1111264fa849c88572d341e842af855e2dea08bc64b022d016e02d8b86827715d43c4411d801e04ea040c081023909d60378dab09f2146c2158b7c8297258c0a58274885721ac593401f9bca007c1d5872686e32ac4368406f80de0b72049c09306e209ea13cc03304f10e6e21580ff037a309a08bcb7d1b56045a0aac4b308b6055219acb7d100e2dec1cd8334882311243b8411790d61042050c7bb014103e607c811688d32c2c3f7444188022d020c4c6a7165a1f6c0c4895e830f2c340c3443d811e062639b818888531a9c5578708851f1cdc596828f11050626353881103110d8e6df88550de20d8a08bc0ed022d10962ea8b7a82e705cc60344218f3e217a20ac7470ed1101e5358b4687f337945c98225034a190a1fac8070d4e2abc1b143f38e0a1c22026c4d900990e8e173887d07a1046e125811b02b90e360d8883087173c5c3028b568337379414d8ded05aa01f42cc88310336089214ec29d05de2e1a1b8cb7d0e422e721b5c74b09fd) (ReplayFast.packedGroup 6 0x2dec0168b7d0b8e088c5be8aaf13de29ac23087fb1435012612086d0805b093404e81c113d209ac139802d07be0fb41a483e917020d745c981370092106c02d4049805a0fa45c0884b049a02740e089e904d609cc1ef83ed06920d7415a83ef026e0124173808d005a012417383e907de01ca046c9eb0886173446980af004901ce02b89ef05990126024824d013a07044f4826b04e600b41ef83ed06920fa45c0835d095a2e4a024c09d005a0f7c1f6824d038227a4135834907d22e041ae82b5067900b61a4824d013a07044f4827304d604dc01682e306ce04f2016cb81005a2a4c5bd828d0dde027415981c106920d742bf8743049a27a4139826b026e028c11183b90092196c1e982f700e602741a48b7b049a0a345c082b3005a1bbc54983b900920f5c1e9865b03820d744f4808d073e1d0c04e8223051a0d245bd857f099a04dc0ba818f0aee060c1a1408d870e1f64290825109261452039c1c7089a02345bd825f0d12043c3a38072811b2e4c1dc810f0e8e074c02d82c704d901ce30386df0d7d012614c85dd014e01cc0db402d83820d245c0835d16f602742bf824d13d209cc13581370e860a341118175017e2e0405d80370092023414681751096027415981c106920d745bd857f0e8604dc0518223136a0a64016852d14ee080c54788db023a17740f386b90d3e102405e828d02ea093404e81c113d209cc5bd81610322063c07085930cda19fc13f80c1052209b405a80d2817b0d64073866d038e0e7c33180bd0d7d02fe32d83d3088607c4266818f02b2039c33681c7073e198c0c18342817b170c4b940bb83820d241ae824d013a27a4139826b026e02f405d89b5005a0bdc33680e7089a1bb40b083588177196c1e9844305ee0bd408c4049851a05d404e8b81056607041a4835d16f615fc12689e904e609ac09b80a30446012414681751702212c04e82b316f60d242bf8743044602ec19286df074a181c2be8661022a03045858385155a1aa41e980e10cd902ee01b8b81109607041a4835d049a02744f4826b026e165c2c289b5097a196c08e82b5015e0092024c0bf009202ec13d8325000a19e42e684bd08860bb432d40bb96f6181c2d140a38446093404e8b7b0112022c051828d026e0d245c181750ff602ec2de80c301922e0c3fd8349049a02740e080a313d209cc1358137010e02241f483ef07be0fb45c0802d064a0d74173844313d6279c2e640c38afe16e445a856f073e033c33381c7034e030c5c08029056611342c283b7119d02ee5c187fb01460a340ba8349026e088c04e82ef114225ec46084db07de18543cd80bb052e26742b740c997062dec051824d013a07044f4827304d604dc14680c901ba0d24171813c81bb2e043ee40c9813a021c044890317020c942d78a930e2e0acc1f783751095028e5be80c916f6022404580a30cce2e0c3fd824d013a069c5c080dd019e24cc2fb86cd0f9e16ec111834901be15dc07882ef080222842b385970c1a103a078cb7b16fa16ec11180c9126617dc3e780a3019e0374126809d0112022c33381a717061fec06f857717021b34158809d04160acc07180fb07de200206fc34917020274250823908ad028e0648b7d126617dc3e780a304962dec2dd80870112088c04e856f03f20d2411c81c701be0b9c171866d17020c945c188390ff614b433940df96f62df42dd8223019224cc2fb87cf0ade02741bf40c996f62df42dd8223062e032461680df16f62df42dd822301b615bc31b885a819330b409480df16f62df42dd822303820a4c387872101b603242d9812b170218d407887f885272dec5be85bb04460c5a06fc09d069208e409484a116f62df42dd8223062e131406b872101be16cc5c083a317061fec2cb424b838202742ff42238382093404e8b7b085a092c4f48b7c827b0fa41468293027a15b429f413d856e04f2016c09d052609340e089e904e609ac09b802d013a0a4c0e0835d089607c2016cb8107d20fec01a802d017a088c226853e86bb009429f41f1849a02740e089e904e609ac0f88b92866f14744b3429f92ce0c5425e829e849710b4406833683e3110c08ec52107da0942051c9330d8617da016c0a30496047401681f102ca118a09ecb9308be294203bc13d037a01dc4e4414b86aa052a1adcb2d0d310d165858923134501de5bd89ef17060a041268345013a0ccc4f680770dea2cb441b8747094e1f442e186ef10fe02843d3839b07e901de1a2835b0ea62e0c1408077094d0d6e5c18333050217121a2cb81170629bc481433582520e62193c55716fd0c0677f8b831e26202c12381b11062116c37b81a0823700bc0c6811a851f0fbc1478b8280bf20f402f42fd97022e1c09488a50a3a2e0c4da828e85f334ac5bd8de5070620c427c82db80462aca16cc4cf0e5d0b365c08b0b15260a3a165c2f512b908ae5c08b5b04550aae3778b80851f2e04425862e83cb02b44058a8703c90a1e10682e0836f06dc136424987021ef43fb8de5049211aa0ebc1d7039a14e46f282a4850720c47568617050d09a64e683bd157e1ce453e8c0484b725f44bf86c0849f3ab47618f131dfe02b41ce85e70c5206e4175819f094622244cc880b071a02da01dc4b3007509260158da8817b093403280bc84472e4c4f584bf0b990536292814c81973c4c49e84cf0342)))) (q (q (ReplayFast.packedGroup 6 0x144477f83ed1a56100c0a382a5039a01640398e2506e6022c37a8137041224746fc823d075e04c426681e91f0a08945ee83e70e7e1ef44b1828280b3241c47f834d00b61444201809d16f60d9418688a106ce196c02b890d121601740948a0906b2016403885c70e0a0e240c8842880e3241c5968b7b069a0d9c5c080570e8e023c05089ef08c9016679a8f731e2602741b283ed061a04a41ac80711dfe3b0c5c0851f1d5a34ac0a3804f1bca0a940e68d9705360d542fe861714c6179c0298e25047a258c02c80ad101626640498129013a08f41b2830d06b205a46d58f351ee63b0c5c0851f1d5a34ac0a3804f1bca0a940e6805307ce0d542fe86171dfe3c4c7128963015a0e742f38137013a08f412686f51bf21ef41b283ed061a365c1ac8bfd0602063c0b2807117560e0c4cc8225117a21b4565832716ae138c78b864f127a0c2c12a81a3082e3e12049cda917fa0e0c43681e516ae3e1478b826f013d022e5be8073013a2434485808b0f8a02d4247408b87122dea039c907069a14441b388a1121a242c039834d120e0d9c04e8137075e022c5c08b7b0dde248c1dc408b8d5a22fc05a8167057501ce5be870516fa2abc5c08b7b16fa203430780730d46082a039cb7b16fa20342508b8106c2024a02ecb8103d9016e1a6890706ce2e0404e824d00ae0bdc17a883d00e62dec058890700ae01cc5bd82f705ea20f4173834d06ce2e0404e824d009e243448580bd00ba2434485868300b62dea02ec5ff085a01dc336806507ee01740fe839f165a1d1c3c1808b12460d7c2d480c9023608a2064c705071102f617b82f5107a027415640b196fa08fc04780a1106d023e34186ef124501ce039813709fa0e245bd407385ee0bd441e824d013a0c9c122808f017a0bdc17a8327121a242c3828073016102f65be89ff120e2dec4fa834d06ce2e0449186ef0d5a12cc0b38558811f0bdc17a8327121a242c0478907049a0b9c1a683671702211446c807316fa14144908140811f023c38280b081170a04350808a81630bdc17a883d049a02741228327165a1d1c5bd86a7155e10b42e383890dea05a408486db0d59023e48382f705ea20f4126809d048a10b4193834d06ce2e0402b8c5116f62cb43a3835b01421bbc49182810d4a022e305866c80e70d3448382e706ce2e0446c8845011e022c048809d155e208c1eb830d13ce209c276405390d62df40168073179e2e1c03080530cda01da029c86b16fa01cc5e78b8701e2037c029834d009e36f4360812917062b8456780b115ae01ac002809d034a36fc0d5824d0442144420189510186089c04f84bd12cd02c607a80f30629014e4358b7d00e62f3c078806117062e1c09486c1013a36f402980f5028a03cc073866d16160dbc1b2830d01b9014e4358b7d00e62f3c06f809d170e0f3c094806b049a013c02983cd01622c3c0f9822d122d02c6078802d009e21ac5be856100e62f3c59680610d8202f45c08b83108a037c04e8b87079e04a441a885515ea27d4069866d0b560d9428e830d054217642a189f901920d4c16280b10585034e4358b7d170e04a4126809d01be013c0398bcf00a60f3459683cf00d606f409181fd0d5208b43c34073970e21ac5be80f1020a037c016812901f62fa45a48b430fa61f040698b0f013a36fc6de871d0e4602f45c08b8300ee212c2ad810b17062dec1a683f70cda1ddc2e384a100e5042e2ce8309021a0872082c86b16fa037c09480fb17d21f0404e83cf165a1a9c08440fb837e06f433681b501be02741e7812901a62c3c05e8b811706212c08240d3970e02f45c08b83109603ec04780f1005a02744358b7d1b7e36f438e872301be04a41e780770216037c04e886b16fa0f3c0948b8310aa09340278dbd0cda0bdc17a81bf00ca028c15d81f503ee1f045a18b4902861084069824315ae0d3402e839f04021e12085c10502c62dec3e087d316862d242ad8aa90942171c0834105970603c404e886b16fa093459683cd020a0d941868479021620ba07dcb0b170503c65c1802d13de2c2c04e80df170e0f3c596832e817b2e1c48180fb01be2d3405e800f002e155a05ec0df170e240c5a680fb022a0b8443580fb01be2e1c4818b4d022a2df42b080f109760f3c0b188a7017a049c47c836f085a2ac459686a706c6072a08ac013014503ee0948b8681e304a425d820d01be025422782870179037e5c3802d0252037c04e88c681bf2cb45c1846513dd03764248b8b1435034e12d8328819f27bc585829e819307ac0f08a1681870d944d68a9a8183163c2ca40bf8056379469584ab0f7a21ac17c40bd969a2dfc5c18b0b165a02f44fa8431065e02741e740bd969a2dfc5c18b0b18aa005c00a8535170227bc43e82fc8177054439640b5883a2292053c3c910620b6c1c740a3801a00541f2405b8f5a0d7a016cb871706016c538805b005a2df45bd8af100fe2df41ec83890e0a30b2046cc01047223f202dc08d1616016c5bd802d16fa171c0518aaf025202d405389ee816b2dec0168c2d0ff60d2458580a300b62df42e38223013a09ec08781070472044402b40a7811e0cdc17382ef05c61dbc5c0408d80b60d245bd802d16fa171c0518223013a04a4585802517020e543fd8c2d086627d45bd844d0cda13d4014807304f62a5c14f407387660a242b1405b9616) (q (ReplayFast.packedGroup 6 0x181c36f8784811b00b45bf406d805610bc0a6865280a306bc036404b96fa00b45bf880700e6012c5c080c111c62dec04d85c7089a0d04383404b96fa2abc05a82e716fa00b45bf80731706216c5858057000e201c3a38b2d16f601441a485c70172128405d804b064a2c1443184e9018e137a025cb7b0b8e2e0c58588070e8e2cb404686390095031e1cf860d0ef20e442118549067d02ee5be869b076102e65be8b7b0b8e25ac60080ba816b00b45bf8b7d00e62e0c012885b1616015c00388070e8e2cb43688ab10692144425081df16f6171c60080b5018e2df44038b8316162dec2e38c010da22ac43fd83ef0bb2076405c89f710f6308438181da818f0f4c31c85770c1a082c4b580bb81760c9205ccb7b16fa171c05a8807084a14bc36780c6816b10145be406d96fa0f642e2404b96f6181c10e81130f0500f65bd82e7041618340644035927a14cc065403196f600242a2880916860aba003c0b517062c2c02b89ef005a2dfc08787fb16f602e40e78125000e0b9c1718349170200242a6851501fa2df440685c700622abc25e84b3042211443d4899312ce1f2407a8a67138213542ca828b0d5208742a083090e3611fa018c02d16fe02d405c80fd16f600c40e981251706015c08785eb006a2dec05a80b901fa2df42e3802d16fe20345b880e0806b03845be85c7101a27bc354804b125a1e34211854102b21c141b686b716a9001e05c8125039e001c5c0810100da0fa401a84bb0606096407080e702be2b0c01e40b9816a01cc0168b7f01a6001c5c083e9018200d425d83030172034c0038b81016a0faa05cc5d714b22dec0168b7f16fa2034039810f09ea171c0bb885b16d9001e00380d715b22b7c03983490a22128442d8b7b17061fec05a8b0b13de00b45bf810f101a171c24880b90a3a1a545104007800e2df206bc07306921444250803116f602d45c18b0b00ae27bc0168b7f021e1b440038b7d101a171c60080d716f600b45bf880d00e60d2428884a10012074c5c187fb016a2c2c4f7810f09fa1b3c28e869506da28843388b430cf5035e558895108dd001e03983490a22100c1fe802d16fe2dec0048b830ff602d4585805713de047c3598695097206ec1bb853f0f9200ac12c811f0da2112c359851d056a084c2288a9f000e299c0fe84d511dd034e1fb866c816b2e0c03984310866140c0128651170100c6018807305de2ed2058c20f05150246089821c806302445be802d16fe02d431c8b7b00621b0c0698aaf0161034e5718aed0a1d02c6018802d16fe02445be80b516f620343618ab90b8e172437086e7012e18e404d8b83016200b45bf8b7b101a1b0c55c86e10dce18e402b87530d6e1c2c57889b88163034c14080b1063e13d456881e302ed034e0168b7f01222df405a8b7b101a00c43618ab90b8e172437286e10dce18e45c1807301a600c40168b7f01222df405a8b7b101a1b0c55c85c70b921b8437386390fda1ac45748ad515be172c578818b143d034e5f18ad115e20d240b881e3052213c40bb4031816a025c5c18a250cda00c205ac073016a238c5c040b5944a02445be8b7b0b8e00b45bf880d1706015c1a483f7161619b4046803117062bc4549884b01222df40168b7f0d8602d205eca93069d024604880bc81830034009809705a502f61a482cb07ee0904097409180e603a40dd842717062c2c57883f700ae1d5c08184d3170202441608139015e0bfc06089ef0cda1d6c14783648123152c213847b14da011e4f78b0b1442047c0f7403184a6109c1f080570da200c455880bd16f60244016842707c22df425e84f3008e109c28e83e116fa12f427986d11562015c0188757161600b45bf8b7b101a171c0cc812d024a0c4c28884a116fe2dec5be880d0b8e1724103805701a600044f68369063215dc0bb81930462077406f8101088a1cd42058aa281a7034c37f4091812212844eb83490a2102465858b7b16fa171c0168b7f084e035c04881dd09122b8c57689f913ee10344f6826d01c605ac2868b8081c72c2c0168b7f16f620342e3875700ae0324071859e81af015c0168b7f0eae2dec5be85c7101a2c2c0788b7b16fa171c0168b7f084e035c52c8b8114aa0d4206bcb7f16f62df440685c7029e17240238177090209ec31c80d711c60d9457d858a81e321c423e859e808f2df45bf80470b81037e105888b01c62562064cb7b0692144425085770c7227b44718365170221ec15040bd96f600b45bf84270da20f8455880bd01be03245c040df8f1a13f434a40d38692074404b806508a503261fb8057005a2dfc5bd884b1616109c064842707c103265be878d0b8e203427e86cd026a150428e8173144a13d46008325072e21ec10589ed025615dc06d80e304f607743ae40bd94b21e3205acb7d161627bc54b883f0d121c2c5168a39064501ce05a807316fe00b45968129013a231c1728b82816b241c5c140b18ea208ba023cb7b16fa171c4068637008e174c07b8751110e0dc454240938e8e1834090407380e62e0a045c259023e11642644073920e2d3458589ef129501c612c811f170201c4076894680e32e04036827880b301645c3405d885a2024119405b9702147c7618ead1e262adc11d82d080b323fc0278de5120e02741268f351e26015c1a6805306ce228432d8b811d5a3b0c28f805b06ca) (ReplayFast.packedGroup 6 0xa8c26383ef096603fc3a38b2d05ce0bd403c803b0bbe13f424c86ff04fe01ec08d4081810221fc43d808d023e1acc208849e811b2dfc5c18747165a2df4557811b07d22e045c1890d124605b459d8b7a81032dfc0448b830ff60fa477f83ef09661d1c59680790076177c27e8b7d100e2abc1ab884f08260204486807a81032e0c58583e91702044c50282a080f72dfc5be88070e8e2cb448583210b8a01ec352884f142202aa03ccb0b1702003c79a8b2d006e14b411b830711be049c0918f13121a242c3f2813902da3e141e580d90b8900d65c1800f01fe053c1e987d707ae12844d48089170e2dfc1718b8105ea03fc3a38b2d02aa02246cb846b01e2038471182a707020ed432c89631d8630cc5c38b7f001e0b8c5c0851f1d5a21b43a28eff16ae04346fc81d70546131c0238f3513320c3c07f82590e8e2cb413f8065032a054447f890b1e2605b45bd8f17052200d4040808d1f0a026c03c41558dfe1a4401d8281006e046c486890b02da2eca0a8cb7f0e8e2cb408d414f96fe0d343a38b2d02362e0a07fc0ff1705053656582db0a0103fe5bf812081c337940448d970702388c174886b070502260448b7a81833dcc070408981120bc205fc6310c5a0502044cb8316fe20243a38b2d011200b45bf80bf09be03fc3bc80c116fe2e1c5c18089017e10643a38b2d09be18340a0848517022024007827d11c6025c29882e30d86244c1338265123e1a2207fcb7f0e8e2cb427440bf9b56388c68d837d0056379415282a90cb2258c5bf8b83170e22a40a587471dfe003c79a8df9017e2e1c26980ff05c610fa07fcb7f17061d1c5c086ef009502fe7c284390096047413e86ef17023abc4718097017e14c47b980dc81131d1c318804a802307fc04480fe801f01cc5c34001801a003c008869100022dea0a2c18705b9015e3fe82b901bd011e3a281108003015c5be880d0d8613140008097072a011a025c0070095050e003835a80ef001c03b409396fe024a0a0c007068904f6003824e8273001c0c04135800e12a2098c007094d04be00384688257001c0ce4127800e1fba091c007074104860038836823b001c4cd411b800e0b9208cc0071121045600384648227001c57a4111887a2e0a046cb770c7a1274046401f803e2f3a02ecde50f7a01741c18e0d1c1e088442a8228811719e4045410f84aa0c44241808c821b091c5c140f79b560aa2036c0310f5500065be880d0d86131402b8b87008e06bc07b87130dd201b41b4800113d9042e5a688e2820b1fec37f86151441030655780c082072cb43a3866901ad0336066821c82033c4c5b1880a81ff3c4c10b4055873a29cc02a40fb9e26138c0b78f1705b1037e7b98999060a3e147b9843901bd03de5be85c7101a0c5a06ecf131d86197405b839d01b903c65c18b7b009e2dfc01581af02020ccc1798bf50b8903ae2a3834b0659017641888591c46014c5d540418082144c02e8b7a81d30964073894e81c709640c68bd881c33b0c756805b016e03762f380dc81bf18a406f409b96f6202404d862d0671037631480dc81bf12bc04640dd896a0232031ca9300c5035e47f89db0715025604a80150a75028e00980a316fd02360468007037103564da845c81a700ac0cd40cf81ba2e0a02fc44f00bd032e1f28b7e8193055c23a4083836a020a063c1d505b903062df876a817320443fa8a08808b0d1c1a68349170e2e0c05c8045014a1d1c44840bb9a3609d2046c08d05d502e61a481c3165a0d345c182e4815f12844cf83d4814b2dfc49889c8812336ac5be802b1bca0b22046c19f000d01b637f84c280af15140038c3d169a1eec3e087d1170e2ae41dc84a711c60aac5bd404b8772129a023c6c3101a171c37e8aaf035217240a78009035e2e041e286ef06660c741b6892313da0fc435b86e70dca09ec192884510ae162c4df83ff09a900f65c1840111c20f544978b810cde0442018c639014a2dfa016cb7b0c0e02443c24007800e2e1a012c02f0bbd001e039804b0182012c10f804b023e2e0c4258057000e023405c803111fa00945bd8349161620243a3804b165a00f417382f505ee1c441ae802d030a1ae4192822b132614b441c80af0232173426c8764805b012c38882e71706212c0128007011a074c2a289ef1616043c0168b7b10122cb40238b831096012c03683c6808f011c13f886f0cda1aa405d404784da05b414886ef06d216d401b826102aa033c02381fa807b2e0c02b808d017200c447e802516f60d242a28b43169227bc585810f1012012c596851107c6128415783c70079030610f8b8081732e0c02584db023e08d41778b81004a0e9a018c3ef011a2e0c2a28b431692043c5bd880900960d24018828111d20abc3fd86dd00da0f1a018c04b023e2dec5c1834903a602342a28b431692043c40480b9170226fc060803104ba1284609821d0a22181c30682e70d7209b40b687a681832e0c05c8b81109600941a483ef13de2c2c0258b2d018223a40e280bb0d5203fc1df40c1970602e45c0802503a602340038545168627bc585810f00ae2dec404874700962cb404d803d05ce0ac405a85c304da21bc306857b0d3e24dc102406d80da011a05dc59501d62b0201ec84b10120f8c493851d080e1dec61f88bb007902e610f804a816b20243a38b2d00120354198409b96f6))) (q (ReplayFast.packedGroup 6 0x365c1538d1b07020ed432c89631d8630cc0088df903ae0a8c263802b1bca3cd4789802504763ab45c18eff0bce21b405b807513323c5c087893d01f63c8c7928b6103622dec4c28acb050a34ac1c7401b96fe000c6d58e230112365c1538d1b07020ed432c89631b522e1c00484d3001e1d1c31c826505be3dcc0088f35003e01b408f8559097637e40eb82a3098e00ac6f28807165a00b45bd8d2b1d863ab4436805b0bce006c26f839f170212e425685c7008a025c01083e10eee0b9c07380e3006a173c01189cb09ce2d4c59f806907520b542a783f8806b2b2c1c78d3f0c8e2eec05a8b430125008600480031b522e1c010826507860f82010c003011236a45c38021005d00965c3800f11c500865bf80031b56201c59687470d4e042448b801f155e003c6d4800901120f2c7b9851f0942388c6cb82a71a360e041da865912c63b0c61980111bf2075c15184c7170e00ac6f28f3508060ff45bd8d2b0b8e10541ec83511e26217442b823b00421c142f3819102fe189460280e5071e3b0c08f83dd02b23ab425684b910da02dc1128024805f2e04038806b075900964cc8acb01f6043a004c003003e388c0448d97054e346c1c083b50cb2258c7618c33002237e40eb82a3098e36a45bf8b87023e09646d58807001e3cd43a38b2d1f0a01fc195831b13de10e435389171e26215c1fa8407077e1bec2df823b16f60f640048021180a1c140c8819701b634ac16a8025005e128429780e507ba056c060402f96fe1d1c007825701122e1c08f802b1c4637e479a83d707de2e0c0bc835901e6037a012c63917c62d0c0c54021955e1a9c40385c707b20fca00fcb8716fe2cb417789ef17062c2c43381228023000c6d480111d86007c5c384db01dd007e71180891b2e0a9c1c083b50cb2258c75686191dfd004671180891b2e0a9c1c083b50cb2258c0598efe8007388c0448d97054e346c1c083b50cb2258c5bf8747165a37e423580f11bca038401a863916f634ac40480251d8600b461981170006031c0a6886b003d000e07880891b2e11ac0708b7f006a18e40018025005e3c4c71182a707020ed432c89631d8630cc6fc81d70546131c00880c90476195c5c140119a3603c45c38b7f006a18e40078003002200940178b7b1e6a2e0c0108b7f0112096422c8b7b006500860808b6313320c3c01c8f131bf202246cb846b16fe003c6958de516f6202431c8747165a00b408b8ec301c23cd4711893d1e2e0084435814d174603ec33e82e30fe2037a010cb7f001e2dec40486390e8e2cb40168ec31a5601140448d9708d603846f28f351c4637e45be801f174603ec01d826501d20b8c324829516a63bfc010403b80fe014201cc135021e3e147b983cb0065007e5be846b1bca045c00f814c80671d1c596811b035e0bca017cb7f16f620243a38b2d005a148c2de8103170500960078035008a22845c3401196fe003c01a8d2b16f6011431c8e230112365c1538d1b07020ed432c89631bf2075c151846b01e203842638b871bca3cd425984bb1ee63ab419d80110152052469e8dbd0276053417d81450222179c450801a8023388c0448d97054e346c1c083b50cb2258c23580f101c22e1c25d8ead06762e042598f7316fe003c01a8d2b16f6011431c8df903ae0a8c2638de51e6a1d1c012802f1c4602246cb82a707020ed432c896309763ab419d8b8109663dcc5bf8b7b101234ac6fc81d70546131c235800f1e6a1d1c59680111d86147c016886d008e1d1408b85e700662dfc5bd88090e8e2cb40168613042a19a43d588b5019a09ec1678b7c806702dc4cc810f01f62b2c0a683ab10d62f3c5be402f9a7a04ec5c18eff0072062402a80751d86179c086886d1332043c08e833300a203ec435814c804b388c0448d97054e0e041da865912c612ec756833b178a12cc5bf800f1a562dec02280970c7237e40eb82a3098e09642358f351b7a05745d580e7029a1d6c33682fb028a04444508f730bce3ab4271846d021a266406f810f082e03ec3d58b7c80373ab45bd8809001e3cd43a38b2d09c600b4236810d1332043c07d83930a4619a478085bd01ad004600788a0800700d46958e230112365c1538d1b07020ed432c89631bf2075c151846b01e203842638b871bca006c00e822110322eac38c849b170602240178b7f16f6202402282590072000c25980f308ce009401d8b7d09fa171c55785c880073dcc302800316fe003c5bd88090c72022479a8747165a3b0c16e802d1746040c02380110bce266406f810f04ca03ec01982e3097612943818ba88073003c450403596fe022401a802f17062e1c12c8079096603cc23380250076054c5be84fd024a04b401c88070d4e03142d38065156219b42af858c806b2e0c01a80798112365c23580f101c2388c1538381076a19644b18b2d16fe1d1c5c380ff00f23b0c6198f731bf2075c15184c7001e3cd408e8f1302162e04756805b0a3e21b42f387450022266408780fb034224f478b80751dfd01e6177892f023500d65bf8b87001e2e0c01a829d05de07240008440806b388c0448d97054e0e041da865912c600d41f48ead08d603c40708b811d8621b45c18df903ae0a8c2638b87096603fc0408b8716fe02245c187fb1c46365c1538381076a19644b183e91d5a11ac07880e11dfe3b0c4368df903ae) (q (ReplayFast.packedGroup 6 0x2e0c00c89f507ee2cb4091834d0e8e005c00084d31362008c13e813080030074001800d1706006400789f50e86388c0a18011002e2dec0038015001a2e0c0008005025e024407b814b06aa258c02d8b2d01be101c7568ab71702147c78988090016021c21a880b0e8a0024436400f803a004c0068b8313ea050c5a48b430e8e0fa417188e3001e2dec01882651012002c1578107078e170c098401980322e0417187488033006417187488033000c07e811f07ee19b428e8007000a007400a800100062e0c01084d30032007c4f788ff023e09646cb851f1d5a1d0c711837d054a07341b986171096005c0bd8a2114da03e4695801b00b6037c08080ad1dfd008600180fd07ee19b4368401f801a0074095401996f62e0c00e800d002e023c095401780322df400b4019801a1d1c00f800d1706000c20e83f7096200645bd8b810dde012a00fc01f17060484006401f800600345c188e704fa0f041fb8691187a012a00ecb0b170500260068b7b101200240038d2b1062002c02180ba802f00345c180170241006e0048003000e051c152829b06aa258c3fe8e2300a61d0c3b0873a802f2e0c008c00d00221b3c3668923187a0462008c011001a004c00183f7165a30f45858017001a000c5bd85c70e86201c5968c3d16860a0451280fd017e27d42b8800b0d4e10a41df819316ce041a00bc9ef02460d343bb84a1001a2dec2e3880700161a9c439878a80230e245bd400d800627845c340098436000a003cde501e10016761800180262e1c0008007001a00144504007800e2e0a000c00116fe2e0c5bd80110065001e5bf874700360462000cb8313de004c001804f170e0bbc0da82bf04e2027409482d70106030c10c824d00022c2c004884b10ce100406a88ef03fa03d422a88a1000a00a403b8627007a00445be834f017a0844067833512ae03ac0038b55035a10ec13b81b2800f001c21b400980262e044818b868003000c0098b8705de00045bf8009036a02744e4813f088100065c1800300222e1c00083f70abe0072008cb8700062e0c3a1801080172e0c00b8b7f001600cc5bd401d802622842a3879480372e1c17788668017000c00980150056006c47f83f7069a379400b8b7f170e388c59688a1003a3dcc21c89ef02422d0c5a4800b1562134c5ae8f85080e00842508b7b1a56346c602814700de0a941aa814b12c6007c1dc83c71b2e188c03e863911c604f200fc01716fe04845a48b43121624343a38b2d003e0502010c01300062e1c2888777092a03f2005c003002e2dfc00e8b8700360d341fb890d18a21d1c5968d1b00163e14011814104fa26c4024400b8006004c00a801716fe00740908b49168627bc21c8f73170e006c47f834d1142013401583f718a23794711837d054a002c0128281077219b43bb8b7b1b2e0ff408f87f1082e0e04695849f1d5a04141aa814b09723bfc533826900410096001800b002e2dfc5c3801b07ee24343a38b2d028209f44d880488047000c00989ef170e22841fb82810cda1ddc250811f07c2105c36e89b104ca041445e8a37145a1a5a005c0030026005c5bf801d02422d245a189ef1ee62e1c00d88ff069a0fdc485890d18a21d1c7118b2d080e008c0098015005637941be82a516922d0c21c8b8711420ee41e38d9714ca299c5bd80ef07022afc6958355029601f400540238282007c288877705ce0b8c0998b8102da2dec4f78b8713da1bbc2da829104f600dc14f402192c6034c06e401f800627bc00b8b7f165a12845bd89ed0b86188c2c48576803b005c5bf800300262e1c1e084f707ee00643a38b7b17021bbc025401b802e2dfc3a38b2d0235006600183c102fa1a4200bc003036a2e1c3a18b7d002e13f44e486cd0d9e2e0c3a38b2d1246046a00bc003170e2dec3a18388802b3cd4009c073170d003604c802680072e1c001400580ee0af2001c003000a04dc5bd84fd071100165c1800503861d1c4e44005800a2cb408d400b92c604f2004c013002e06f40524005869a000c0278de5165a37e404e8b831dfe241c62888ff00b23c4c07a801917023ab400d8ae515c2002c5c388a1026e2dec69580b9028e075c15280f301da039c10880bd069e27ec0048d97151e2a240c28b63053619643de85fd0c02298c00682f705ea19b4065805f012a05d40508b4901160e7c10e800501621e0a006cbcd1e6a0f4c288844b013e0fb4201822500ad002e5c380030252000c1a68b8316fa006c572801917020164485890d013a093459683cd0016003400a8061012a0194051839f00821c143e98b7b10761a8410e802d1246082c2da80ed01a214a2005c00300ee0d345c1890711fe2284761804f1bca36a4164800b16fa006c5708ae500323ab45c0805901ea3cd46288eff013a37e433683d31a56149c32c87bd0bfa180400e884b04fa21fc01f8263153e018c30a80670ee100764918b6f010a1f446cb8e2501e608445fe896300ba027c056805b016e037a00dcb83000602745968b870252231c4f781148033000c5c1890712062e1a008cb7f170e0bbc3a38b2d161627bc4338112801f1284057804507b5002600c801d0115000e04480031b5237e468d802b1bca365c52082490012388c5bd8d2b014d00265bf8747001204745c14009801e000c6d480090112007c5c3801b005e0f2c7b9851f1c46) (ReplayFast.packedGroup 0 0xb8700022dec006803317050006001800d003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a000008000008000001000000004000000089000000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a000008000008000001000000004000000089000000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a000008000008000001000000004000000089000000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 84, 87, 91, 122, 156, 183, 207, 229, 231, 234, 243] 0x804a000008000008000001000000004000000089000000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
