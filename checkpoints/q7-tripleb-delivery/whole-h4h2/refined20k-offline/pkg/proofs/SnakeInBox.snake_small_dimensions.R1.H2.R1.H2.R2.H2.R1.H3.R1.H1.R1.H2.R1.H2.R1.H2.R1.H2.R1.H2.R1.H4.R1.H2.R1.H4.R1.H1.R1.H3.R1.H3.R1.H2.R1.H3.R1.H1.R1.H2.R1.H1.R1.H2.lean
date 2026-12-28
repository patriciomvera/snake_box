import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbfd782ee)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xba16c2581b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e879) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6d66234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842f851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee35c5b897)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e234467891)) (.fork (leaf 0xe21b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x102151) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1962ac45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x10c16f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbbd702de)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xce19431823) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da3ac568ab)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635469853)) (.fork (leaf 0x1da1b43584d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcad8e240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2d857) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239434865)) (.fork (leaf 0x1622b45282d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x15623c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e80c)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3945a8a5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x120810)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d44e895)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x1662ac51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a2344580d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c437831) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10b13f) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbdd742e6)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1b2354698c5)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0x122814))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a22c448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c147) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc0d7a2f2)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d236464889)) (.fork (leaf 0xde19c31847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220430841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842e851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec4f89b)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11a804)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b45288d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742d84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c437869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c53867)) (.fork (leaf 0x15224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbcd722e2)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcbd9031e)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16626c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x101163) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x102a03) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b435863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0x10616f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c63867)) (.fork (leaf 0x14624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb9d6c236)) (leaf 0x3642e85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee39c5b8a7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102145) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe1742d81b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232462889)) (.fork (leaf 0xde1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x10aa13) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17e2dc4f897)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda13425845) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5b036)) (.fork (leaf 0x1c22844f899) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1922a444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11d88a)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac33863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023846c8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235469855)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcdd94242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x115197) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45582d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2581b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x20220438861) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e859) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0xea1942a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c4e89b)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21e42c857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be2844f897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b43584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d855) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c43786d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c6584f)) (.fork (leaf 0xde19c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c63867)) (.fork (leaf 0x13224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbc5712e0)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63ac5d8ab)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x130830))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2d84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c45682d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x19623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e88c)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x10116f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb956b236)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631461883)) (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4581b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120890)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf21642a819) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c658c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5702e)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d80a)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619431823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x122894))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b45288d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x13623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc157b2f4)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c658c3)) (.fork (leaf 0xde19c31827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x12622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb8569236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x18e31461883)) (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4768e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1d432845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da39452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb4561234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be33c4f88f)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10613f) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce31c53867)) (.fork (leaf 0x19224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbd5732e4)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121812)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021f42e83d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722644a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b44682d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19626c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x10a16f) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c53867)) (.fork (leaf 0x18624c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba56d236)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2981b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4688b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842f85d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c4f897)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a433865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11e23445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbf57723a)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be35c678c7)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xce595242)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x303461080d5186a31cc3468c1681ab30bc60e8c2d1886315406a8c68874b0e94251cc3d035e042c62843bd835e042c1de84a198aa31ac0408c82893f04b4665449d99ba336c24e81338266333224ec151093332740e381e5091b04b46644151836e12342338c6b02a20ef462b448d98fe119c245cc6518ba31f46398afd18e1119e0a88c5318a205ec22bc14d187105460a683a5187d05360d4842d08ae04e60a6815117b604e222bc079181510b61cc8c1a883736340768d8e8833371c0758dc8882f37541958dd6881b3a2c4bb8e8c880f3bb427e8eee879f3c5452d8f12879b3cd407f8f36877f3cf40828f3e877b0e940d6cc43035a0e640ba8c1e874b06ac1d1807903350e8e1cc8c1c874308fc55e4399982a023460b439180e601aa1c7cabf072a0b6c1eb436d8df21da21b4c0df06460b74169435f941a27fa1aec43f06310d3632e85d70ba50d16382808d047d0d0e17b83418cb6197405c433d83f20cf4445832e867b0b1c465432f83f202e218cc8ab084d0c4e3b38307011e0302183c76301561d9a182c38d070602f201dcabd00760c0e04280bc82cf0e9c0b3424984922af217bc6a901460bbe35980c085db2b9c11242eb849e045411342d9825e08fa163c8a7115202e2162c489090e02da15fc4e509da2b22051c6a901461a9201dc23f048a00ec15dc25101790ae676689cb1d9d0ade2ba8548856b00cc05e42ad9e36160478e42a38ac60f3a13fccf91a1d09de6a282551a8d09ae35a86b7048109a62ac822484c73bfc0788f0084c339742028e5e84bf38bc722425d9d2e03bc74c424b9e3e092a11bc2371e51092e11b8f2683f71c7c37f81fa848329cc5348aca847b25dc10e42379e4603cc79242358f561ea405c41ff91ea07fa115ca99155908763528b630d4d082e428865f0d49080659f842683ff23cc05c41fd8ec62dbc3b241fb81ba1e6c37186da83f31bfc3b141f788060ffc05e41f59156232a0f9c39f073602da0f8c32702f907be7a28f5483db050c6d341eb828636920f4c1431b45079e0a18da0824f049c65e41e5824e32ea0f1c127197107860938cb683bf049c65a413b827632ba0e3c13b1959071609d8caa838304ec65441b98276329a0a0c141192106de0a08c8e836b050464641b38282322a0d8c141191106be0408c80835b05dc61741ab82ee30b20d4c1771855067e0bb8c28833704f4606414d829a2ff20cac14d17f505460a88bee82f305445f6413997be05e409c8bd0832305e45e6418f911e26e20bec437084d059e1d580b682b736e44488dba8287366c06f8d9c804b0d44012835880f330146038079157d02360468abc8283321406e8c868277328c65287048267324c5818c94825b32fc0ad8cc0824f32c40748cb2821731cc6388afb1891035606a8c5c810302046368c5d023e02040ba817718da042c60f8c2f188202040bb813d18da042c6378c5518ae312461e8c2d02fa307208fcc3315f230d2085cc5d182a2bb460b4081831e02040bb8c3102ea308c0b38c13029a300c0968127026604ec0a0811f02163d4c7a88b928217042c5d0411f823e2eba0a0c141177104ee09d8bc6826704cc5eb4127824e2f9a096c14317e902060bb8175027a05340a88c45188e30d46178c21181e2ff45f78191027204b45e78bd117962efc0408bbc83232f7c5ed418f82ee05d409e8c5918b631240bd8c41185e30840becc0d180a2b94603417b989230cc5798c3482f305e45dd80d7177905e60968bbe82ef30940738c2682eb04f40b38c10827b05d40bb813d17c22f6a0bbc15117e105d60a68bfe82cf059c0a8814317e5059e0a68c0082a32fa40728bea829b2fdc06d8bf88287049c09e8be4824f04cc0938bd4826704ec0998bc48277050409d8bb6828305040a18f511e9e2e420a1c10b173d050608f8bac827b049c09c8bd2824f04cc0938bc2826704ec0998bb4827704ec09e8f4f1e9a2e3a09ec10b173904ee08f8baa8273049c0968bc0824f04cc0938bb2826704cc09c8f4d1e962e3209cc10b173504ce08f8ba8825b049c5d8812d02663d247a38b888267042c5cb412d823e2e92093c127025a3d2c7a48b8a825b042c5cc4127974e047e55b8ba282172acc5ca410580122d4400540ff80122d3c00540f380122d3400540f180122d2c00540ef80122d0c00540ed80122c9400540eb800a2b6c00340e9800a2b6400340e7800a2b5c00340e5800a2b5400340df80022b4c00140dd80022b4400140db80022b3c00140d780022b3400140c195722ad456340bd956e2acc56240b9956a2ae456140b795662adc56040b3913e001a057c895000d02b6388800681571c2c00340a98dae000a051c647000d0256305800281231824001408f8c0a001a043c603000d02062e0800280e3001c2de800480db001c2dd800480cb001c2dc800480bf001c2db800480bb001c2da800480af001c2d9800480ab000c2d8800080a3000c2d68000809b000c2d580008097000c2d48000808f000c2d380008087050c00240418282001201dc13d000900ce09d8004804f04e4002402580be0012011c05d000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xefc03c85f0879b01e41df83cc8bdb0efc03c85ec879f0efc03c83ce829b0efc03c814c8f8f03542df47c59dee17aa131cef704c516c677b85b08b3f3bdc2cf47bf9dee16a22f1cea30bc51ef675185e08f770584206459182c239f42c847a79d463a9a3d2cea31d511e8e097853e8f4320d43c84023830a008c0c5479f82d205ac05b479784ee354a3cac05f05ed1e4e060868f110a26ea3c8c8510e6e20ba3c7c2ab04891e361918329016d1e2e1ef83e107411de6619866118691db634789bc8ec31a3c4cf475f82ca1d7615282828e533b343948ece8e730c9c2dec43f0403080421440d5877e16f406a872f8e0e337a06ac45701a90efe649811d192901e61df803900f11cae28e8ccc8e5327944f180c08c9306ec32447278d6a1adc565471382ea1a72223c447157d1bde15286f68e2329d4115470b9bd637fa383ccf3038633d2381ceb11d811c062da85b88dfb395473446fb9b520ba46d546f782ca09ea21dc43b084d1bce6918d388dcf02ec21d842a8dc709ec58782808daf20dc36a42e985d22afa36ac721105d1b4e0c38b0103190b9655f82e507fe0f5a363cabd049e049433746ab811a022c35246a390ee21fc2a5469d9196233c05783128d331cdc4fd4697957a094404282428d2b267c05989988d1f271c4e480c08d1b06fc33ec0350ab519ee57383d48cdf2af42948aef0491194e3968a0d1409146e23a851a8c9f0bf42a04649822e062a323c2df0a8118f60dd81bf03ed18ee2428483016d18e60dd81bf017918d60628451086118ce17384f906a118be23d84c38aa6152219cc72d09850cde19b8339016d18b67578ec28b173a94741858a8c2b3984739460f9c723932305ce111c4d169e6f38dfa8b47168c2d346099a96357a302cd4b1ac917c62f88d348c07347c69a45f99a3e34ea2f6c5ed1a1d17de6688cea879b0f3467245f599a233922f8c5f10be7101c69045f18bda077e0ef8d108bdb0f3c0dcc1b919f50f3e1e681b18362339a1e6c14d025b04b4669414d829a06460c883cd18c5098e13183ce8b5716ac1e745b184c616c22f5c5ab0b6117a67648edc8bcf3b2c76d45e59d923b6a2f1ceab1d7517867558eb88bbf39ec2c845d39cb239ba2e8ce591cd9173e7178e468b9b382470e45cb9c12387a0f4cd6b03d117266b681e88b8f35046ab45c19a8635622dfcd171a55035606a8d068b7b0354682414d8b76053461d45bb986e313a0f7cf2d03dd16e679581ee8b6f3cb479845b59e563cc20a8c15119dd115e0a88cec81ab054406a8cf08383070466a41518b6a12340f281c708ae054464f45b5838233622d9c1c119ad07be79781ee846f3c8411b43cf9e220f3a2d8cf0f079d142678685088b5b3c2c28442639dd6098a2d5cee904c5167e773859e8b533b942cf459b9dc216722c8ce890b351036743859084bb3a1412e840d1d21097612e8e9c8b0b36dc2c245199b6a14620f6cdb303d9169e6d781ea83d335f40f441e79af6079a0f0cd7903c1168e6ba81c4880f34340efccf70373338c0d8c12d199d064663b8190825b101c09681df0372325c63a81b0825b04b4661440798be0f3661b8c4a80f32f2c03c43bf979201e20f7c1ef077e0f3479d43bf877e3d0a0f7c1ef080e0f3479c4407877e3d02131c2631dfa101c77a426384c63c1a2cfc59f1df6101c779459f84c63c122cec59d1df2101c778459d84c63c0a2cdc59b081a3a522cdc25d1d4116462c8840d1d25164612e8e9e8b17162c2068e8e8b17097474d45858b0a162c0ad8dc48b1710646e94585882e378228cc5190b0a056c6e145858832374228cc4171bbd07b60f6851902b6370228cc4191b9d07b620b8ddc83d707ac0f6815b1b7d07b620c8dcc83d7105c6ed41e983da07a42668d8a83d3106c6cc41e783d6079c2668d8883cf106c6cb41e183d207842668d8683c3106c6ca41c583ce07142668d84838b106c6c941c1832a078c22b81b3993607120cac12d198d06460c881e1038206cc64c4191825a331203cc19f073201e40bcc19502f2064428c457f8dce1e6c29e41619d02110473f410781ba0584095810686db1dc41b6406f81b601bc03544b9886e12e22bbc0dd08e2044408342ed849e045417682ea8adf035c1a6422b820a08aa2b3c43d01fe13ac2c8455b830e2bfc0c4454f90ba04144ba8aac814f039c053454b81be21ca2a3c0ff0b21150606f82d28a7f037408343d187a22afa1e9c3d3157d0f5e1eb8abe87ab0f5455f453d81ba1b6a121c243157909161228abc8a53091c55e4457836a115c283cc7b08cf31c435c8c7288af141c2338c5d0a52119c62e85070162115c6278c37033e0e6403c8531832a05e428c819117922b7c5e545299892313408f8456816330cc0588c348a3b33cc3bc8cf48a3711dc05b451997b62f72233c46718c90f3e1e78f188a130f3c78b450788ce319a03cc07918110e661cc8c188a0b0c9c19589fa89b7031c1c8c0db073e0e42266cd81055635fa261ca0d140112ee55f81f7157e0e4c21b83d689730e4c21544af88562cc421244ad8afa0e8224ec7290e5e02e2155c2ab15790ef6149827c874b1cfc3a080b882ef035c2e941758e761ccc05c413d88020ff456440d5893a127c093813b02a232840a083bd074a0206040813d02ea05dc6408c71190630cc0bd80d5186a31cc3378c0681ab) (ReplayFast.packedGroup 6 0x111a172cabf07260b92086c10d13592e6617482e71341130e1ce84c2972f0a942564b95851a0a1a58dc0851635211e01d8027108d115e01c868a8383115c679815103822c566668b1519e92d460b38b5096cb0e945b249ab906a26aa3d0c7990f412de641b8b789727011c55743d387a62afa36bc65f0dad2e462778ad8970f29145c38a40927b11dc49e401b8036005c33d4b8f8042007433d4b8d8e4a0d7a5c5cabf05c20ffc1ea4b8981120e425aec29116b9294604684ac91ff294447f42a3957e0b9c1514b8385aa23da3d0ca9f0f412e0610e863106251c46429871096f30a743af4b759106233446d835896e30bbc06086310d590f4e03a840307a52dbe54f879085db0a341764b6d9122223c1f94b6b8e0a0e825b2c2c710d92d861fa8977119512b655e813109591b5e42886d696bb15842b34b5784be1742553caa715792d566a78b2096a32b5c05b4b4f9c322caa5a6c62d16152d2e2748b49851a046c0c54b47965e07ba5a1c88f13952cf61528b16967320a4701448182aa120259bc557072e0ada596cb2d0b712cd670c8b228be317242f84b3183d217c2597ca6d0b6d2cb653685b49657285c2e74b25942e390a591ca171c81115e22b8a2882a305445144b219ad2079a58eccff14492a8e2c08abc91f72a7c551489f953e21aa423c89f15791f2e0238846871f0e3c55f42d785ae23ea03cc0790f952c6e03a80a6931b353c4c64b198dfe231a58bc28d05052abe4478aae954f15d4553457f8dfe15fa544c2ef15120bda589c27f0bf101e603c8b0f84ee1822585ced71da629ee3df859b14f52c0e70b8a4a96032b144db88ca95fb2ba43e54ae78fce09f219ecac515ce0cf257dc9c715f322144df4af380e2017c036879295db22f455e4aeb8df63b12574cad30c1129f67058e0d118629f2573c17515cb222c4654ae394961fa43ea4ae181760ef256fcd6703cd2b6e67e8a2495b313f45004ad78f1a193a56ace1514952b4e13f860295a3114406284ae959f166c566c50914bd2b1e1c9842e958b229c16386ff10b12b0e70a8a4b1c792b066798cf50cf62aee0738a8c8fa70a343e947c99ac61f2255ac35915c20d5a540ca9f0ca521b643680b902ed22de5408971116d2ac62d38a70955f0b1c4e54aa78d8e00ea552c1130a7d2a8e11a8790953b221446d88cc952f232c05782f694f7098c2848a7a952b017403286ed0ec12a363bf878701812a1e54380a9118d1206087848093570a7441b89aa95132d7c3574a8792e21a940488a81858e2a02542c10f0a7d2a0e1c981f0950325c405187f0888f111c3434a7f85160a7c1414a7d91b6030253dca6d14be1c0253bc5ad14bd0f3e6848779079d29c643b860a8b9f21dc2e7425f90ee097a03cc7791a1201e21e6c779079909fe684827e8f8f34243e340d59a120354537cd171a5929b6156823694bf0ab41254a4b90ee38aa514cd091a2928966848d12942f21dc7164a15953e1ea43d582c7074a28124ecc6f9139224da223c44706a1272e4b888ca935b048429f49ab822a06340218224931f028c34e498d8c0a1f224b7c63b0a9125ae3f48df6855b0ab455e4797957a34c469e879692a702ec21f842692a31f6c762494f85da0aec05e8075044d24f60898106829b1de4233814c926f26ec5c089bc9267382c1828e0c92631f24496cd4f1ac524a670587ff1c19241e09785768f9320ac3e447cb90561f2a0f3c82b03cd172641585c883d320ac0f448ff94961c9a47dc39511ef0bc42a048eb8a3600ce27384de804f00cc013818a91b30e7421b831891af0a9413d48c98de214f4056876e918f015402888589187382c4728e0c917b09dc6a748b78c6e1a92458c253049a2b22455c79b0f3a02e244fc66f049e00ea415cd71053a35ba0a8c82b02a2225643f8ce882a30544680487f99e633d458b8cde90ef388c1d68e2090e7296c1e9448189021e8a436c6670cd202e2435c2351491216e21b82e70049213e1c9844d063a213a42cc1750ec5211e026884690af0a3c05d827c909f10dc217473981761ce2426c47f09021fca425c22515ce089a423c49d0add0f5655f83d515ce0f5a2e0c5c11a7a34c2420c0870d5920b62c885e28f9307843e4445788ae3402415c1511a05178e3d285e28df71e9475b45f18be21bec2c2c5851be920a62f88df0904717c46f747f3818e1fca410c28f05011e8632f87a08f2b01743ca47ff91b60c1447287ce8e2325bc38847fd88de0e9c17e83688ff716cc2fb47f9818a10aa3fbc0c9084d1fd673b87ba8fe7032405b40d38176034a3f8c8cb11121c4a3f7c2ab0dc51fb6261862f08f202da2f6c7cd0f790f3e1e785ed0fd709fc39747a79cca09763d38e7504b91fa67058b391c19185630a858a831b0634570818a8fcf054c0ab80b68fcb05d44fd47e38dde1f8650689988fbf031c19b422b90ba08aa15dc24f05751f7655e857d05b11f6e3d28eb48fb30fd459683f2856b062c01182b48faf073c0e9813c8fab37dc70b8de30b4d19ee6798cf5039a075405e438f872a0b6c33d838e85df1ac417747d382361f460188157030910ee0f9843a8f9f03a406045ab9dee16aa3e6c1610bbd162e75181610b15166e77b859a84bb058412e45b3877e16ca3e5c6fb0b451f2637d81ec8be31bec28c4457877e115a0e0c3bf038105461df815080f3))) (q (q (ReplayFast.packedGroup 6 0x5bc117c39307b905be71a8c490b66346c0a88bd50f2e356c56f8d23073e31742338cdf079a0f3c5ef828d157e10dc73887c717de097c134816f073e25c4117832b0646272c467888312621cf40a98b810fe61fba117c39f051a2afc21b839b0cc2031c1c9842f07c60e3c3f987e706b60a0a0b7ce4904c22f1c1c98be70dfa1fd4416816f06560c8c5c68abd05da2e2406384230fe61f9c0878b17109606344a7833f055208c411784fb0fad05be55f8393086e2f1c1cf828d1ce2356c100842f178a1984063844f08922af41768afd05562c5c3f382db071e2ad40b783df03ee0f841c484fb16e92bf655e8abf04c23b7c71a8df71a36028c3ca86a90e521ae458d89290cf602f457e803515c638f472887a70bce38d455f8de30c662ac4756860f1d622d325c4cb89177d0cfe55f8023067e06125bac8b10f1d24c6146827d162e19843f9835b81ba0afe15588b682df0d44012816e84d3056419384ef157e2d741cf828d086e39c46ad8e351bee346c21c8e4904c22a0c5e383930ba2198406380c9085e2f142278449157a34c413b82ed162e29fc5288d3912620aac15f8bdf01461e543548ebd0dfa1ca435c87f5163620b433d80bd0bca2bf401a8ae31c7a39443d38aeb1dae2e7c5968a770b3e3b4c7608eb11d5a0d6c08d838904d10f3e55e87c917ae1cac1e74439851a10dc4b8827d162e198415588b7150e037439988c90fe62a2416d8b74873f038455f433f83ee0cfc1ea416f82de253a070c0c508720c8c3718bbf09b60e7c07084ae887303141cdc437001a109c1cd8bbe857f0e4c330843902b21204426857d0fbe1fcc17e8bad08020ff415f8bbd09bd2d365f6861516992fde1c987f897ab16cc5ea4bf594ee2d1a5f9cedf0f7d2fc653b8b2c97d33ac45f44bef9bc607022f3c6fb0bcd2fb637d8ec697d71f6c2f34be98fb63b1a5f3ce550ba52f465e885c08f8b3c243e24b9f9e1216c253bcf0914ed2d863ec8b6089db00545cf43cf8ff60f3a21cc4ed08711fee0a687fa86b713e41ad4be585de111a1eec1f1064e10dc5e282d687af2afc16f864707ba0f5a06ac0d50b8d1fe622887f896c32db45b04ae39bda37fc5714be38042007c4994be180da01c453e4bdf9bc6208a5eeca9f14012f5e5898bd697b7158471e4bd995aa20a2411cdeb10462f4a31ac327086e18d23ebc7d707e92bf655e8d3104ee2bf25ebc27712610d6e173835a97ab05345d9cbb319992f4e59a8b23177325ac6ff414d829a2b6c58e887f17712cf60a58b3c96632f4c3cb4269959222c413447c78f8e2cc2591ce1b164520a670d8b24904720a470241c190462eea06ac1c101a905460a88d2697a705446944bd182a203521e7c3cf0bf12f3e1e786028ff70f3c692414d829a1fea2d9c14d0b652e7e0098b9e97871f9c5e14b9380962e4a598c5c117822cc22e3cabd1a6209dc2e347cb91521f2a5e6ca9f06712f1e55f839317152b8e5718ad4963709442018b1a801b004400681f302f9158656a8b0312d6169a21cc561053610e42a34bc592ee10ba5e1c907016d0b6655e857305b12ece66f851d17652f063cb8ade977f0a345734bbd89fe142c5644bbb8b9617344b58e02977305342fa47c995da1f225d9cce915b52eb61fc83f312ee1aac55e42d78e6e2eb4062866d10a21e5416b86a901462ecc5dbcbaf142a2dbc41c888504d62cdc0604bb3818a19b442880a3175a1e545d98bb58eda2bec37f86f906852ece5d980c50416023413a884d157e2e9c3ee4bb3975a0314428866d0e6e2a7c34c820b140222a43548a07046a2ebc115887311fe227c04a80b901ba23243f982f715f62afc5d8c483174d2ebe5038a0b04d52eb644582d6966f1be43be876e94a30b1459b48738a9e23fc52242d78cda031442882d70f160b5c352c0c50e6e09d4352478b897626ec43946a590a2082c3b18a5085af031416b84ab84ea2af435284ab068a082a352c0c504ea19b44288795157a028c352868f068a2a8c4df42d784ea19b43c584bb157a031416b8ba990a22ea410542d785ae2eae42887370ec52ea61a28aa3137e21ce4e382f68f170b5c39b827910a21d8c3828a85174e2afa25dc9c90df226ea16bc4bb04f209d454f82d7157a2ea4095853f0cde0474329832b157e0e4c21b842f0f160f5417488730fc12ea616b87f3153e283406f8a150dad21ce1038872974f031c0648b9f0fe50b5e13a82d717472e9413c826f17462a1406380c90fe61e340b38b82974b19bc1288abc974719bc54f8639031a010405e8035030e2e4439b42d78e0a09e413a826f153e2af4098812b137626e457987f313922a8c5d0881f06462e4455f82db086e009416b88469743031433682f6973f0b6c5a849ad89fa2834346475b8dde1d6a25dc0c7135a209441384bb173b1ea43d580c90a362e6e16389fa935b1cdc06484bb018e146c13c827504de26b427c8a9f157e0e4c173843713f60cac01281f707a926b654f86d70042006454f8abd13560aec013c0270cdd18f627c863c897712ec369c32b064e192654f86988c7b192431e81f7006a1b4a4d5c4fd09ce280225dcabf05ce09e421b84f910b60d4401c89ad13561ea45b28abd0ac6037c3f9810d097526ae13782790cda26aa4d6c26f04f219b43d589ab953e1e4455f82e70ac620dc4d584f90236008c25d444788ae) (ReplayFast.packedGroup 6 0x25e04c80048127025c002407981260012034c0690001019e033800080c7018c002406180c2001202dc05b0009016602c800480a7014c00240298052000203bc1510e722afc1c9807900ee2b8403b8079017605bc1ae869880ef054c0ab80770e7a01e455f81f30a0a254a03bc079157e01dc2228037153e02ec069815702a610ec0f9878d0dce01bc410808d01b20aac11e40d3851e034a0b7ca9f10ad0546174815102de2afc03c822f04272cf455e4151957e01e41178327072610dc1e9800d0fee2f1c17284e705ce158c28d83d105460f5c10982170f3e02dc1418aa502a20aac38281fd05690b9603c8159157e01e419f822f14b22a0c330832707a625dc21b8abd162e2cf415580a30f2a1a3c0e08a9517320bdc54e8ab4838327bc4f8898e82a32af40a887cb00f206660b283e316f224f43f988d71502229c47d415180f20536193816509ce1f4c5a5819d033223ac0638b9480f301e45e68abd167a0e3a03cc079157e0e4c5684079957a0e3c1e68b3d153e1c441c78079157a2cf41e68a9f1a3634c46248ccd029a1bcc13b87c7131a378c2d981510f2e2d5471a882307ba17c40e08abf086e39c472487c9072624c43fa882d109e052c3ad83d505c90f3655e838f167a2a7c55e8abf086e0e745c5838f167a1cdc55e838f14020a94553814b13590e3e03c816f05d3213c55f40798f422af459e807885cb3af45e84079957e01e441e8725157a213c21b839317ee07fc1b682e505ce13e40fd835f06560b1c5e28ab50c362a745f242e5957e0e4c21b8b8d06562f1452c8a0d0e4a18f4377883d133e1a543f1868f05ee0bbc17486210556111c16cc173162d01e655f8abd00f207fe4278661097225dc32d865d067901e603c8abf01ab10dc42783930ff225c45ba888f16862e4c15588cd03ea229c18c83d301aa22ac0ff40d587d60fb44b882d909da2dac4ec8793031e2504420407999be035462485b317aa2cc46ad8adf157e213c3fd82611c9238d45ab8393086e39c46668abd0ff21fdc233842317be1f243fa882d00f20f34172839f1ca21e9c5c38ebd079e0b5c25c831901b625dc31a8ae5160101e67388abf109e356c62485b317aa2cc456f8e35086e0e4c3fc8ccd08ce108c5ef87c90fea337c06a87fb04c239245ab882d1d5a0ae45f58c5d1a622af437b838f058e01e437b8abf109e0e3c16384c314721f946f18ae507c225dc06384b88987378c37b8abf109e0e3c163843707261fe42618abf109e37dc21b83930ff2356c666846708461c2c7388c490b662f545988adf1c6a2f7c3e487f519be03543fd82611c922d5c4168ead05722fac62e87f7157a34c43518ae512ee12e40638b3917c62f5a261c17507c2031c25c863512ee0c1c5a64079972e25bc3d38b2d1ca229dc1cf8acf00f2254400d8b8f1d7a07dc2be8bc716c2021433d42e588ce31746668cdf1a622af462482e500f10f36427843707261fe43fb8575098618bc3f684790fe6036c25c88d90c6a25dc57283cc87c32afc4278df7086e0e4c3fc8d5b199a119c211870b1ce231242d98bd516622b7c71a8bdf0f921fd466f80d50ff609847248b57105a3ab415c8beb18ba1fdc6988bdd15790e3e7388abf109e356c62485b317aa2cc456f8e35086e0e4c3fc8ccd08ce108c5ef87c90fea337c06a87fb04c239245ab882d1d5a0ae45f58c5d0fee34c455e80db071e036c7388abf109e356c62485b317aa2cc456f8e35086e0e4c3fc8ccd08ce108c5ef87c90fea337c06a87fb04c239245ab882d1d5a0ae45f58c5d0fee37dc6988abd1bc61c2c5ee438f972e25bc3d38b2d1ca229dc1cf8acf00f2254400d8b8f1d7a07dc5e3838f0cf602dc09783e097bb2ce45f18be117af2b0403c8bdb1ca21e9c5f48acf15fa3b4c38182691d791fde19487f696732af455f83930aea1fb47568e7119be035462485b317aa2cc46ad8adf109e1fec1308e491bee10dc3fc8ccd08ce108c59c884b0bda0ae43858bd90f921fd45f58ac31ca21fbe3d38be9159e2bf476987031d7a18ec3f74b979d5a0ae45cb4b8795d617a415c8b8697a33ab415c8bcf92a22fac5de439f9bee0e7a5dec96f159e2fd25cbcbeb17d22e1e4b78acf17e12dd658c88b6867b18d437182a506792c0658088588c6b0aac42886e289db019431a42d98192031c31d84ed07da0b643f94b4d858e2a5c4674afd8b562b1c5964acf9dae2fca563cedf159d25be76f87c48b573b7c2d5493184be2f9a425cb4f0ba113b600784ec8ff717c45f747ef8ae21f5e2ab85488e23214432f87370d321c445ee8971114e22a450386a9046a23fc5c3463d907a18f2006c0c700191d6e55e88510cbe08bc3d08737086e1d6c4fd86ab06560e4c5e2475b957a05bc5cb463d8eea176c3ad43d585ce0a3431e83d483ff29e452c86f703fe290a3e4ce4904c21bf23e3cc4918ba119c5e744239a62312462e87fb08450b9600d8b8f05c91bde399857e8c6b015c036835a884734e43e443e38cc2197c37b43e1957a15f434b43d3886e2b1a172cabf0726158c1e982e501790f4655f856300ea100c1c983d087bb05445e843cf818e032416b43cd81461c4a1cfcae31c790d6e0608b710c6219843f7821c85af1ff45e142698aae15cc1ce896e82df05bc55f8269153e1a64195843707262f1416b8200867f0e4c31a4269957e)) (q (ReplayFast.packedGroup 6 0x186606d86190c2503fe07f8a93155110ae4bb842a9443037c59c4a1b887e2c7a4c0c0db157d250606d865b157d1b2601a8a1a8d8b0b6c43e8a57123901ae06d808900d5049655e81250d911b0e4e189c50d8a1b0a432c663128121564bb88989047036c437471d820a215236dca0913fd12c617e82ff137d08fe55e84b1096e08fa32cc0dd0db5195e06e88228b33144408284530b3118fe3428b5b0d15189613e8b110501181e31280e71016257c32c40ed81da2192078c0f1144114ee0798a90826b1c1409a4531811a18fa283c0e50c0d03be077898088d303bc234433581d21c72161c0db00d500ae06b802a828f03a40a341b581e214ea0d6c0ed058505ee07f8aa8823f036c30940b1836a141c32b817b18ba047c0bd8c5d0cae02c40d68c4f186e067c1cc84a30a61047e6248c4d023e06b2198c2a7050d030e1988335016d02fe06180bf016d2bc641a86270d0d01ee314807a95bb0e4c0fb83d894ab04142cc46c18ee21b02527c767060e1dd4060494d92ae257c565417b82f6319232bc17b18cd128e32b8c0880c700d403183528943094412780bd05c625fc1ac449f957a022c15883a08933088c58282268917046408082248897382c1be8e0c886739744a68e5e85970d441658352885b1e1c0ea80c101d602f21d1cd551a7234c2123c9591595075e2128af1085d06de1ac8add06a906be3fd8548835729545278aca83372af41268246828310cc225842e8277056458b41338a2a053c26f412789ca075c0c3410b82b209f2040c133093e049c09d81a91942050408580810336128a085c1af021606ac250413399ba336c0998499035306dc1d1817b18d606a40d58c56874731fc245817b8352314c628817b035b04e461c41a98272066c61f4139835210b409c8657181506ae0d6819b83560e8c32b819a96f3381470c8e1b17712dd606080e701792ce617c833105a52cc65498a0f13f92c7e22086230d0d237646e80c0960317fc2f8899a957f23bc30e861295731a443434ab790f626842e28ab38bfe23322d0c6230cba24742d080b8955b188c06d88ef0c5621ba263cecd098e3b3a555c5c30b662a6e48c8b8512412a3e4ce8b7d133d2a2e22f84650d4d09660eb8ac884af2af4123823f010a02f412c8257159129ae55e857d0076287e55e81290d91287672e8e5f12c1286e0ea818281eb1ae407a4a19947e2e1452249d780f2024c11042c187de0b041fa49d582b213bc0c345358a6a02b43b249d1818a1154214497f849a093c12980bd06fe25fc56449cd94ae291a15ec2bd017913ae27184eb159126b621f84410d1126360a781150376062a4bfc4e307020d624beca5712351b2e48f8b7d1241154e2a984730a911b2612782468d8b1b243658aca8d8727244e289c3138e030436186c5159525ee4ae896301811b464ae895912c603043c08aca8d9f1b3c3688aca92831874341493d848226fa449c851112523c644289bb139a274456548a58e3e07e2338c6730ce21aba451c6ff1371228637c80c08643117c190489d9d9a3b3c4ea89d70181226e5218b7b148d22661d48424912f222c4dd4893906e197c54f872d046a20ba431c24110c521c64e289c31595217e428885f04f5215654d8a7310aa2ab2437c65b0c2521a637580c090cf1dcc3bb8aca898b3b342628ece90c726e42e289bc90c31c9450246818d062d8c340471b94d629d45654321800e030218dc321063602da196c32d0e3521063cd8a5d1481208e38f86da8eb7251c3ad47fb87660ed405b47c78bf6247c3adc94b01811c6e19280b68db71bfc36d4719957a15d4044823e8e2f2c7c3e1471590f6271c4cd471187620ebc05b45fb923617ec48f470f85b60d42386c37506f602f20a1c1431b3d18fe55c863e826b2adc09a407b956601ea024cab700911c2652e86270f851b9e53c818e8db323c422884248d831be43b546bf8d7e1b0456540fb81f602da32bcc05180e18a2005caab00151956547800a8ca32a2c005464d943e002a325ca1d0015191650d800a8c5f2864005461192fe002a306c97d001518064bd800a800f229400345ff9146001a2fec8a1000d17ee44e80068be3226c00345c59132001a2e1c897000d16ce4498006800721c400145af90de000a2d2c8690005168643380028b2f218c005459590c2002a2c9c71b000d163e38c80068b131c5c00345878e2a001a29cc70f000d14de38680068a6b1c2400345338db2000a261c657000d119632a800688c7194400344618c9a001a22fc64b000d111e3228006888b1844001443b8c1a000a211c601000d0fb62ff800687d717f400343e18bf6001a1eec5c500050f5e2e180028003000c2d78000801300242d2800a87ab00242d0800a87a3165c00443cd8b2a00221c7c59300110d762c78008862f162400443158b0e0022188c53900110c3e29b8008861b14d4004430b8a660022184c46500110ba6231800885cb118400442d188be0022002c31700090b3e18a8004859b0c4400242cb861e0012164c30d00090b061858004857b0c2400242a385a20002117c2cf0001085e166800082a30b2c00041458592000209fc2c10011040e15e80088203051400240fd827e001207dc10300010366080800081a703f400040a581f60002050c0a50009027e0508004813b027c002409b813a001204cc09b0009) (ReplayFast.packedGroup 6 0x14dc3b44107911a152a052c0a5020e2af2627ca79149130264248c0889c313845ee445b88b6022c1f740fd830a03f40c342e185c20d62550c39505fa2a82626c00501791b5642886d4989719843434b338aaa30321abc34f16660d5a60dca5d1835303e60c891c82c33bdc0b08ea31c3638b470a8c0e881b3bdc0b08ea3081916a677b85a8899b3bdc2664abf877e2afa2d1cbef0b45050e1df8bef02f2050c70041ed97de07b20d9c3bf02f206cc6b2451997de14620d4c3bf035106561df819481630efc05841eb82f22fbc1df81eb1c99056e1df8bef02f2056a0efc3bf02f2077a1ccc17917de0efc1cc41c582f20efc5f781c51c4d04b60bc83bf0259078e1df817903c5311e0bc83bf0366357a0dcc3bf02f206e20d8c3bf02f206c209cc3bf02f204e22dfc0810b7d079604081e488370efc5f781790835198e33186650171311605b816705fa0fba0b1c15f02c602da621c65d0e7605da620c73d173530fe3cc875d957a1d7261ec4f9030a00dc01c86809873175c2ec84e9187120365038a0b159520264068809018130ee226842488d3309c2348ac8987305640c24c3792ce05ea61ac8ed11de02e2619ca57148530c6705858d1c191026204841115912fd65fa88d0877b054c1de4c2f811a2af42c08244985b071c05c4c2b85723b5a614c87b0181309e1bb837915910f2e43e83cb0c52246a612c2a5050916b611b85ad0496308a312c0bb051e1892397c64b0da1071e52b819f90f22662040c3bf038e1cbc0d4808082f3067c01c817898473ccc0f74c2182b2143628684de805f00bc27482e98236061201ec963123100b601e802d00550b4617482d107e9307e180844d07f1307635983ed0d112d665ac8684983721f4313891a98332d6c4914c178bfa17c448e450f8a1e137a5fdc44d17f5305644789c098271ad441d868a8dbf02e40ba86f10dbd0bee17d8540982300c40154a8b8ee21af637c87648d771af435d8aca88c3118454541d7889a075a607ce2b081b390c72a840c981b15cc2a44c0b8ee20302604c7730ecd301e05b80dd0171301676b8ed9098a3af4760487590ea152a1c6c38d069d15762af854688c3118422386a689ef13dc2ae8546980727dc52049e59d9a27947674c019cba105472f4b418afa0c041f78b4107f52ffe37c89bd0b1e1daa5feccf30f0e33d25bfc11b043d25ee2aa85488dbb39744bd8e5e8bc3117c223891e88c7248c231891a8bbf233c5bf88d0898333cc3bf8cf4897f130425f45b98dba14f2206cb050b3a177c73b85e1081a16e25fdc977119d2a2e545891e97f314f405c46df81721b7c29e4bf580be015c1894bef9b5221f46d54be5854e09ea2f5ca09141e2b2a2dcc5e51d5216a42daceb51d8a3b5a2d4c5eb0b5208dc2d685b5049616e225fc4bf15911c7e38f87230171187e30f811e8b0f26642c389a096bf1abc5af86a897bf13a40994bdd8a02137a5ebc627107a1a0a5eac73d07792f2e47188df15952c7e35583ee91bb10fc3588b1e900b2014404880d17952016402880d101e202446e8aca979723840604bc9940e280a583c4ef006e0d42419c243160e091239ac0b90e6a05da36ac8330da92f1e0b4816b02cd2ae630e8ab910451cd639a8731017105560aa80b697331ddc3b3408781461aa4043868e8e9b0a9414347478e8e1d344cc4b958ece1ddc3b9824088e3119426180ec85ff150451082ff119511be238846f016d21be05b8148816b0eac05a886e8293043c0a4853e96530d4c5948356972703a40fb4b8b8c461ac43434b7d8dda03025bac5750b0228fa59cc0b7020d2c363158618955315d455e4aa185b615024bcc12b0a7d23d60c18b0d030921be044806e8ccf00d40df81888c870a6408781848c83295c52045f38cce047a2d7c8890a9516767348e6b04c239447198e3c899b3b442ce44a39d5e3afa20dc1eb1ca5106671c8e52882f379c70041df83be34d20dcc1b91a1d04b60968ce4880f0e645548e62873307ac2668e4e83d707ac2518e3a83d7071420d8e28838b056c20c8e1282b7050c20b8dfc8287056c0e281eb028636c20adc15b1bd107160f181c5080e35da0f1c1b3073235820d9c1b303c635320d9c1df036634da0efc5f30372077a2d0c06d00ca2a2c17b865b068616bc2d041b9837206c60d8812d827204b22c6c38d11b623941c18b74885b1dfc0e6842c8b0723d430d80db0f3a18dc437445d92f2190a0edcaa10c8103e622e80f880ff117403f404f88ba013a09bc583026d01f62c1807c832316340ed413982720642588cecb1db92c1672d8e6e8b77396c736448d9c6239120f2cd191a5902060408d06838f020468241398b7604e461d40b1816233ba0d4c0b119d90206058808119e106560ca8cd481632c1424681e5038e02c40d48c9e960b065466c4abf832a335a2cecee30b392aa672584cd9c6e128e712841b9c1e10666fc84179bca056e0a18417083236b40ad8dbc883310646e54417882e37620a1c4070286106c6b984cd1b05106e20d8d90880f35741cccd4903c734cc0d9cd1d080d05e65e58178833f2f240bc4195832a078c05881b282f3067c1cc84a302f125fe128897e8c27229c1a082c705a7036c30e88ef1572184a15ec0df06b2009415e82d2869b127416380b906991b464b086d095230a3408d8224848f397472f8a1d048d)))) (q (q (ReplayFast.packedGroup 6 0x15646954297852e06f40c54d2b959224b422483510062059c2174d2194ae2a7c3418d1f123616941ee82349a3f295c50289951235345668a83589a3b0b1c2d84ceb86b225a40e28ceb06a9344608d855509352bc641a8af11a2218fa68cc88f137d345e428885895ef109c57b842e9a2b25a46754d1388aa03142124c79925a31e2688c0391a1f25a41a84d0d822214fa583c4f70bf62fec4b5c969085d1cd605f84248cc7114444c460b8cbe25c417b45b18172198c6808734838b10fc583415b9a1221dc3bc815b0c1625ac0e245ad855a16c42d64d0b823a266a446c4fd141a2232302c60503c1116638287628203044427c8184800b001408080bc8247116452a41098246042429f4d0789f20d3a682c57d157907966848d1503c90e8e69f83a29a072a7c5224d0187ba327427c835499ff04444bc4cfd8e0a19ba67dc2bb09312ace55980070166303a23dc88511a111e623d84790fe5325e2ba8c9683a700d41bd81d299f302cc003891d1567221421b839319c2213c4688ab3065610ba67bc03906a105764e389a082ab05740aa4cf182b20a344a7c023129d33be30485a299db0a542214ceb80721a0a673c60f0c2933964e38b6699c70fdc57783f899c302bc2ff89be84b7351412d8d4699bb0a9c06286e2800f170c00389be956725dc2268885137e2aca1dbc3b70849127e2ba849e83631de462e84670361092615d824882731de409c48bd9a4a34e445e40b38b6602cc4df48d592e2235265ac08b1969336e63e8e0299b3008c15d4cd7816e335604483ee992f11cc1d4897a8273119c09c4c61981e3184365453d8556207413d410b8e7e14f2030c11d0236266202dc28d0215016602d806106a9014e02c805306a9308e344868718da00e414e8184925b10d464b47cf881e25743e7445b860215f422d438783c224b2125c507018108de43b8e171c5638f42ce8e510fea1f6c7628ed70f7e098c11b8c23049614242cd8ed31d823ac412e8e651cce39743078413070d2dde06c83a096770fbc59d83f0850b0a341424a3f96ee28fa669c2a7050533463138cce83c320ac0f045a39056168a0adc82b02b5071641581c4999f297448d4ccb87260fbc1f9844f02792dde5bb8a4699931bb41774cc78afa02141f947cf8f9e02f2662c73710a21d9a588c17514091bee06584268b532a4c54c872680d33af437d8ec5162216a4615406780ce01a41f7409787f2025c1f7433782ce02dc19b864e99870a343a645b594ba23a4521448d9bd638145bc85cb1c5a123472085d11caa17b473485e50fea16d42d44cc18aaa15c41d48548997f214418345478aa2151a65ec2b91da532ee52b8c4e99731dd43b346d58f321b5265bc24f0449326614e8c6385560a0a3e3cc630f8d251e4a38c98910f1a3c44389be996b0a9c1d04cb38e0a2fe25a9c705048522566128b5317151616045845107dd02c62c2889501623402658c28d018a056419849fd80720f741aa84fd09de27f221dc43b0a6602e2179c2f30a8132be3d487ab0e6a00e42ad40a791c22332050c61d023d027e195842680f302f415d8075013e028403c80a6995b33342fb8cfd19fe1c1c66f85f4995726d475e4ca985561d9a653c441123d3296146827c89cb13945ee4ca3822a07340c54ca18cbe20ba64fce651cce10cc724860e993b00e40bb4c9b8d6a1aba64cc87b181d1c8e1638722992f10f45644c9585de1aba614cc3518d5309631186b10d112c7e52b868f0ec231643758c2895eb09f457a828294c3298429d400f801e00540b382f9089a0fba3e6c16518491ef64388acb14c2266a2f1c575163d16463e685e283db16443de41e183c207b20d4c1a91a0116160588d028a3314645f78584992714646f84c7d8a3237ba3ddce790f75091e36e87850f02091a633c05d18f90bee00982fa98330154163887d0a95030e06180b70a36319a397c58f0e5d2f5614780bb02ca1d32550c73717a923ce47985ae864b0c9423f8aa0872b11d41ca82df1441305e06383ab00d513de2f885fd1832305a221c44309ed17de55f85f6992321c4361883b0d0d323e53c8a46991b295c34a4c8b861e2b22644c799148132062a080b68a0314042888c80990f23a453c8c32990b01140154c8389f6151a640c29105122b2217dc63b05f531fe2ee835098fb1a3c376899a8bb3310c2ec835098f70bbc3444c79984e0d62532c7750ed105ee532817a98ef11e423d80b698eb17540bb4833818e0b0a3f5c87109610e2e6f18dea870f182c111c38707162b22049c1b103721faa03cc0790126088a041c01f002e2af415d8083106527764ee8ece98df20cc55e40a1813a0284111409f8132027c1114c6d8d0e2d4c3444c0b8eea302a48ac913122a2662531ca6302f50e2e705838b1c1931ae43c854a870f38341c38e0a83eb223c0fa4c698e66280204dc21f013608923d2cd391a9d16d63d285b48faf0e743eb455394b21d821cbc3970aea154a633c2f9072a191a593ca7913991c8e39185d702ed15be391856e901335144048d4683a70d545938352839f073c0e98ac880c70b2c03180bc98cb39dc76287bb0fb5318e31180c098c3187443c80b898bf04ac1d04c5b91220c044df4c5994ae2d9a30cc5e10c31315e3cc8a5d14912d9e4cd8b67134131564b1868f18a70394628c40f0179223601b81848a6f) (q (ReplayFast.packedGroup 6 0x224408b8a1914d229cc2d885bf000a02ec0128627046623bc26c84d5018e032433381a3022e286455e83ad09ae15044488a5d099e27e44f782c70a421bfc5398a690cc21d8c3b489bb055621243258283053a33ac61b8241179625b446645b191a21dac0ba8b11119618bc4bb842f12d2046c26784d709b2308c2d8872711b620fc67540a58fe6044429f8705014a216441542ff907e20ec5654117875a135c26a85411122198426c879b14620b1c25889b905fe23442ff853912ee0bbc217896918960a7461f8116834708cc47483ad004a189c002866109aa133c26b84d9089a288421787f3022214fc09982ab05062af421e829d0516048409f856b034508ce08d80050192135426c823313ee1dac40a816711a5205600284d909aa0094119876b13ee02ec40a87f311a714fc43bc7050ec620ae155813a902b27dc4fa862714ba198426a84cf09ae136417f8977085e20464b4843718462c1c2d8476b957a1486152813a846716fc0128a5d099e135c52088410f3a0b1c3138853058e02e458885d9132a25a421b8cce83471134675870d06c2025a012c00502760aac146811b004a1dac1528abc804b001409d83d10556133c26a811b051a032406380bb09b2199c1198167072614fc38281a30a42001426c84d50466107c26784d7157a29fc012452183fa1d940c583110efe1e1c55e8521045a14bc24c807f00f6039c3c94779987205da3b5c8ed11de05d40fc8c35058e30e4621413391da23bc1d684d5099e135c26c813314421fcc29f870510b108ce3b5877915322a4c4fb8abd000a04ec1e882ab051a046c26a84d709b229fc15287630e0a14fc3f982ff12e225b426b84d50a82133c26c823318122e543f547798ed6136426a800502760f4415584cf051a16fc26b8b27157a29fc15282330e4a21843a887668467046c011818b062208cc2ac855f080d1dae002813b0556295c06286610b7e135c4fc89f514822af415288a9114e07e405c861d012208f4357821d085e16c44b484370bf5199e25b8577066d00961ac802506ea0aec54885590abe04fa328c039135916fe1d484d50b7d162e5198c3509cb037437f858b0fe5045e3ce879b058e135426784d709b2037c2a082ff115605d444884b10b62310c2ec88d1137214e468089690b1a045c61143478a06144c167413f89ca144409f83468b7f25ec55445b185de1a6c183458b937222442a0440988120fd2172c92d15920d64172843086cb00c4015836506a914a630a817909970984719448b9d7a3b0465e440785920d1e496835885930c3c164430986a20d541848c8a862f09747328e5d1cbe30043e742c9925a2b24172842e827f144461340058cbe001441a879916dd04163c480f0800b2a7c08d8407051a001426784d90622062c41b8790800b101c08288e911da23bc5c283ad153e046c26784d709b200142af85550ab22dbc41b818b030a128455e813f0b02340a09fc031074a135426b813f079a142c212842f068e347406e86590dfe019c448898b137504fe167800910a214a2002c4d5099e135c26c849b0ace122c112809b062e1e4441b818b004604fc00280bd059e0b241e6838f07f1019e2a08067016d12862898297059d101e08288ed046a1ea447783a50236101c246c0d70699101e14684cf09b20614156c2c7193908ce24d8567044a0c5c25083cd071e08ca11bc2ad046d0efe43b82ad091901a61568068812734243bc809282f321dc3bc8d091056162c5f78179077e101c739416190ee0ab40b0440d855a10320a1cd090ef220ac0a141b38ef234240d941eb90ee1de4684882b03d5077e3bc8d0903bd0e6643b8d090ef220ac1cc412d8ef204b20f1c7791a12078a232c7791a12311a0dcc7791a1206e220dcd090b7d0206684808114dd0f2643b8d090ef220ac20d42cf925a2b24224842e820b2a7c26a84cf09ae0414187830d1a221cdc32087a90f560b1c42985b0820b0b3c23284d909ae133c54f829d023620dc0c587a90f56205455e83c914b6157c2aa85590996158c4088023106220e452385810cce0b1c5028a9f0236133c26b8a07132a303c32881050c52347c4b28240820b089c12884a1020a20344a6860d0c0210b446989b10ed5214e4458c6a8a532af445885291591199e55e85110942199c1ac892d0a53040c0e885290e0a1daa333cc2706ea040c0e4803a89972af428981970326291c25085810a510f2626a84cf09ae126c112821f0cce18a41e48969058e347a232c2cf099615642b1855f14b61cdc2328629157a325c3d587a9058e135c0e28a9f0236133c26c8a05148e26546078651051a089c69a824d0c7e214c0828d3290a72af426b84cf125a0d64012897f051a1262167ca9f09aa0b3c345ca5b0aaa2902167c64107520adc55e423384a20aec00282cf05920d541f883f9006208cc29f81668ccf0d6401282cf05751286126892d004a1282265c4650c52046c146821e88cb135c2678ceb157a325c3d587a9058e2a7c08d84d509b2295c3298a470b0211946758abd0a2633fc33382971a5a126c16782bb18de08944eb829b017a132c695446588ca158c24d82cf19e111963d587a9058e2a7c39b8a05132a295c26b84cf19d60d9c0e28d21181e25a4328835100721a2c2328d330016214c34e4d3580721d640c24d33940e282c3934d2d8abe) (ReplayFast.packedGroup 6 0x30ea178c969084d0b460968532844f25a421441c590f216ba0a3c59f0b5904ce2f685e480130d8400481330192135426c813f153e27dc0b38a8510ed04fe1d683a90c8104ce1b0800901922af426a828d0ebe0eb454f8641097e2af207bcbcb011f0d64328835480cf25d44b688708013001452b813313d605745498a99001204ec155836101ee019c04780c50192031c05d866109aa135c26c81c517fe0bbc3b386a90ec625dc4b68705085e2a144b487f30a821fac3c0859717160302099c00902760f441558361000a295c07b8067011e031414680c9018e198426a84cf09ae13642d88a19149223bc4768133038a13945ff858b0ece0b1c1a68c9d0ec62af40c281270e0a15d42c482d0811f27dc39d8733186a2922033c0f70012031414680c9000a295c33084d5099e135c26c8a79157a160409d82ab011e2a4c4fb89eb02ba0c1c3b182f705de1c144d3897712da1abc5428a8f00ce2e5404687f3023a0bc40118146811f002455e813b0556160407b828d01920d8426784d709b2023c113808f00122af409d83d10556136453f858101ee135426784d7056e15442a68763080e0c24382803506220c3454286970fe6150417882bb027e02f2113c64111de23b4099876703f21d8c61a834d058e1c144d88ca31886234434b830513f9051e15d8242827f04540a3408f80122af409d82ab09b229fc2c080f7051a001452b836109aa133c26b89f913e21c9439d873302ba30d460182b70aa2153409f885302ea2ab44a0808d044e1c143b28a8d031604743b08a8f011e26944684227957a0a34542869704861fcc12782090a82008c17880bc838b12dc542833681ef1dac004c0c50cc20d8454f8791106220e439b828d14ae12d426a84cf09ae136442881c50cc20d8439b8a9f04ea032406388510f2220dc41c828d157a160407b8abd0b0219841b08737153e09d405d88510f2220dc1468a5709aa133c26b84d91466002415b87670ec607e46518705068a1a5c337838f1282082c3388209057a0b1c40840f78c8223bc1138abd09aa133c26b85030a26069c4c68697033619bc437825301ed089e09987670ec607e44d88345058e2344357864d04d507166818a4909ca23bc2c5854f058e281462186751a6a1aa4087896d0fe621c425885408267032406384d5144226b409940f7925a0af203ecc01017a016672e840f1cbd002655e85810a26140c1b08a9f0cc2135426784d709b228cc15b87d70aa215343bf828d054a07142038009037a09340cd81ad18de1c1402c86b9011a02140448af1128203d407b807d00f6089c08e810b058e194c333885301711dfe55e85810a26140c26784d713f21d0439f8853017225040468407049a31ba25ac4d509ae136425b84b50a820e3a2d8c8e9197514ce13f872b01250e3e54287f286c7397472f8c0118a61b721b0c363075a262c4bf838f018a03240028a570cc2135426784d902760a34155885302ce043c29f87050ec607f442c876513e2062c048815d0efe325204ec35906c21c3404e83f0844b089429f4363931625fc1c780c5019216c433084d902760a3415583d10a660d8c299838f02760aac4bf80c9018e135426c8a21016e2aa6087853f08b10d8e543876703f20c1c3b18abd0e0a29fc55488ed14622bec1b14aa9957a001452b84cf09b2214c1b1806d156621ec2c48ce50b0229bc0c545d985de176462186af12d210dc2ea85e1018129be34b842c86c72af426784d709b20bbc357809101720d3464e8c43024e0d8c2b582d08a670e3c09d82ab131625fc062800514ae19844f885330e76057461a885302ea024435786b30d62275e17785350ec126b608780b6931725fc1c780c5000a295c33089ef02ba262a112c22d0449262e4fc813b05560c1c0fc82ef058e0244357415d90f605724bfc38f0ed523ce445854a871f03141c748d3928e1f1a01ec62300791de62c0857513991a8e43c891a871f1a8c39b8abd16f61eac3d48661099e135c26c8851071e135c267866110290e3e16386530c9632fc3b3804d193a176468b8caf06aa10f421a8705062207342c6847b0ef20bbc1e8838f068a1aba40ac7370f561ea41b382c70c9632741aa4779957a22c413a866e8d472dec3d587a90cc2133c26b84d90a06144c16386530c961d04333cabd193a156c1a88197032610f421a88b10cdd192e3d487ab058e08d42dfc88b185116c626a80c701920cdc26a84d9021e1e8c55e4589823a295c43d8b011a1615de2e288d08a6f162429b456980da10b465788ed0d450b4655e82ef05ee1abc4bb808d085e090c168843d1161148643c88f28a17214430544bf87660ed43fd810f167112ce1d28c7501710d8e4968cf6851725dc1b1823d03f20a2a24dc2ef0d0d108e18a868907d61d9a18ac4230ecd0a2e04882c70d3908ce61185fb05dd00964fa8a40800b009400284d91949068e0b38424822f18fc01c8d0f0d0d02961d68c3a804b046c11980a5004a28ac4fb89f5075a198426a84d709ca30d41468778814b08cc47488ed11de0eb406480c70cc2135426784d709b2142c19b80dd022205d461a82c70ef232742ec829505160c2420e8435097e15dc2b4849b09660c541fc4025846623b4477800509aa136405281a309b2135400280c7019208cc33388ed11de0eb40128627017619842df84d70a82))) (q (q (ReplayFast.packedGroup 6 0x87c04d807a82670c2c188818a813b046c22684f9109e06342cb83110a4e14cc29783d50ad6094c2ac807f013a08a403d841f003a1044181409d82362ad427c830f06ee309c29388b10ab214bc114807f00f60074042809c815b0a3455e8cd305060aac1d4857504fa198406480c709b2295c0998abd0aea0ea4146827d018e032426c8a570cc233340ca80b103ca28a46248139195a289469485c11ab607a46698c5d08ce06f469283a31ace079c28c8283053e0f441558277065634c445e8d6303c2324c6f18deb16f2381450b85cb0b9e02b44bb841d0f2a028c3548ab50ce227b44f38a0b140e0a2c0cd40ad9bc622a4453832b0752295c15c8ead19be356c7388ebd1c9210bc4b48437087a38cc7208e55160a17b42f286671bee37fc2108e3305723ab475e8e491dbe27b44f9873302ea057463082370b4e168c30486030b16346c67a8bfd11562ab4056442183f20c1c16384098c3a17ec21182ef0cd60302099c853026625dc226823d0f2a028c35487130d3a024439186b70d6a27a45058a070efd04ce6248139195a28941468cd318ba119c0de8d251ab633340ca80b1145234a41d18d6703ce0a0c155827d0cc20ea406385750192136469888bd1ac607846498a5703ca17040f48519053e0f4413b8e710bc637dc70185cb02660a3413e842105060f4466982ab0752198406385750192136452b85e30a3e14ac0c88ccd032a02c40f28a29189204e46568a251a5217046ad81e918ba119c0de8d250746359c0f3851910a634c445e8d6303c2324c6fb8e030b960ae4756829f04ee337c75e8de30f1a37ac06e810f16f237fc0c68a170622173c36a828d031a356c7248ccd1dbe13f469a8547030a310c19d80b91c1638545258e431caa2c142ce85ed0fea17943ed8ec51dae1efc1318a6d0e02297c284859b1da63b04758825d099629c42d385a30c12180c2c58d1b19ea22ac30f8b0d011a102421646d5940627fc3918a3b02ea03943c380a10eca0764046876a826737dc42983a91ab639c421789690db225a415c8ead1d7a39246f18437087a37ac7198b791bfe097c50b8e411caa2c1409985e11d5a1b5442982b90752337c75e868f0f9a38cc7248edf0e761ccc0ba89e918c2187411b8b070b4e03042d184c10ca11f364fd8307145e030457c46d590a6280c4ff815d147628bc0ba86190da91dfe1208a488ed71c1412782428e47214c50189ff02ba28ec5178175161a1b5236cc6b30d5e02341f7889117ea23440ba861d1839178635885e10d5d1b56450876c8bc715d41b783ef0bc6023446286af0d621acc338868f1416281c13589be8da30b3c0308311031919c60ae89d68cd718ac35746698ca2168a333c36f1182178a081c3d10622040c4964663851a052c0c646518b1618221fcc03103090c0e1fc83f505ea0c0a326ca57149117666b181e08b5f0fe404b8c4c8b5b0be41f74597806a0dec1aa458b9892317423381de8b1309ac3938a4d148d15a62ac8253152115760488b748a6714cc496855c8a830be42a04533863a31e2272c0970e190a6e14d854689b331dc4bd41e383c6168a26bc8a1137913564c28922899f22441f744cb9c7e394464f84cb1cc910c61d4843f017610c225fca9f14f2315a25ac8db11a1128621f835088c321ec4d1442994ba3222203cb6312e2101c32d87f0880f18c435343e9858e214a1f0c62714ba17ea1dbca9f0da90e3e1788b3f044d05e60bc83991c9210cc30a437181d600ea1b0ccb515790d1e7058bcb1c190cde2ed86b30c7d0c3644088748613225406042a1808e1c8a144c2a105120a0a172c2ef0c7d0b460628be4852f1b0c4d040ad81821a3c0568a8e837b337c168400987c21a1a002c00909b2001465241a593621da20cdc26b1491001632f819b153e001452b800909ae069432083ad11de23b436c80a5084a0e944bb81bd00122af426c8cc2837b32fc42880a305ee1c4c4f78ab6834b2a7c00484cf09ae13643d487ab058e194c0d281bd075a1b640528c35084a25dc1e688cb119e32740578355061e199c65f885105ed06f655e8cb1153e295c0cd8a47037a1eac3d482c7157a16040d28a05140e282c3298009099e135c26c8cbf10a21d9c3b1870514f22a0c34b85690bb20bbc17b82350d5e25dc4ba88791852023460788910da20fc20dec1a5153e1eac3d482c70ca6133c26b84d90a06144c333864a834b1d04325419b8cbe0ea455e857506122a7c0d286530012135426784d709b20adc2a8854d037a23bc47686d9014a0edc0ba8977079a0a5c55e8503068e12841528667023a32cc0cd4297997e2fec42f8a96837b2af426a82b70a9a15442ba87d70612069452b800909ae13641868a9f0ca62af400484cf09ae1364281851310a606f452b8a9f0efe29220dec28d054a0b940cd81bd049a0a5c382855b18de047401c808d0216260405c81770cd219ac3e6430d8e6e32c4178885510be109423083710d390c261d48a3d034a1ea455e8a570012133c26b84d9084e10dc18487ab153e194c26784d709b2140c28988530c9605d433343098e6e205465888551196217c2d0869c834b0ea400289ef09ae27e452b800909aa136418c8309084a10f421a89770cbe198c1868abd0aea0f3428182a5116219bc637812b034a02241f48c1119010c3665f885f156e0bda184c4d70012) (ReplayFast.packedGroup 6 0x197c39b850514ae03d44bb845110a232fc562809d05ee187413a887b11b20bc448d40f587521cdc257842f10a203144b48437027902864288762811f07dc181407b9cba397c600808680d30a34034814b0eb901d6209892c80d32af403d80751ce2337c55e807b0e7a33746988d5b189204e46568a2508ce31740de88bd1ac607846668195016207945148d290b8207a43cb8d6703ce1464649815702a6059c13b8edf089a0d9c1b787e906d610bc67185cd084a0f0433080c70fe638cc06f854104be028463b8f0908ce31746248e49199a378c27c8deb0b2e0d545bc816d142e33cc720858b1caa182458285a3082e38545258e3d0b3a39443fa882d00d209742658e6502b6397c6008d1b010e189c359808e81430dac3f4836f06ce11346668195016228a46248139195a289469487971ace079c698846718ba06f445e8d6303c2324c0f285c103d2146466f8ebd1dbe3ab415c8a5705163c242ba85e307de2174424808d014222fc46086ad0d6e1ac4359868f137e28bc53480ac814327ec4ff8a3b145e13f40508355193a02e437f80f70cb101d66668195016207945148c49027232b45128d290b82356c0f4873d19ba1e5c6b381e70a3234c42338c5d037a22f46b181e1192637dc70185cb1bc637ac5bc8a170b9e337c13b8dff02c2292c7218e491caa2c142ce8e710fea20b409b84f902ae054c0b3828d1dbe295c039878d04623c24034825d099607647328e511c7a38cc21b8563088618cc42d8427156a10bc09a816d04e20c3c1e684490ad60f7c29288b105920f6429781ad00ea03e407a42318aea1362039c0db018e305c14084af00e60aac4bb81f9158a1a742d088ca826f33340ca80b103ca28a46248139195a289469485c11ab607a466e87971ace079c28c8d3108ce31740de88bd1ac607846498df71c06172c7388cdf02a609dc1468ebd1c923b7c75682b91bc60f546f58f0916f237fc2ba8a170b9e05845258e431caa2c142ce85ed0fea17943ed8ec51dae1efc1318a6d0e02297c284859b1da63b04758825d099607647328e511c7a38cc2ab8437190604d43c6808909b504d60ab815302ce109c55a842f0cc209c41878977079a112429288b10a5a19bc12281370e0a023409a86ad01d21ac4359879283b3333472e8e5f180201644b1867b0b1618242d181918b4e24a45384161999a0c2c70a413d820a0c1c20440f7930e26f2056c80d140102760828763043a15741a2408792c61f3a03fc62312c61b2a03dc13d051a2af4669827705060aac0568161023613e40c28039188601fc0c6827d018e19846fb8f09199a065405881e51452312409c8cad144a34a42e08d5b03d2317423381bd1a4a0e8c6b381e70a32337c7388e491dbe378c63e8e030b96214c0828d31117a358c0f08deb16f237fc50b85cf00f60cec3c68e0b046238545258e431caa2c142ce87f5105a01a412e84cb14e2169c2d186090c06162c68d8cf509822ff44558b0d085a0cbc3c9407b957a0a3414182ab19a604f413b80ad02c2046c27c81850072310c03f829f07a2147c2958191031a0c4442981050c3a09f40638661013a01ec4b4896512ce0efc54c8ab5199a065405881e51452312409c8cad144a34a42e08d5b03d20a346698c5d08ce06f469283a31ace079c28c8de318fa37dc70185cb1c66097c738827705060a7c08d802310a609f406486610556392476f8d31117a358c0f08deb16f237fc50b8a571c823954582808702ce08c407b8f091c921ad435886b303b222ac30f8a430d2629a45e588ce83b3346c30186090b461f545258e3d0b3a39443fa882d062e01a207bc6af011a024452180f70f061d943b581d8810f295c2178b0712ee2fec35482f711c6021c135840d8df226f21dfc8530fca259c5e48641139a0244119432f8e0a1a5a082c175065d03de534887101ee0904406810484631604118823b186614fc3ce8491152108ce13586ae80f7046c27c8185007206341888023184a01ec314862709320bac128842d03b104f655e828d05060f4403f827719a60aac056816102360a7c195818d06222b1406d861d0cb6027403d896512ce295c1558ac50c3a0144453813d13e62a6465483070f121e0c438824119f226fc45d8342827b196c32089cd012229cc53486af043a1c9c36188af0f12281c078409d851a0e4c221809d0ad60b3a04ec393086e158c09e842f156a0f644bb80750d56028c3ff8ccb1122233203fc28d157a09dc6698283015a058414f83d106d609f4063809c80f713e40c683110a4e14bc03f807b18461ac42fd8233151a1af211bc459048505867848ccd032a02c40f28a29189204e46568a251a5217046ad81e918ba119c0de8d250746359c0f3851919be39c475e8edf1d5a0ae42068f091892356c62e8467037a337c1b3836b0fd20ae47568ccd032a02c40f28a29189204e46568a251a5217040f48d250746359c0f385191d7a392476f8de3156a34c421b8c7d117a38cc2e68d6304be07846f58e0502c208dc1df440d9bee34c445e8d6303c2324c70185cb07ab37dc7018e49199a378c6f58b791bfe285c2e7840d02c2292c185ce0b1c1a1f541c188db158219a2145c5cd1c9233346f18ab5086e37ac7198e05077e097c0b08237882e397472f80590b462574560865084533944561419b804602f203dca5b14ba)) (q (ReplayFast.packedGroup 6 0x46405e45338f4a1762297c6f50b71115622a87348a530ea455e85290666197c41b8337192e28342268b1f085e25a444a45298666065a04dc09b017907ae0f585288a5b015c36e452b9112272a293c15302cd147e3c088708293147c0a445258912121c20741b39a6206ca207c7f300b5073e20781ce8a4739943dd451f821e064c0c545198fe6235a265c4cb0f7514260ac8ae089f7324c70144e598e61b3c638410790f2041a26aca791a3113163f9814a81db0fac07644b58fe6215214dcde315aa2c0c7058e0d0536169a04ec575013912ce30e891a862b0c5406044a98ef61df456544a7862a1aba252c43715ed0ed61d983b50fe62b9a205cad51606230c2d3880919dd073e20a840b039d07be7598ec11db21efc1318b2f03de2b342cd8ed31daa131475684a2870b395c73441d199e6074467a432f9da60cba0cec8b1070a0672250c06500ae1f1a0ddc1bb19e5127e0a981be892333cc5468cf488cb113444c43358dda0cd2228c665008e12ca125c9550c1a255c308824a80ab013402a8c288887172428c41e983d214620d4c1a9145102c60588a2887af0f5c4fe443b91561b7a0e2c8e703890a8602582a0886313f469a442988da3302211c06518cd10861528ca88823000460c417b907e05ea029c4fb00a50f461e88abc862f241c18b87a283bf077c2d1438d806a0e32204c96714c5052e0a58cc287eb11942d143f3907220c4438417b92ce05ea1efc803101620321eccd1506a90f566a7860487a334c445e439d932a2644607419d833a0aea0f0c965101905f61ce817c836706cc0f043cd8aaa2dfa1e0c31d13a1077e0ef8b0e877f0bbc62543b18fb63ac47628ec116150e463df832e8707260c26a437f8c6e1ab21b5c44d1681075e18e81d686cb0ea456842079bd6081a19dc2ef06821a22198c30109c908f6046823c865f098c2cd8a6d0a1216dc52f81ee862f04744cf41cf839e02f2187ca9f08510c2e57485a280d7221403589be85f7221425a42e196fa2a3a164c44d063a10c2158ce0b11be383214dc8db0706168c5608ae88517273c393428585de1ab2004c0090d0508fe4488b3a841b0a7414142079bfe2b520b6c2a7050903d672e8e5f00e7102c2098ac880d717fc2bb4069890a120c0b6403180622a7c034828d01ea1cf40ab815302962af4035816709520124257844d040e295c039420782ae054c0b38ad70fcd03d6034828d04fa083402484b71509021e05f867d00f901ae22880c502ce12ba024c0c902ce0a2a018c06b00620124320882513f501ae024803101e9013e20a8086806301a4018804e80a710f414d404f96120a340a5804f0e9a2af2027c3a9018e032431d8149051500c603480490e6e27ec01887370ae209cc029897708a2082c428804f0ec5014e13c832b1131013e1a28abc806301a402780490e6e27ec0188abd037e0ea419587370ae20a341458549095e0cc421382870a9a25dc15581030416062c046876304122d4a018c04f00921cdc4fd832b157a01a425283a90ae2161424184850fe6081c25783cd0061013e024873715b1012655e806b00921cf4034815302ae059c106814b0c82141432787e701b6022462080a9118e0aac11f4049957a01ac034828d19a60a0c15583d1054a08340df82b10062059c145827c806303241948365006200ac1aa805300920c3c027852f0a450ac652b864109fa13e45018a01114e22a4399843b0172024435786b10d6619c2106c4a900d101ae034857d07520ac439e81570296054c56c89fb0a0a229c10385490516193c37187e70556036c044806b10b208345a94207875215f414684a5094e120c31d86970fe6022403583910e320bc41f982430c5232a412782070d961b2462842b187520a3413e80c7019218ec0df828b818e1fcc56b427f82a6241a119c16719ad079e1ba82e081070c6c04141e58a9a15220dfc10f0f4506ee2168cf482db1fcc13e409d87623352041c71105f602da034c08300d20272092ca5d0f3a2902034c069017610fc1008323194a1f9c1de83ab02d9020e0928069010601a409ac32b087e02ec1004083953e020c27e803713f61cf409a41a78d7e1a3a09ac643026a036c3c684a0833b0dfc45841978752075a092c069024a055c0a9871102db254c3c680b51579049642b8068817f397472f807d0826102c0e7408393fe2dcc501406980d2020c04eca9f02d9020e04e814b157a15d41d48a57013a01a4041809d157a0ea421b812508a2127c57b84af02560c8c05f412580d20ea455e8a9f0aae02742ba8125065627ec3a081350c96036c4a0878d011a043c09583a1032e0a340c64125886e10bc55a8977079a1124187812515fe320c4588c6f02c302341054125886e10bc1e68449061e06ec3314083833a1144158849f0116161404181250e0a04ac0b083f5112203944dd8c550d1e188c25780bf194e0c8c57b419d833a043c1528cc30fe6037c54f865f034e1cdc4288a010c920e845058a0711520234119886a833b198c0ce41bb886e06fc0cb819303762b743378203190622c20ecc27f1a4906b60428c6e82db19043d587a9026a2e6a0b0cc6f027b0b0415d4137912226e209ac73f07d20e9207cc9951322246a04ec0690e6e03e40348a9f013903e654f89fb01eb229c45482350c81027655e80690e6e27ec45488a70752) (ReplayFast.packedGroup 6 0x14320f3c5e5076104564ec83f504f219b4062897110a2082c5af86370da61cdc0388a9f17361ea408a40718e6e21440388065062a13bc28741a9886e079c0d441158dc21bc408540218042007408a86390cc50fd61fa80c9018e18ec54f837287eb0314336885113b229e41fa8a888d9f26845b4899c8d8f13f41a846bd901e19ba349ca6702ba3324547415f818e1a4c412882702be2e7234ecb770fe5046608c8cb68d271cdc064815f018e31dc28d8a9f0c8223bc4fd8a01058e265c32c467d8e5a15720afc15f0da519ae28a84de8ccf00e43aa81848ccb139c00284de82bf2af406380c902be195e1d48230869b1134217415f84de09e40648a5702be13e408d8275069a214439b811b1a1a199c22c434d8fe6059c06f82dd11ee22a444982350046340c551884682bf031c06482790cae13e408d80c904f219b4137881d104a1eac3d48abd02be1fcc06f834d046a32740c246578cd62a7c32b80b70cca2af2338c5d700720612335ca9f0e821cfc334cc350c81199e4bc8abc8ccb057c428465785ba27ec328c00511d5057e686815f08b119363138c4a862b32fc18a46478d1e266a205cad508163832321c57d18890fe6277851b02360fe2318c95b018112b604484ac893b23b431888ef0c8612741af464391da23bc318849d141a190c51b8a008c871bbc52c883d0c4e1c5c55e88ed11de127445482c717f21c1433782ab054a2292318c631087e20f44b486270d02175c61a81fa8c630eb41938427019223b447781fb0699187e3928a008c2f0b1c4ff461191da1902304c32712a5181619984648bff02dc28d8d0c8bfb052c55e45eb8dde283434a45e389fa28122eecb8f1861173e46b8abc88172b5420588db1c15071645381c48b9323a432642338afa08ca2e1c9750e3916e6448888f19c516de2278a54823f185c315811e8b43007c00b8a6a83430c040d0445192320d5e220842e83a7329c43e835083530bb40e94195835233cc05881951629075e02382ac82a308bc0a841b98372075a128c1b904a10136026845081df20dc07741ef83de0d5a250c06d094112fe47484be885712143d143758e620dd2204c84308110a8e4b4842a834315f41f840fb8e0a06843b44029854600a407d4581806a16022ccc87d05b625f22c4c6f905dd16163588c6c844b099413882248b030dec594454b8e0a1e4a297cabd054a317a26eca0d0ad9133616288ab1481111e35884470d59132614e88370501128e046821c828f3b4c784814688ab146c5ef43f580da017c44341d3851a074c03c43d982ca213428743d18fbe031c06487f30a36191a019c46b066600ca16fc3331a25054616f8151057909261248abc87231bbc52c899e8713170c2fe88cc87031b9432b415f82be044c4bc43758f521962179c2d505e5097625184cc84a3075c2ec424f9cce09720dbc1b707b106761278251033a0e041c480bc86e32b040ef41cf8826073a1abcebd1d663b042458ed907210c6e05b831b02c63212174c66108490a6622680978602025a0ebc139157e33a456d83d0835b26a475e41979a620fd20a2c9710c62250a077c29d05d100be14c802e808b06ac264403b89de3082019c4e9184100ae199872d01de1eac3d48a9f00662af42d081450076197c41b8b45054a1b1c015858114e629a42cc81ad0c7e1ad435b81d6805700cc1ab8a9f032e291c22680ef0f561ea401d847708ea168441b865f09ba0b1c3f9838f095e059c06b8045005608d42ee888b0d06245c2a54357806600ec1d6844d08ee11d43f9842481df00cc2d0803b0cbe2d1423b84750e5a065c54f8a19089a29cc55e8581106e0a940b28337028a20bc3f98845044e1b1c0528895157229042128a5301de059c297802d06e20302019c03b0065075e2f582c7140906b655e85dd18fe0d5421e870d0b7206b2077ca4d058e281450485eb0b1225944b68685022e177448880ef06a9065e01d8473006714540b28032807f1fec22a403b8cbe2a7c41b8409032e295c0a281d7148e2af42c085a1066e0a94363803f05ea00ec1bd84f106ad00fe0cb8a57153e075c55e88370812291c2d082a50d8e11340a28515007e20dc32f833701d60dd41ab44f190f633921abc5850bba0d5c1aa88dd09e1161632f88370c7e161429444f189e22c7a2c2c26b142216da0ebc8370cbe0eb40eb8337089a28342e4403f957a00fc2c245c98b922c7a2e6c2351481161615d80bd010a16122e5ca0d0b6d065e0cb85cb14ae283441b8337089a0ea42e4856c8b9719b423245c98cbe20dc46e842e8813284c20445b986f206722dbc6eb13922a3a077c37d01dd169e43c87e28b4723745e2456d8d1e267c0ae886886b313ac1ac4529906e0b920a2c3330ada14a423b844d028a05943f984250402059c1a58c848b370aec1104529953e1134294887d14ae2d9c2cd85a197aa2af22cdc8370cbe0cdc67289c913861a3c1778623112a237431f896712ca1d1c2cd83ad085d166e4e68241108a11c4427891c807f005c01f45858ef231ba0d3c6a90146069a2bbc88b082115b654f856d0f561ea416386528adb14a454f844d0a2a19041d68557069210ba2aec8371941155e0b284de845309741148e6486e723a4593403f817a1c3401f8372899314ec56541b5899206d22a3c9dd1d99069e4e189c5034d048e2b681228a7f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c469343b9816234a210bc0b10101024e04985f883f3024c30141b98126349209cc1390bed06ce09c8abe82a3085c0a84013802607e200fc1b90365007600e801e874b0474333431588da2cca026c04b0099038e155808d01c61aba083c8e7020d07a62e08bc103d1072605880811a52170205fc0bf0392072c07a41c38902190a07bc0f7146628f451c88e911de23b41d681c3186a1d041638b9b16ca281419387410cbe0a3455e8575141621444178159196210c408788310cea1abc354808d12ee12d403384b107dd075e39881d6838703dc47788ed03862af41d2814b03ad09e664b8eac838728e451e80f711da23bc24683a503ae09e45c888510cb21bfc3b7811d03860ee20fcc63b0c9d075e42881f881ef084c0eb88ef11da03dc0ba813b055607e207bc1d7091a28cc51e8a3911de23b41d680f702ea196463487e5023a13f419586ff01ba1d8c15587690dc6031c06487f30c762e0c14686c914d503de0ba86ff0cb231a407b41d783ae2af2188c26501f9075e61a848d146623bc47683ad0a86075c2ba83f708fa056419384ef067213fc2a041d7864e0d040ac8cdd03ae121c24484b50fe6217c18a41d7868213bc0ac85750a92137c0ba81d707b60c442a04543947223bc47682c70fc9150653f80530a9a2c5c15482ce891b23bc4768541186a12322a0ca3d070107962b281e48a571bfc37344278a8a109a0aac1550bfd0c16182834e84bb0974566452994ae21e423144d18af22952255c91912d5067e533819e87ef11f42a443f391d2306a1edc28d13a90eee4e180f087730a340c54339864e137a18ac79501461a3c4de8afb0df20bda142cb590d1109d635a883b0c99095612a8abc84df39744ac8e5e84130b1c29541c78f5617ca03cc58f0a721da2021c6b712da1ab2013c94b0289007e00b801f00f1002e11a86d68013002439b815f0672214405d866d141a1b0452b84f10a520a143ab81c68013002439b833910a2032413c800b02ce2aa2005cabd018a0ce439b8a9f10a201c413a866d004e2a8c0058a69118225b43b18a05101a0d1464d40278e6e2a7c5c88abd04ea010c038826f04f20c540048a9f063a0eec4dc87050cde25dc54287f305f2338c2a082cd174a009c10482b707710eee46280708673002418e827900e22a7c39b88c10c92178c33541bd837a180a142ca57179a00ac278872110a21b0452785290bae08d41c08aad017108be418883915950026004822f0fe60a1406980d900120bd4038827904de09d433784d1157a0aec01188c115010a1606980d9153e002417a827904de09d439b8abd0cde0a1419c8cd8801300242a18aa300e225dc0218abd15de0eec54f800907b6150c55183b887770fdc1d68a5711350ee605d831500e22bec46289bf13920bbc4b685c307e625dc3368a19139a18fc3d48c35063a17542178a1b0d1d0026062800883270eec1dc821e8013002454f8819107220c418a8071118a23042e1896d0b66281c5024115918227ea004c009140e282c18a807104ea010c33688c50b8625b42d986b5108a1abc04681928013295c0648a9f00e225dc336831d001225a425540098cda057c05d8a9f00e209e41378115066e1acc00486850c3a00e42ea85870e7e23045024587985a04740c284d10b61045605d866d1716057c52b815d153e01c413c826f022a1d84060811d0b0e1b8443c85b109a2061401c886516c916ce438893c895710bc1d683a902ce290406e84ab0f562074412808d11821abc429867710d916c64608a02862b2a7c13c80710b62230434c831d0e6e0c522d8c0711182213434c44d3865613f42698a028b5b02dc38885ac8b2704e42fa43b395da176216fc1fd19f900fe16f83b3007d08de6378236815702ac2c789bc8abb0a7c1548ac884171bb42c98807100220344cf41618eea141a085c9db13be2b2a057c84910ba2b2a04accf319ea1e0c3c48aca80e31cdc2ae80c50cda21443ca810b0d52028c5db80c50cda2144051855d0f2a2ed404a8327018a19b442886a9021609e4426807105ee16cc2e280af14ae02540af8d05134205844f788ce812b15740628851021619b439b8a9f0d32082c50088a90d52281c11a88fb0cf219cc5d7822b10e623fc44f80950172037446487f305ee2bec5558bb08abb222c085450f953e20943d587a91735066e31580b8804f009c0cd44ab808609d40c940278082009a1fac80d0d250ec643e8354850b134456c410b8cda0314428810b0f16042c3524193801e1a72085c0c5095609d4336819309762af40628ba902162eaa0f0cb0d163d064e0c98d0502c3010c06282750192031c22681610fba31120c9c0c502161cdc13c866d10a21d8c46588cd01460c4c3548705114e22a41c485f111f619e43398a85174e2a6a0c3c08d0509042e0af866d01762a7c085872d106e194c2e188a9114e08d42ae8131908a283452b8409066e04542b68965155a21c416386e5133d042e13a8ba30e0a02ec13c866d04de2a7c2e18abd026204ac4dd8af30fe627244e282ef1742207c40e8813108a0c8c5c883b1023a042c5c8863f0072061c0c9855713f628040f08612876323d401c863e822b2e2c58f4043822a0314021881d0c16220c3d487ab058e25c41d8884f1195010e54f85b080830104021818a876321444748a57128e182a18aca0509fa) (q (ReplayFast.packedGroup 6 0x2d82197c9511dae1efc2dd87a70bda3ac42f38ec1065d11863778a0d08c113ce600892889c33b4c75687028777140c2ab438b87160eea016c38b00591326759848a89331f1424c44b38bd2123a23bc7c508ed12966f1848c89332d1c239ced708e5124e2f687f50bca2544247c7c51dae11de59684738f7e29da236ce571cd50ebe72a8e6a842f085c2e0423f8bbe08fa159c57b0565004e1d78012812f13cc04b40938372024a026c8a9009906e609c81b888d31ecc53044558e6e2802212c25f0b75105e177811683e307c41938437178a01c218dc0090c090ace15985b6810302042e340738a8e01cc35f831a87f7168c05142e194ce057434782e087e70c0411943e19c9216741dd8e54879739242e985d11caa098471981d8877713fc5dc8828872b28741378394876f31cc3668c70872f151c0398aca834f019c0d34293852622321cac4a9048d0da66fb820286bb29cc5348bcb134a233211fc8cf11a225dc11f42559a8e09546a24017802e0064499432d9bc6076218dcecd1d9e151c39489e10d750c3e50383ba8617053c01942f98ff60c5216fca790b6908ee193823a82272c4c08941379a6204dc55e4267863a0024232418f911e26fc29c818e83b337ac133413783b204da143c55b006e115a133c4b117a508ee1c984a484731af4022422d929a18c2112c32d09bd088640580c0840707e46778de3156217740ad41b58bf617840604189943203dc5244141957a34c413b830a826f34e4089c277070d04067248e5081a337ac23640cf92d210dc48d40cd9bda105a065c94d0181030e07b88a710a5026623381f8812f072c0da408f829e13bc34640739d9a2784767403389de0ce2017c571012d00b65a78bb90a8100ae09c8bb2800f00ac0048333014a001c0ac84e702360e3c0168c97051a0a1c0c2865f007200cc1d383ab14ae01cc01780cd02aa08b424c407380e600ac0048333000e139c0ac828d050e00cc1d583a7045a1f4c0aa4073893218a4341881b102e2902019c009187500b6199802b00121134212802b00120ccc05283a9061d00ae0ac8ca5000e05641688a7f006600b4273844d0666032406580c70a361384015839507260e5c0618155021a0444382807301321c1413282390476008c04781f7019d02661418295013215ac0a08ac88133216c0478a79126e26e449a8939127e28fc11586ad15261b0a039c1110ac601ca015c0070a12056406380c909ce0ccc28d84df000a21f42708455019629fc019802d089a0b7417187f302aa043408887050056296c52e8073844a04ea015c07312d22d6c4b289670b0210bc05e83ad01ce303c20a802b027604440ac82ab04ca04040c5803918261d94546878910c500ae2b4828d005611a404c8cfa80e7031c00380c902b2139c199851b09be001416e81550e0a1fcc088810d10fa138422a8a7f005a113405980d10c4e33441f98a9b075a23b42178175087a0d2c496876900e606242b581d5060503460ac8a7f0ad204ec146802b045a0b3c24c83ad0795033e53c813707f502ce47784b280570a442af8566800f02cc0038ca509ce00ac2f98007018e032405980cf00560be41d38368819f02dc5528705105607f2059c02b02d22f1c05987f305f20da2059cbc7089a0ccc212402d8af60aa428885b6800f0ccc0048201087e0ccc004844d000e2f1c21240078166197c427896901a2139c01585f310a20ccc00480a502d600b428685e3153e0edc33e80eb000e0aec314849904ce0b7a059c65f109e25a406884e7005617cc42883330012029426f850d09c2178c54f83b70cfa144400280070c5210d421e82dd182e22c405b8499022614042ac8220805711d423b87f30166305c3cf82030056033c4b4831b08ea11dc3f980b3182e146c1998473014a00b4067830f01d60a3467d431b8bc610fc068c65f1129033e23a80b3182e1e7c199884f08ee1fcc101802b12d2029418d82ab0926123c1f0884f040611d423b87f30166305c3cf827d01a225a414e833309ce146c016802b06ba0c6c155829f05520294249848f01d6033c26480390d02187406b88a50a5302e4163830c89930aec1aa8c2703fa15ac2ac87050d2e14fc11044938e4a1b02247c27d01a2123c3928cb8891f030444a88a50a520d0218dc47508ee1fcc0598c170f3e09ea015c2a5005609ea101c47508ee1fcc1998200819f124c2478c1b0b3502ce199847508ee1fcc100833308ea11dc3f9844d084a02cc15280cf055625a4314884f066611d423b87f3014a2f1c146846b04fa197c3908895149e2a7c003867c8167033c199844d08ea11dc3f9842512d218a43f984c90d0200e41d58bc7063609ec143885104060b7a003c5fb1446001c05989208be70ccc28a85568bc721443908a4e8bb30aac428827a805b05ac01640ef89d203ba09cc13915b62c7443f85928b8b21f44cd45b18f1e08da230c0c10d1e11822c7ccef0cf62b4a0cacb13070e0654299c2770a65161e62e8467025906ae0d58241148915e64a68c0a8a8b0ee43cb45339a5e2b4a20dcabd1a6209dc69c8b5484b7378c59a8b23186237fc5c7825b1bd6076429941e9883607a22a1c217077207a20f0c8ef03c1150670d8b2a89ff386459244b599262eea258cc931c09123663e8bba88db31f470243f79aa22c820cacd510bb102060ca80808163) (ReplayFast.packedGroup 6 0x142a6887d0da1064e76f85471bc633347388deb0b26156471e8cdd18ba05440f98e4907960f8420c860f099617b412781e683170aac23382b9157a00747198d5b189210841838ccd1a36337c0968abd04ee34c40158d231a720e1c0fc8cef1bda156471e8e5102b20a3475e81f309de183c651824f06c63ac430a848b0b3e098c12e8b2c82330aac20484f11516142417781190e8a1d0c31f41199812108403387510e92267a04dc2b91d7a00747198c490366346c058802b0f2e356c56f8abd04ee348c6988d39070e0cb46fb84fb03d2129412f8cdf03261cf43928ccd051a046c27c8b170b26334c0c58023055231740a884670ad239247388ded17ce156471e83e11ca21fd4416819502360a3402d80c701920c9c28d8665092e0b8c08c809a832b3b7c0f9860f049e2bac0f784390c2a014c05f4193957a0ae475e8df7189206cc68d80b100561e5c6ad8adf04ee348c6988d39070e13ec52b81e9094a0074719825f19be378c4d58deb0a0a0a3407d8edf0a8e280466687d31ce226244ca859309aa0a6c72483cb1c7a0f8472887f5105a119c66e8c5d03e6183c1278aeb0872155407b83cd0752195c31482b7018e033c21340fb82b2016c09d80c701920aac28d87630cca1c1416e815481c339241e5860f0bda093c7588498812713a40ac80c70192146c55e848117861f7c26f82dd000901ce0bc862c803b03ec76f8c490366346c058802b1ab607a43cb8adf094a37dc6918cdf1ce2007475e82b9032633342c980e1018e03240628c5d02a2119c55e8e49012609dc130839309f600b42e88d310ad237b42ac83e10fea20b403987a71ca207cc71f4193803a0ae475e8e7101f63b7c62481b31a3602c40158d5b03d21e5c56f84a51bee348c66f851d171a1c942a38de3086e2a645498cdb0326031c06480c518ba05442338abd1c9230240968261072606540a0829b005a37ac1f085d10fea20b403987a71ca2044c71f419386560802089cab11c16383415888e3115a16ca039c5e515d612cc76b823109c1007673880fb1dbe31240d98d1b016200ac6ad81e90f2e2b7c2528df71a46337c0708661018e03240628c5d08ce04b40398ccd012613ec0168abd1a6215a413b8ded0ab209a46f181f31c7e044c68d8c490056348c62e8cdf08ce04b46ad80930ad237b46988abd04ee15640f98e3f1bc610dc6fb81b301621e5c56f84fb071609a417681e9094a00b4738843312e20afc2dd83850fea20b400e857d031e0f2400d8bfd0982159c5b882ab01d629aa00ec43305da0a343d384771d5a07d42b182e7023613e45e1846f003a064c15e41139c920f841e582611ca21fd43d3882d05ae3ab423b407399be312407080c518ba119c09680c9018e198473880fb1dbe06cc68d80b10056356c0f4879715be12946fb8d230a3a2e343928547032a378c195843715322a4c27d802d1bd62af414d814104d2044c1768e4907960f8413083930afa1fd42178bc5105a113c0c78ab100e6067471f8ead1ca22fac3d387c51d622cb45f68472833b33b40ce407398123b3476789e500e60e5c4f182f70d5a25941558345112a2994394418f97c6005c618893305760c1c042878e8217295c7058e0d056230c41a388e30e36042c29b89490a750386070818e83e7378c6fb8cdf040506762b182e71522067455a418f851a09f41cd86e302ae054c15581f30f1a12bc11e84da82a314ac53c818f06fe196c55740fb9bee31240d98d1b016200ac3cb8d5b15be348c1928d311a722af413b838709f607a4252802d04c2337c07d8ccd02b20a3457a8c5d0ad22b8c1c585bb1bda119c09d82ab00b6198417682b91d7a39c41c98327086e031c0648557178a294472483e10d52028c0a887f50d723ab441689511636179476b81bb12662e7c29f8b2d1c7e378c53b8e5103d6167c3d384c881f72af452b8a8304760e4c5ae8327086e031c330842f178a113c224815109e203ec051844710ba2124489896512ce09b207dcc0b041a1cf43cf827101f60b6c3378253049a0d62106c4f1181608321acc19d06b109b64388c58841b1c9426e8421041a0cda0a8c0c9018e10dc193856309ce0b9c28d866502d21e7c13683d1023200740a84325957a0c9454184810fe513862708a7a83e30e4c0f8457b8dfa1fd4416860f0c2a39443d3856a82b7119c0ad429b9bee378c6f58dff157a09dc6988d1b053515ae7598bed057210e22b4cabd04ee34c468d8c49013233ba0fccad30e5607e2247ceb317da0ae42f3848e8acf2d7c05186b9163606ea2afceb317d911de7588bed0a7230ac23b420382b6130410145599bee37fc14d4407880e22da24ccbed0873179c24c42bf8e7a1ccc58b82be822710dc089817302e21c3c3f34113941a25c41158abd08722c5c27c82ab0842028c3548b990e92302c47f869481272af41d981130e56024a2abc28d09aa27644e3827d162e0bbc33082ab16bd151e506861e8987130c29b80c08a073b5c281453f9bc6056a29cc2b917d514367598bed180a1efc53d826309162cb42148a768a072e7c769850286ff14ac53c888f12e22abc466837f19c20bba284ca8b05ed111e223858483231e9c1278c010322183a0f7c5e903dd00ae0d9802a89a33b5c7588ec1028f2fac0a3445388a61342281c59f17e1140676f84b2845729d411544ff811a))) (q (q (ReplayFast.packedGroup 6 0x747198d1b19be312455e8013013633742338c5d025a356c13b8d310056348c69c838703f233bc6f685591c7a37dc0d980b10f2e2b7c27d8e7115262a6476f80170e7a1c944f98733162e333415584071c920f847288128802f00747198d1b19be312455e8013013633742338c5d025a356c13b8d310056348c69c838703f233bc6f685591c7a06cc058879715be0cb47388a9315323b7c52b81e9094a097c6fb8de3012601cc6f18e331ce23b7c52b8df7141a2e3400b88e9128e051200bce3d1bda2af466e84fb1c920f8472880170dd61dc403c8421151e0382039cccd03e6106423687f501f610cc474894712e216ec3d3882d06b603a426083070556212458b86e302ae054c063810b0f1a05e4247857305f201ca049c09b1bc600747198d1b19be312455e801319ba119c62e812d1ab609dc698802b1a4634e41c381f919de37b42ac8e3d1bee06cc058879715be13ec7388a9315323b7c0f484a504be054472483e11ca2024c6f18edf1bee2e3460481130e4a05441b686dd0315024e66681f3012504a655e82771a62346c6f181f301f7346c0158d231a6234e455e8277070e06cc05881e90f2e2b7c252825f19be39240494017957a15f436e87a701f62ac47068be3002e30c445782bb14d604a412182ab0945024e049860f19ea093c1ca80fa81271fd468d853f1c92183c12780fb028e397472f89630125062e3d380fb8fea39246738146813737dc62481b31a3602c401587971ab62b7c55e82771a4634c469c838709f6062c5fe8cdf076e004c0ac82d118ba04b40a08ded00be2c5c155805d051a09f43308a890ab20f8400e8e33065a07a4252825f1c922f9c73887f5105a38f4728879512ea2a4c4fb809b0ece03ec1ca87a68317004c4fb801d1c66346c66f8c490026063c66685931ab62af413b8d310056348c69c838702b20b4462e85691bda156471e81b301621e5c56f832d162e0aac146827d0cc207a4252825f13ea0c1c738898f0dba25c42dd83851c921fd4728882d0f4e03ee19380fb1d5a3ac45f685391d5a004c0ac8abd05a20a3413e8661162e0aac4fa898f12e239244bb8e71060e27ac06480c718ba295c15c815d1dae0bbc0c580e30385063e3928159162e0aac146827d0cc20c9c4f58767060e03ec3a4874f0e96323417241479d662fb41e58061905a018415c85e680c330ac030414591d2223c53c836d004e0302054c2b91d7a1fd452b8e330dba16ec3d3882d15d6179c76b80a911d2251c3ad888f14f2051406040a99d7a392430786151d66122c2cf8263165a29dc13c825c813727dc65c40939c9237dc30a84f303d501862868a7b1d5a0182034c2c7141a2182011c54d059d004e52b801d157a008c04982ab054e004c4748947038a25c410e863702ea21645c08b9b119a02a449d85c88027008c55e8093054e39c400e8e33189206cc68d80b100561e5c6ad8adf04ee348c6988d39070e0cb466f8547199a164c6f18deb0ab238f42338c5d03e6106423687f5053e0aa41558a57013615f476f828d03d2129412f8df71c920f2c307882d049e051c07b805308523ab47588bed0a72063c39e827d00d206fc06480c70cc210a475683a91ce238cc68d8c490fe606bc024878d05fa153443e8bad059e088c60784c7082a004a0c7c2ab1dbe2804210876314160ae44da8ed70a9e29ec1ca861500c1051e20c860f049e11b43fa882d0af615ac72e8e5f180201644b189290cf605e2049c01d1c66008c2a38ccd157a34c452b809b0afa3b7c58b8a1f0e7a055c0a985051ce2024c474894700e60be41b940739d5a01ca049c023157a2c5c39e8e710a0a026c2be8a1f003a38cc2a38ccd1a623b7c2d0809301c32c5c0a9828d0ffa1fcc14040939d5a37dc62481b31a3602c401587971ab62b7c13b8d231a720e1c27d8cdf0b26378c6f5855907c207a4252825f07961fd441689331c7a39247288b1702a6055c66e86e318ba1fcc23381f30a720ae40094073989206cc68d80b100561e5c6ad8adf04ee348c69c8387065a337c2c98de31bd6156471e8433070a07a4252825f0b761fd44168b1702a6055c39e8df719ba1b8c62e80c70fe6119c0f984190f4e11dc75887fb0c762fb4179853918562b0453d8061031e05e2030ceb10c5a32f2009ce490c1e093c7588bed01c23b5c0098a7b05aa3b4c33d807280472af452b801d1962016c09d86610556008c474894715120afc1834023803a026c55e813b00b612043ef8661018e21343f980930afa0aac064816705fa2eb4327887d059a2af4240814705562c6455e857d02b212041468a5709de089425b869700461cec4f88c351342018460789af031a31540e6876480470aac2108763194626bc05e8d0b0045051e0ac8a5709de08943928005084221f43a487e0823305ac064827a813700747198c490366346c058802b0f2e356c56f8abd04ee348c6988d39070e37dc27d81e9094a097c66f8ebd0572026c75684670326026c7568c49003a38cc55e813b196231740ac85571c920ae475e81b31a3602c401587971ab62b7c13b8d231a6234e41c3832d03d2129412f8be71bee13ec66f8467025a07e46778ded0ab20f840f685e51ce21fd44a88ed714ae016c33081190316333471e8e51055229fc14689f103e60c9c277860f049e3ac476081470a4a0ea40298339056e) (ReplayFast.packedGroup 6 0x127c60b81cb02ae31043f38b510f3a1664524894105e209c461741cb893e0ea4606854d0aa215cc53f8ca5162e06343f9804905560aa417e86c5059e2eb40e581ce85670b1c57241238a2e048a157cc49054f06f40ef41238552048a14fc0cd17b6394212ac24f0e06095465e8afc85372964565880d107e03fa104c733041205d2145c8a9193a1b1c4ff4285907a0cda13cc7031da609e2056c949128a02b213cc5e904aa09e213dc5ab1da62b1c5a34279958e16ac5a3427397b639441d787f512a22b3c2d58b2d158e3b4c0c8870284d32a4c2044263851213aa12fc01f1585097618e8895089a0d5a0cbc87b12ba303a0a1cc65159d007e00f81971bda050a0b0c5db02c1096628b82a908a5095676c8bf284a73ac431642519bda12c2126cb4f17cd09262a08be6847b15042e8423b969e16ea0dcc1b9074508ce2b08e3e845725cc11540f5941603fa043c08709ea03d2118c443094908be53386a2816f02dc2cc8082807711f401d403382b200ca0e8ccf319ea074412c4181858e21820bfc17f03020d42112c31d09de016c4268c2083a7074c48e420f8a421f920f5c2ef03d5080e55e857d04060224419820f0b61081e37e83af1cba397c6008e5112c624a40dd8e3d04a2081a096c4f90fa604b2111c5d717ad04b613f812c843f1dcc3bb8578841b23bc09240558e6605d41638054840713e43e982d683f32af415284ad0f1901e655e828d177e1b8c13e808907560b0c155873d041e08da026ccdf072610dc7388df71ab63b7c756804d0c4e295c3928a0d171a20f437785eb122a0e4418c8079077d01366668de31bd637fc0fc83e1009a102a0fcc4930571013656a804d0b1507be1e787fd04fe09f40ab81ee83eb0c741e787fd04fa07ce3f3815702a6031c0d141ef8602113411941ed8bb212bc4bb898e80770c7c01d41eb8bb6141a0f4c481081d022e046808b0d5d079e4e48c1483c713a42358c208133312462e8098838f30d42e641c394f2295c474889a82c31acc1be8160834711340d1416d82da116c0ab8526826f2cd40ec8be317c22b0409b41bf836604e41dc81b907462b7c0ec8b35009a09420c5cd31189231740dc818a837b2cf466f41a98d6e0a120cec11f017106561578122832721c449b418f819211920c5cd39076500fe199803e828b0bbc4e9814482f3144c159415b85ba11d433241478aee02e20a2c28b05dd04f61808571097904b622687fd07e504a64748c8e82271acc0b0410b8162085a01fc16902d600fa07dc7870ec903be33d80e5989231740ad409399ba024a070c03918f502a623280c70cad026e2b181a8812731242c3407398ba15a2034cd1b1802016412a858e809b2f8c5f08ac0803b2d5429983f6802f0e3c46940138026005c026801d0c95018616385be803b295c55e801701ca017c02e8013153e1cdc0c48aa3003a142c32f885101421e542538705027e25dc046813d048500b655185751431005e0098a9f0e6e01843d587a9058e28145058a07002e214432f898f12da25d40348b9b09de333455e82771a3631240158d231a6234e42338c5d037a0f546f18df7036602c43cb841b09f6085c22184a5005a2a1c7248deb1bfe14147388cbf0dba02843828cc5102e05640f8828d194638cc618832d15aa1bf471e8e51012615f434b80730f561ea41638a57153e26bc4db805511a208d45b2858d074a17141eb409389de378c009865f08ce09dc6fb8d1b19be31240548ab103c633cc3c185b3110a03041778ac10c46286c22b82ca80c3004c54f873714ae02840c489b500261cdc00b80a114ae2a7c0c48cab15461b5c666865f0f2220e44188abd10a237dc13b8d1b189200ac6918d311a72119c62e81bd07aa378c6f58dff036602c43cb841b09f6085c22184a5005a39c465f86dd0e0a331466f815100c20ae42e18a691362392475683470d2e2b541c583e10fea024c67981bb0f12028c4b685b28127078c5588e3f1ca20cbc76f81f1015101ce32f811b0ea20a340ac8b49030a10b401c86b10c7d018600981d70e6e2a7c03088ed11de30d45b28b9b0236024a030c01303ae1cdc65f80a1198a2a7c03087ab17360b1c0394093851a30e2039c3270cbe057c40b81f1071e2e2c060888500d6234451184f680c3170c382865f157a2a7c39b87910dae1a2c14e8697023613e410f862900c22e6c0e38aad068a10b41398b4880c31b5c32f8c9702b228645a480ef14d21e242168039045e25946124017957a004c54f8737002e004c40e801c802f005c3d587a919622e6a00bca9f0e6e295c0c48aa3002d00760098a9f027e2b4200bc36108b1004e00e8e331a36337c6248017076e2af4009809b19ba31740968d5b04ee34c40158d231a720e1c5fe81411bda156471e805d1bee06cc058879715be13ec7388a9315323b7c030873d0e4a27cc3998b17199a0aac1b4840708320f840944061803a38cc68d8cdf1892005c1db8abd0026026c66e8c5d025a356c13b8d310056348c69c838717fa05046f685591c7a230c0d980b10f2e2b7c1968e7115262a6476f81e9094a097c6fb8de31562106423687f500c22af466e86b301ca1dd42ed8b8d14ca1084283832b0e0a2c5c37188e5115e054c0b881730cc21ab43f98355011a01ca030cccd073205e407d824f1d6610cc5f685bb00c101ce16a8248802f)) (q (ReplayFast.packedGroup 6 0x333409c81b30a86151456f8de3091a027437b82b91d5a39c469884671c6637dc55782c710a6185c66d8e49017213f464e8c750dba33745ab81b1031617b412d870b0dfa1fd45f5896f165a29dc5678be90f4e39445618c31051a03f20deca9914e6291a0dac2b91d5a2af45518a6904d602bc3578143011a14bc3b14193928e0f9c1f28a89055621245b587dd0325061e0c38cdc835b029c6ad8c49199a04e40d985430a8a2b7c6f1848d013a1bdc15c8ead1ce234c455e8a5d08ce38cc568818b01a207640c38441039637dc55782c710a61c2c72480ff02ea02e41248c750bda1b7440486fd0fea2fac4b78b2d14ee2b3c5f487a71ca22b0c5ed8be319de2b040de858a830f1bdc52e86270d9608bc2fd833b02ea02e417785d507ba1a1c06081b513fe20fc41d885d140e2532053cabd013a297431381250b06196c3ce8a9915262604521808d154629a405386f9152a272450389e70e4e08444b286cb041218043068bfb119e0fc40d088910975029e04e8a5d0f3a290c5348aa30cb62604046811f0b0639240928a93153200046ad8c49199a04e40d985430a8a2b7c6f1848d0dee0ae47568e711a622af42338e3314fa029c39e89e902ba12440c383a719ba06fc62e818b03b224c42f682071ca22b0c06681df19be14bc28c41878cb602743ce811f024a029c4f482e113e629f452e8a431546160c7248d5b1892333409c81b30a86151456f8de3091a0ae47568e71157a119c3138e3315a2061c0c58df703b21c2c4988ac30bda39441d787f517d625bc5968a77159e25445f48ebd035a1e9c4d989a11cbe23444848c1c842312a410583348413189c365868712b220ec40642079d5a0ebc3fa8beb12de2cb453b8acf12a22fa40d687a71342242472f40a781b62af466684671ab6081c1d38b3f0fce33740c58ead1ce202742c18e491c66356c62481390366150c2a28adf1bc612340ec89310bda317432d879d023e29f452e8a4314d22a8c4c0808d024a2a4c54c80010dee0ae46988abd08ce029c18e81bf12ca089c04a87f30a5e337c0ef80cd158639441d787f517d625bc5968a77159e25445f48cab0f4e091c3b442078cb602743ce811f14fa29745218aa31302160c724812515262a646ad8c49199a04e40d985430a8a2b7c6f1848d1d5a39c455e84671c662b440c581d9126217b40c380a682872a8c1a28cab054a17943b3896f048e2cb437e814314ed06fe31386cb0bf60bbc060833b0d0e0fac60e829d10760c3c565860118c61aa20c3c65b0f3a2604046858314ba189c0e5844d12d2329c257836b04ea061a053ca6905723ab47198df70e162b0c72883af0fea2fac4b78b2d14ee2b3c4a88be91d7a32ac3d389b304de1b74123876f015e1a84053409d813a2af20bfc6b30d5d055e5cd809f858e214c0ba409d8246027c66e809d02a30ea431380f714ba29e40a8831d089a10bc4b48ca70bf6249c497892b0d5a16244dc40ff89ee221446681bf11a1027e091815702fe15d40ab83a9013a048c07f8441171a027c23c897a82ff0a1441e87250c4e172c5338b8d0bd61f8c26e832b05de21f450d863f022e05fc3a7817308420a0a0e5c31d069906fe1958bc481ff297407b883d0c4e2f5c63685fb0eb20bbc30f80ff0df22a6451781451379055e09181568373333462481b302720ee40dc8adf1bee336c71981bf040d055e59e815701ee027431386f70412055c1d4857501b6072a104c2c710a61f940ba80b9147628bc30b8c7502ee2bec4cb80f9073a19fc2618708839713e43e984d882af2cf46ad809d0aea03dc66e8ead0c4e378c0ab844d063a1bdc1d48a5d08ca10bc4b480cf194e17ec13a822f030e05d40e580b883c320ec35a8686839f254412a41cb858e2e6c30b8c7515322a4c5178a07130a253426b41878c4e08bc52e85fb0dee1e7430c8941011a1f641f7896112b2224425d833b05de03041f6868707d60c3c41f829b04822a64524415799be333462481b302720ee42338c5d0372085c56f8443091a0ae47248ebd1c6637dc66d8e711a62062c0df870b126217b42f2815700ca015c03686dd0dfa1fd44a88acf15fa3b4c38187a71ca22b0c5ed8be306e1055e75e82b9199a31240d98139077206e410b8adf0886123466d81bf126217b42f28d3104e6055c0ef869717fa13042a54157999a31240d98139077206e410b8adf0886123466d81bf126217b42f281bb03be09ca09ec1c50209027604e822b02ae113418e83a914ba03dc3138465085e031c0648969194e18ec05b8275128a25240a9829b101a04f20abc583155e08242bf413d93860c5a04ec09d0247196c32e8661075212bc4bb844d0679042615980b8813b042451d809d050a07ec1d4872506be283418a81e1058d0276091831d089a0272091c13d06520c8c2b98079018e048c3f9413d885215cc10a828d07520d9452e80f70ae6189c606849f0422086410d81cb182e055c3f38b510b321b1443e844105e2108c5e282710712061c12241238c76127a084c547039d02761d48573183e0c0404e812314ba03dc3138465085e03244b48ca70c76306c05b8413006204bc0a98109027a29fc2d7892d09ea165a0e7c1cf0a0a0ca419580f710a605d406d863b093e1e320e7c573039e085624284830fe601e20e7c3a9181a1bdc52e80f70c4e085410882190436) (ReplayFast.packedGroup 6 0xbbc060813708a1032e37b8c350e7623bc1d68abd14ba189c1638b9b0c2e05dc63a8a371456281c4ca89970196259433f87c3040601ac07640cb8dee0b1c56880a70c4e2a6c07a83cf04ea01ac06540f5895e25dc5a683891092032a020c0a7008103b61ef80c0814f2a4c505817a808303e404e86f70572027c27c8e711ab6312466681390366151456f85431a622af452e84671c66036c00088ef024a160c3ce8a931c922604521811f1bc602345518a6914fa1234053831d001e1f9c66e8c5d0316076449881bf12ca0e3c04a83cf0fe63af42978cdf03be03345618e51075e1fd441685e512de2cb453b8acf15d61e9c1b181210742090c1328040814f356c666809d0dee378c477879d023e29f452e8a4314d22a8c4c0808d0b0639240928a9300020ae404f8e71157a119c7198df7014e259404a80ed074e337462e818b0e162b0c72880f500f103b604e86f7000223bc2c18125152629743ce8a43023e260404680a7088225945348aa30c4e2b4407f80c101da27cc0798bfb099e2342076c0ed140e20340578781167a1d9a076c9ff06562f143ca8849015e21c43c280ec81f31bdc04f8abd01f20c740c38441071e0f041e781430dee027c1f4808a82872bec1f4814281f31bdc55e8a5d0c4e0b1c1f481750172185c0bb8c75140e0e7407c867719ba04dc06084f708f5050e05c817505de0b1c30b8c75140e0e7409b80c081171bdc05c817512ca055c163861702ee19dc0454137929a117c42486ae8117281c55e8aa314d228b409b80af011504de52e8627140e265c40680af10761c5c11b40f59ab6312466681390366150c2a28adf091a336c59a8931075e1fd44168d31157a0f3c3f98ebd0a5e179466f896f03be2cb45588a770c1e2b3c1278aea81e70fb44708c13048103b647080f0814f2a8c52e86270d9617ec17780c106761a1c60e83eb10760c3c120896d12b223344488b6d167e0fc204fcd5b1892333409c81b30a86151456f809d0dee027c61a8de3091a1cec32e88e91c9223bc1d682b91d5a39c455e8a5d08ce38cc568818b03b224c42f680a701d21be454a8423139213f4505887d11f2397c37e87f517d625bc5968a77159e25445f48ebd0f4e15f472880ed063a1134198813681db050c6fb8b9b0e1628ac56182b10416298410840a7813e0eb407684410396029a076c09d0dee027c61a865d11de23b452e862701da20fc07a40ed81da2a645398a450fca0f7419d86830f6a1c52076c09f013a029c18e80a504ea3ab473888e91c9238cc6ad8c49199a04e40d985430a8a2b7c37b8c351bc6123423383ad15a2062c0ec89310bda1cec32e88ef0572189c07686fd0fea2fac4b78b2d14ee2b3c4a88ebd0602072c21e8435089a112c7388e491c66356c6248ccd027206cc2a1854515be12340ec89310bda2b4462e82b91a622af41638c750c2e1b7450386fd0fea2fac4b78b2d14ee2b3c4a88be91d7a1e9c2be82591ca20fbc561808d019a010c56580f303a20a9a0a1ca99173503b632e86dd048e1acc60e85d50a0d035e39d865d145629a43f28a01101a0f740d440a79d5a39c404e809f11d239247198d5b1892333409c81b30a86151456f86f7186a378c2468467075a2b440c581d9126217b462e873b0cba23bc15c8d31157a37dc1638c750e161b7437e87f517d625bc5968a77159e2fa43d38e5115862f6c5f18be115820a9a04fc09d14ba06f4076809f0df2272454a8a0b0c4e064c36581431cba029c2118879087605d443e84fd01d2356c6248ccd027206cc2a1854515be378c24686f705723ab47388abd08ce38cc06b831d089a33740c581d9084a17b40cf8a79125627020cfce5d1c921bf43fa8beb12de2cb453b8acf12a23af40d080850e1a04de1aa82ac81af03b4053809d14ba027c211887902ea10ec37b82c7193a2abc7248d5b1892333409c81b30a8a2b7c6f18df719b6035c54a8a0b13921be42608065037a150c24682b91d5a39c46988abd08ce189c71986cb028639740cf8b5702ce17b466e8c5d0362062c09b870b0dfa1fd45f5896f165a29dc567895117d23af43d3857d1ca22b0c5ed892903be02142978cde833f29740de86f913922a5450586270d96050c211887d09fa03a4032805d15a2067c52e8a95140e282c4e486f9154629a41358211041213fc021419f8eda27042be88910b72331c0cf88910b722eb420e8634833f0c145fd419394ba2a5450589c908461be44b28909041608445348a60828725844ac821081db029c37b83e90681027e05386f7013e2af405381ad030e110404e8a5d037a356c6248ccd027206cc2a1854515be378c24684671c66081c1e0818b03b20e9c55e8187167e0c7411387f308820f044b3896507561f9c7568e71013a29743138e33032639240a1893110f217b460780ed140e06d452389e710a503b60ae819f0d9e0bbc32a89c310e202bc0da883b18261abc61983210f6603b20a1c09d0dee02e47568e7114ba189c7198e49126217b430b8e4908820f0418e896712ca0ae47568e71157a13f4503821505723ab455e8aa314d209ac05786af028602342978858842b291c4f38c9d02ee074c16583530cee17541bc837706f61b7402786fd0fea2fac4b78b2d14ee2b3c4a88ebd0afa09640d0812f01c60a0c14a8256840f2af405381ad074e0eac3f38d5b1892)))) (q (q (q (ReplayFast.packedGroup 6 0x8c41308e491ce234c4756804512ca064c6f1809514fa1c2c0ef884b17b22ac42f687c904661fd47288066808b2a8c52e8627008a0cac4f989e7178a2a54170815d067630741f581a5119901163138b61047e10141e18c1d124a0b8443d84fd008902ae1738a6915262a6419589e7178a18cc55a8039153a304c5e58acb06ba03c425487850181027e27c82e7011a2a8c04f82e715260cac4f98bc50c662ad401c8a9d0d120cec1358691166d027e5b0823f080a307449285f10089019e3d38b96808b03041c68b9280530274020843707261fdc42787f90c4e2af42ba809f144e1fb451780f715322a4c37b8029157a0e4c2ba87ed144e189c21b8a2f01ee28ec54c8a93155a208c04680ab12ca244c4858193008a27cc4f380ff05c2147c4d0404596c208fc20183c507861ffc2a48ab50c761e3457d8b7701b20304155824307da23843ca88051826019c02240ab8c4e03dc51d8823011a2ab451785750fda289c055800100a2189c4f989e701fe2a54170815d07d60cea055cb61047e10141e28c1d124a1524170887b0c7627a406080ab01fd00a616383e9017205d46218c9d18ea27fc27e8a0701a625940c9867f0cee00a404686ad0d5e2f1405783230f1a181c3f3810f018210ac57d40298aea2d8411f80ff078a0f0c1c68549051607dc01481cd050d034e31381e1140e13f431380d3011a010c648880d01ce243c43d8045100e0882073c925084608b2069c62716c208fc2018405078624941a7898517961ffc46f880b00890276073809d01ee036c55e85751ab631240d9802b0a8a2b7c020884f1bee10dc1c987f9199a119c0c584fb18ba189c66f8081046209847248e711a6229743ce8aad0312208c5348a73011a03bc06480d30fda25944b38ead0326378c04a82b914fa1c2c0ef884b17b22ac42f687c904661fd47288beb0fdd034e31380410726032413a87ed014e034c35b86c307e9034e1c986870d120a7401c80f906560c8c3c684d316c21f9c0c283c501a6152207cc437178a1aa415582830e7a1f9c5c8870e81df05f41918b88813b03dc04e40e7841a039c47681750dee2e6a073c20d0139035e01c8a9d18f5027e2ba8393001a0224419832b078e2d8204ec6f702ad01e615c8251166a24c437e87f5105a17944b78b4714ee2b3c57587a71ca22b0c6f180cc80db1e9c1278c0100b203bc307406580f2019406b4041808207ec04f806d11da0eb461a8341089a0c741ab822280db0104392806d06da2af404f809d088203e204ec09d008220f403686e9157a1c941b682a501ce07ec313868119a2175c05c85a50eb227fa07cc31d0402072c06383a702c60a943f9812b0506081433740e794ba189c32d879d1302290c38b8c2e80db027c020809d01f2110418e806d075a0d32036c09d0082027c07c811f063a01b4330838e80db0a1452e883d00da175c31f86b108c101b61428a5d01ce01b423040e783f60a1407c84410c4e20f455e82ef0182039c22b863f03960c7410080c902ce0e9c3ac875703e630b459484f90e1a045c24a810c823f2974020865b0f3a0a14080c11f08c103fe2108b6b0ed103e60fd883d0e4a297431386810bb6175c61a81bd0bf6334448f806101820d044ab895f0b4a2cc436d821f159602bc23840f58c4e03d4084869f0d361a1a07ac65b0f3a0b4a065c96712ca29740fd87cb186a2af40de87250cb61e7414289811486047c0468aa314d2030443384f7110a108446686a10ede2daa04fc041157a1c9404f8b3d06d9027e04e8a5d008207ec3e58c35157a20f43928627013e25942208967019629740fd87cb186a2af40de872501b6196c3ce82851486047c53480c110ce03fc21083a70fce2c5a065c6170a521d643a882ef084218fc33086e2813f1a0403087590cb6185a03cce330f4e14b406b4041813e010402e8065113a13047388d5b1892333409c81b30a8a2b7c2a18abd013a119c7198cdd031603b425a825100f2378c0668bdb03b2032c220805d00ca2274719831d0b020e3c03d83cf084a0e1475e87f5105a17944b78b2d14ee2b3c57587a713b20402065c0f9019603d472440cb9c66378c5ed8abd049239441d780d70fea20b42f3896f0dee2cb453b8acf15d63af41e7827f01960e3c06d83ab065607e41f4863505461c4a03cc041013e03e46ad8c49199a04e40d9854515be119c3138a5d157a010466e818b098203b41288543096a1be404f8e711c66247c03c844b166a048453c892b13720a340fa41219c663924498809d1c920c7460d805d00ca227427c8e331bc6165c0668bdb00f639441c287a70a4620b42f3896f165a29dc5678aeb025a3af203cc09d01ea2af466e8ccd1ab6027402084c1013e39c4233818b01da378c03c40f991de23b421d804b02ea0eb437c806500ba2e6c51582030ed903d62c182df0f362aba03cce491c6631240d98ccd02720ee410b85451ab62b7c118832d126237dc02e8065113a1c2c07a8abd0afa0f3c3fe807881eb3af45ed8e51075e035c3fa8aeb105a1402076cc5d1a622af46668d5b055d035e6fb81908083010454c8a730a9d032e1e7827f0f1a0e3a030c5fb0935010637b80410cb619741a080608083029c37b809f157a29743138041186a23b41d688ef0e762b44065831d089a072c0528969079e09d406b82c70c2e31d457d8a07132a) (ReplayFast.packedGroup 6 0x1e5c698802b0de62d540858443070e12d449885ed19be03345ed8e51075e1fd45cb80198f4e093c1378a1d0c1e025407240038002004c4278e7100ae00b4000828d157a356c0098cdd0246014c2ba83a9009a295c034873d0e661cec1418a7f05560aa40288019000611140ba401992d231846f18ead1ce23924000801308962af413b8c490366346c05887971a6200ac3798b55070e337c6668c5d0ad209440858443096a38cc59a824d0bda03345ed8e51075e1fd401e8e49199a000455e82771a62346c00c801b010e03943d38040807b39c4756807b009e1e9c60f803c80d300040098abd19ba01344b485750752295c091802d089a28045058a3d146a22fc2a780690dfe228c3b489c1183e1cbc1c14069940e282c27e832b058e011c059809118c221f44c2859718b6338c4b0804f12b202bc25340579c663ab47248cdf189233342c98001157a09dc0d98d1b01621e5c698802b0de62d5408584431ab60e1c25a8013065a378c49885ed00ae03140b68ebd00d22f42022ce4900022af413b8d311a360112034c7f50dfa0ebc034829e80af3ab47248001157a09dc62481b31a3602c43cb8d3100561bcc5aa810b08860e1c25a832d126217b46f18cdf199a31742b48045819a2f6c72883af0fea01b4022405180ae05fc04885310f5a11743d840418c1e1854020403d97d23af4021402d8002004c226832b1ab604fc2178969005a0cac0008013089a04fc217896908ca031c064805113da378c55e8001051a014439e8283055604fc52b815d0e761ccc7568e711c92004c2258277189206cc68d80b10f2e34c401586f316aa356c1c38ccd19ba31742b482510216110c25a8e33166a09342f68123057203345ed8e51075e1fd45f5818901ee318403380b9185a21e408e89a108c6063434789a701f500b6320806b1d5a39c472480010026112c55e82771a3634c4624802b0de60e1c0d980b10f2e2d54308864111de378c068810b088612d47198175065a09342f68a01141628645348a73140e139452b802d027e333466f82b90dfe19643b48993072a1bf43fa8bcf008a3af43d3845b183e0a647288c5d007a06ec12f406b91de0b1a033ce711c663924000801319be2af413b8d311a362504586808d09220dac0728ebd0c1e073a028c00100262af466e802d14ae048c226828d1402282c503818904d6045435486ad0556023414181530b5901361d481ca80031e8455e8b3d0001010e75682b904f101062af8ead057214e402140018082000441e8725157a213c21b839317ee07fc1b6804d05ce13e40fd835f06560b1c5e28ab50c362a7420b404d80820e4c21b8b8d06562f1452c8a0d0e4a18f4377883d133e1a543f1868f05ee0bbc43e86210556045c16c40459d5a0ae45f58be91779010e567825304f500060208abd03fe000406a80408063160c557402995d617a44b78b4714ee0ae456740018c4e010455e809d15322a4c0008031120223b45158029008210dc42783930ff2019c17381750fee025c21b884f0726019c21d80b9020a037415586e3086e031c1e7878d00d603843194029805201044278df7086e0e4c3fc8d5b199a119c0c58abd000200c447681751bc61c2c0228ebd0dee185c50384fd058e02e464e8c43120a2974211809d145623f44808a931532189c026808d010a02240218c911a160144191878d0fce04bc0f68c230ce209d42d48265047101461c9843707a62f141a98bfb0d5a1ac43ff4031800202740148a931532010455e80510062244c04088f3157a0104427843707261fe404e80290002014454c8a930062020417384f914ba05d40458a431156310c1458323013e031c3f987e702220a34338409f854618d44c740818dee0b1a018c041109e10dc1c9862700ce00c427c884f01be0c3457289770972031c1e787f30fce044461182ef028a1be444b4031808210dc42783930c4e1fe403384f905ce29743fb817513fe027c3138081193a00c43178645034a2342040c0b90dfe1da4322803104d6020204fca431156025e64e828b1a0e0bec04b80c7097218d44bb8bfb01460c4a04bc32309f20b5c3c687e70222308c17781450819020601c868880cf0b9c19588a9114e2f143198ab50876035a028c001013a00a45498a9914ba010421b83930ff2356c66684670316213c6fb8abd0dee0b1c1f480b902ea310c64e8c7513fe378c27e8a070e16011475e857d00a22594489890b032619dc0338a69195602bc42c40679486013404686af109202bc43884690f79014650384fd14ba00c4069404d957a15f44278c9d086e0e4c3fc8b61047e0f1c1e18c1705160d3c191878d0b1a1f9c3ee831103d901166ad8c49036600ac2a28adf0082213c6fb843707261fe46668467031613ec1308e4919be0204118823d1a620132018c627154629a4135868710760bfc021896d011a233c5b08bcb07860d3a000c09d00522a4c54c8a5d008210dc1c987f7109e189c55e805101b600043ce88ef1486208c5868aa3011a01141738ced09f20b5c018809f12ca02ac5b0823f08060ff41ff840101e60e343ff80bd1a0e03a404b803901821574609834511e10116020843707261fe4313802911de1e74411808d14ba2af45218a69161a0004028809d15262a646ad8c49036600ac2a28adf109e37dc6668467031613ec62e8cdf0102)) (q (ReplayFast.packedGroup 6 0x4a001cde3003231240008003171a33341468abd04ee346c698802b0de6356c1c381b301621e5c5aa80131c660764014801f0002000c5c684f90fa6004c18e8042803f3ab400f402994f2295c47489471ce2337462e8569008200f200fc0010026112c55e82771a3634c4624802b0de6356c1c381b301621e5c5aa8de301a2042c22184b5003210cc71981d90476000c0838cdf171a333415c8e71063a33742f68c5d0ad2033456183850fea2fac232804d0192031c52b896901ee12844a3849101ca10643d38be9159e2bf476987031d7a18ec24f888f11aa02dc024861d10fa083c0ba8923152627fc1898949128a281c05740198002004c42780010026112c55e82771a3634c4624802b0de6356c1c381b301621e5c5aa8de301a238cc59a8003005200b47248b8d199a39c418e812d003e3af454c8a9319ba01cc00c402d8002004c5c684f90fa60c7405440298002378c009802d1bc60004009884f005100b64278ead1c920004009844b157a09dc68d8d31189200ac3798d5b070e06cc058879716aa03440858443096a38cc59a824d1ce217b466f8003171a333466e8c5d0ad2011454c8a93005900a672480010026112c55e82771a3634c4624802b0de6356c1c381b301621e5c5aa80d10216110c25a8e33166a09342ba8ead19be000c5c68ccd051a0ae47388365009a0c742268053075217b462e896908ca295c2b480c7019203345ed8e51075e1fd45f580f700520394307824f17d22b3c12a8afd1da6094c75e861504b200bc60f863b1cbe02fc24f80b7009218a4486834906960bac0c18c551a1500a600d8b8f0606065c03f849080070004009884f157a000c01488e914ae251c000872500260db402b40298002000c7388e490026112c55e8277189206cc68d80b10f2e34c401586f316aa356c1c3851d19be024c0a082510216110c25a884f1c662cd41268de3019a2f6c72883af0fea1644195802900b2151c5498a990e4a0a340f78ebd009e2e1a02cc18f015100a60148001157a000c00985cb14ae13c402bc8c111663374276835b181607aa014cead0002000c7388e490026112c55e8277189206cc68d80b10f2e34c401586f316aa356c1c3851d19be024c0a082510216110c25a884f1c662cd412685ed065600a413485471532392473887251bc603345ed8e51075e1fd45cb804f8f4e22cc1378a1d072a30241878aca8053000450680130e4a048c026896914ae2254278856d149e0cdc0b082ab0ea62c5c4cc817302e20ec2001c0010656004c55e802909f2026c1958ccd000600a4000811b051a13e43e880431ab62af44748a7914ae337462e8569128e38cc7388013007b07d475e80010026112c55e8277189206cc68d80b10f2e34c401586f316aa0e1c128810b088612d42198b350476337c6f180cd17b60e143fa8591007a2e1a021c001002602a455e40298002004c4278001157a09dc62481b31a3602c43cb8d3100561bcc5aa80291ab60e1c719832d199a337462e856913ce39c400180431bc600a400089e700262af4513815d009a25a419584650192031c7568e71089609dc62481b31a3602c43cb8d3100561bcc5aa8d5b070e337c6668cdd18ba15a4128810b088612d4719832d000610cc11d85ed057203345ed83850fea2fac4748a930942124407284190f4e2fa45678afd1da61c0c75e863b093e012445480b710fa18744d08c0f027a270c4e28945015d010e52b815d008323a453c8ead0002004c2258abd04ee31240d98d1b01621e5c698802b0de62d541c382510216110c25a8433047617b466f8de3019a2f6c1c287f5172e00f63d3841901ca1244447802680530004009884f1bc600040018373002601344b4832b08ca03240638abd14ae3ab4738844b04ee31240d98d1b01621e5c698802b0de62d546ad838719be333466e8c5d0ad209440858443096a10cc7198b35047617b40668bdb070a1fd4474822b128e128424880e508321e9c5f480431d7a22a40e2863b093e012405b887d0c3a303c0ba813d109202b2001cc49199a0004146832b157a09dc0d98d1b01621e5c698802b0de62d546ad83870026392400184f902361f440148e71109e02a40968e3319ba2a645498ebd065a31742b48de3003100a60008013109e000c1958e33003d00660008abd04ee31240d98d1b01621e5c698802b0de62d540858443070e12d44988cdf019a2f6c72883af0fea164400c8b86803f000408d828d09f21f4455e8d5b002639c40968ebd015233747248cdf189233340008abd04ee06cc68d80b10f2e34c401586f316aa042c2218387096a004c2258c5d08ce15a41288079166a300402c89310cf6007c5618e51075e1fd42c88029049e14fc3074003989233340008abd04ee06cc68d80b10f2e34c401586f316aa356c1c38013000639c44278e3319ba0cb462e8569007a000c4f3800100262af442783a914ae057402689690656119406480c702463ab47388e331c9209dc62481b31a3602c43cb8d3100561bcc5aa810b0886356c1c384b5065a24c42f68ccd19ba31742b4844d057222fc45488a71182378c0668bdb1ca20ebc3fa8beb147628bc07b8a99152601042ba800100260c0431d83ef093e023404186ad10fa0a5a020c8a30172019c630403d95322a4c6f1802d9d5a39240008abd04ee31240d98d1b0162) (ReplayFast.packedGroup 6 0x107c55a401b800213bc52b831f0c461ac405186af11822314048845f10a6015405c8c9d03a5003600080c10d1e14d418389f1151d001655e800d0042006c0008b1700b6198406480c705560a3400084ef1546008c52b8abd00060c7c58c80a7000a0aac146800109de2a8c3138abd00060c7c4f589f70ec6108438289a719461a5c3678a8f0e1a21f43e081b6800b0014106802b058e1edc51887b910a61c545888859099a05d450387050df2327463a826b0d2e0f6c07e806314360302015c0a705562c645398001041a18440828175058e2c4464e8421140e0f6c3c1826b035625b435440218036000c006800100462c5c02d82250cc200ac3cd879d0f6e2bec1558001063e0b1c01083ad11da30d41fd885902ea31d445040218f361e7416382ab000227341f489f71156008464e84210f060f6a015c6610556000c0118a571432290c1d688ed039625a413a802195f6295c0008b19014e27ac54c81a7152a26fc4628342801b0564000400b8556113452b8001063e0fbc01780e30d5621ec17788c50975000e0058013000600040f8821280170004001833f03e20c9c0ac800d051a2a0c33083d312ee2af458b875f0556028c3ca82e10381000e0018033157a008c00581fb00020c9c00184e70f421f2c61a804315262cf40118a5d001607ec3e58c35037a1c9441e8001064e189c1b6803502d200ac100838f194e03d4010403580161c941b6802314ba07ec3e58c35037a000419386270006010410085d9071e00846534033802600040b28327006a2af401987cb0002066201ac15b000100ce000814c805707ec61a883d14ba189c33087f300c2037c06580b880431d9c2fd821e8017000c146811b0042002c55e4021800205641938627106a057c1c78c3c801700040ac8b4b02360a3419384e70ebe0a0c02d82ab079e031c1fc866505ba0b8c01a8705056a1d945798aba8007000c00d8013157a002c54f8b3c8017006c00987cb141a2184453800b167900760008cb11579006e3e58a570b4e1274455803c800738cc0008ccd003a008c3d08d5b014e31240d98ccd027207241dc828d00020564738846714ae0ae47568e331c922af43cb8b17196209f456f818b0192031c118832d126217b400187a1162e0aac59e8a57000212040f4847f16a221f400d89eb13ee26844d787628037008c3d086f714ae08341638b1705562cf4000848103d211fc06f8b5101722164588887d188626bc685843080073af42f2802113d62a644fb8a950842091c37e8de30fea000c00d402188ce1e846ad8ccd031639c46f18ead1c9231240d98ccd027207241dc87971ab62b7c1188e33065a24c42f68abd167a337c62e80230372000c019401d9a36004c047802100fa1c1c62481b302720ee43cb81c9000213bc1938e711d5a37dc0118e49157a34c413b8cb1167a052c379809903622a7c03883d9003a0f546f18ebd04620cb43858b570dfa17b43fa802b0f4e39445618e0d186222d425d401b92a21c0c28140039bee1c2c7198e49000603b400d8b8f098230c403e822880871f2c3928a5d0c4e20f4000820d148e060408480b91412283c4b6888b082209041358c0907c6045a020c7cb107a00041938a5d0c4e198406480c700c2146c06581470cc900360008327001a2a0c064802d805a000201ac0c9018e0552001ce33073e394400140338fea00aa002c0230f42213c0008159064e297431384ef09be2f74288800506de0d9c43e8033075a00bc53f403390fa0834000832714ba189c5208841019e0b1c1a98039188615dc455402f889a072c6718075095500b6173865080572bac75682b909a100a601a81d50ab5008e0178a9f0002008c02684350c0a0ea406380c9058a0794014851502ca17cc0ca82628053008c01780010c0a0134427802b064e0ea451c8a3b144e110422682e913ea2a6454989f70ade0db41c08c610066225427884dd05de302c01485db066e31b41258595121a09b2015c0c7000200b2011c02f153e000401581650046121c24485191579008e0158023157900ae0158013005e28ec51c80c3008200f60fd83410f96067401e402b805600bc54f8212805700bc0098a9f005500be0178abd0002325c0618043106e197c506872d0ca6285441785c30261010e02180450002121c24484c515790116000830b029e13bc04783a9064e0a340a48abd054a13145c18aa6808700bc000831b005e004c41a865f0f321e42011c00102ca0a2402183a9064e1d7c0bc82b70522008a021c001064e138c1dd402f805e084a020c0010067325c55e402f800200cc3028661009a25a40178a57112a2834430800111662af464b801f09b900ce017801314b2030c019403d8dde2834392863d0aa500ce41e81fb06820cdc24e8a0d0e4a1f2c0c0836d11560402017c001005e013430280c7005b03241628033000a0d2c016402f802600ae0158abc805b0004019815909de2c5c14683db030a040c087854d0aca06ba015c00102b229fc1d4832702760a34029852505520adc019854d043204cc1674029912a1c94527401f8bb6044a001ce3300c900060018a9f08aa214439b8a570cbe000455e85c30a1e052c0c4882f00e229a4418896d1019000e55e8b3d0003000c0008a9f0d32295c00cca9f1152229c0eb81c68003000400182670025000e0008003109e))) (q (q (ReplayFast.packedGroup 5 0x8744c7808d0df601bc3c6400f92ee12ba006c02307521822005c9ff0fce043c1494009865616f2003c007109e003a003c003000229744748009157a000c25f8001001e003400340098252002c4fa8009001f000c4748a5d000600045a1803113ea1e6c627400d807e0b42005c003000227ac647400980020c7c2778a670006002454a81e313b10026001810714ce189c2c188e90dee02e462180390baa1d6c0e94007800200ec0018abd0636048c0a84005851a056457a4003800a000c00080071579001600e800b0006001400485fc8017001455e82a500410016001884f000a197c42880030012000418f8a57014a0e3c2f0800b09e2178a005c02314ae000c0048001063e029444d8aa30cbe006439b8cc5153e214c05085cd0e0a327434b842d07b50016001884f0046295c0008003063e1134002800b001a003c330865b16c60ba4052838f178e30cc29e88a506821eb442988790f5e230423181db0a621a9a007ca57001a13c400580050006006c00782ab0043000409d401b8046295c1c080251485003e4528a8b00a200ac06083ad04b9003600580050006113452b8001063e056458b805b044a0aac3308afb001e2c64028800d0c461ac4051801b0d5e230446283ad11de23b451b845f162226fc4c28450801f008c57d82ab14ae2af400180011432290c47788ed02ea2a4c4fa8105060e2a642108c9d05ee0f6c4b688c50f061e242d9400b800611340008a57063e2a8c00584f100421cf40b58169178e0db40d187f303960ba4177800f12d2023444a86ad018222e400f40218016008433085d9114a07f41a089a7005d00860058021145a2a8c52b84f10002000c15085cb141a0bbc43088c1114e142435682ab0a7a02340488119018e003c603402180160e0401086610682176443c802903f90086005838114ae13c400180250046002c52b84f115462af4010402f90f23162015c8a51516142402882ef11820304357856f10a6066a014c9a718b100961d688ef11da30d40e5871f0ade175c4b4836d1166044c18440218702295c00087250542009442980b9161a2504605808d01fd002e551800500062af40008a5702b20a3458b8a7f00b608941558661163200841558b19157a0aa4146800102b213bc5518a5700060eb447788ed145630d4163885902ea2c446218705134e108464e83a50d2e266c0148ca3024e02f448182f500150086010805100361a3c006815d10f62bcc4f88d0b0e0a1084537818c8043008c320866105560a34000815909de2a8c001844d14ae2af418f8c0313d610843b1830702ba00a46518705134e0bbc34b89a101c602f4386887d0582) (ReplayFast.packedGroup 3 0x22940078343003e22cc429401385a22af2003c007000a23a453c8a57111e005400b80c70192009c06084f1005a004a00bc8e9000e295c0008a83064e005a003ca79000d00561938000800b29e400280078df2079a002c00d0002070c003800502760aac02d866112e21e54474888f14f2009c146815909de295c17b80eb10f6004c55e8019129d0046023804b0e762e6a005c011002a002a00dc00d003a2a7c396801b017600244fd401d801a1ce400dc1c30005006608e811b0c8d004e52b8946801f001c009400d8046003c00680bb00121922007c02301761894550882105560a3c1b283bd076a10fc1648009001e)) (q (ReplayFast.packedGroup 2 0x1cdc5c888f5023a0dd43344007957a0004009800f02de09c4003843f016a0804004800b0f19004e00389fb000204d2007c00101760a02003c0010e7a2b82002c00102b200340e18013000a001c2ed805f00ba00340e186b3001e19845448c990c7d003e003800d0386321c002897100be0174474853d0b9e) (ReplayFast.packedGroup 1 0x1cabd03b9000600187390001000e001800480030034003828f0001001e0038a9f0d320044453823500122a7c0eb86688013000400d8037153e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 59, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 759, ReplayFast.get4 done.1 1] = [0x848a40410900000408000a000400004000000088020000824200000000000, 0x848a40420900000408000a000400004000000088020000824200000000000, 0x8000000080008000800000000000000000000000000000000000, 0x4000000000000000000000000000000828000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x848a40410900000408000a000400004000000088020000824200000000000, 0x848a40420900000408000a000400004000000088020000824200000000000, 0x8000000080008000800000000000000000000000000000000000, 0x4000000000000000000000000000000828000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hg 59
  · exact hg 0
  · exact hg 759
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x848a40410900000408000a000400004000000088020000824200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x848a40410900000408000a000400004000000088020000824200000000000 (by simp)
  refine peel_all [45, 50, 53, 59, 77, 87, 91, 122, 142, 157, 159, 175, 182, 204, 207, 212, 218, 226, 229, 231, 235, 238, 243] 0x848a40410900000408000a000400004000000088020000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j20.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 71 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 6) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j21.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j22.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x848a40420900000408000a000400004000000088020000824200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x848a40420900000408000a000400004000000088020000824200000000000 (by simp)
  refine peel_all [45, 50, 53, 59, 77, 87, 91, 122, 142, 157, 159, 175, 182, 204, 207, 213, 218, 226, 229, 231, 235, 238, 243] 0x848a40420900000408000a000400004000000088020000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j20.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 71 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 6) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j21.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j22.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000080008000800000000000000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000000080008000800000000000000000000000000000000000 (by simp)
  refine peel_all [143, 159, 175, 207] 0x8000000080008000800000000000000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 71 ≠ false
    have hv : Q7.OrbitH7.ext p d 71 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 6) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j21.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000000000000000000000828000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000000000000000000000000000000828000000000000 (by simp)
  refine peel_all [51, 53, 59, 182] 0x4000000000000000000000000000000828000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j20.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)

private theorem collectiveNode4 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false])

private theorem collectiveNode5 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode4 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode5 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 (by simp only [e0, iff_true, iff_false])
