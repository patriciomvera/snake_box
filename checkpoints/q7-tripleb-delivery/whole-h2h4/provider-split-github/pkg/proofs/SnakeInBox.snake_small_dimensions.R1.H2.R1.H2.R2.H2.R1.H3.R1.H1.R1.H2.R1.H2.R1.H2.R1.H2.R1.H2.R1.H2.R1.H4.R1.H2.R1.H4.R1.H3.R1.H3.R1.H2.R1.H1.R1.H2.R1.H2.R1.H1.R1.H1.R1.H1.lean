import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba16c2681d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622bc54831) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431823) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c69897)) (.fork (leaf 0x19224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1508f0)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2ac5288d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18bf102ae)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62744d88b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc558a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433865) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1776e75cc)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c32863) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61dc39863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc59893) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xde1a433847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x10a16d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a452889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x73066)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742a84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345686d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822c4568a9) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee35c63897)) (.fork (leaf 0x11e23445883) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842e821) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x103133) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b5)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c234466891)) (.fork (leaf 0x104177) (leaf 0x124818))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1622a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5b036)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x16f6d729e)) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16625c49883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62bc5588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1887092ac)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xda1a432845) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17aeee2a4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2d44a815) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61ec39833) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4681d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e434859) (leaf 0x12589a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1de1bc35867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x107147) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1548f8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0x122814))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be35c63897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1736df2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842f859) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2644a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45588d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e434867) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x10613d) (leaf 0x1e23a473869)) (.fork (leaf 0x16629451883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18ff1862e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1101a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x5702e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f86e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2d81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c32849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e899) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b448831) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca19431845) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc39867) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431823) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44e895) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c4578ad) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722c454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba1542681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b454831) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2c45782f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61d439833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2944682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c64869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3785f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62d459833) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b9)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1a433863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2844e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43b875) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744680d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x6b056)) (.fork (leaf 0x17e2dc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 121, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1706d929e)) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746689d)) (.fork (leaf 0x1a626c49883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0xc658523e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227448821) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2d459893) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15787e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16e2bc53827) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x5)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1538f6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b635469893)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d84d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c457891) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x154878)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2b452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722d452895) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x172ede2a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2644a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e29451883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e634c59873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x87)) (.fork (leaf 0x1722dc53837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13625449883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e899) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1722844c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66891)) (.fork (leaf 0x102175) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2c45782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15626c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x14622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742a84d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1762b45588b) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15587a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d432855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1de2fc588af) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x108133) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61d439853) (leaf 0x120890))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x1422744d88d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x106a0b) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1942682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x6a054)) (.fork (leaf 0x17e2dc59897) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x16fed829e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16626c49883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x188f0a2ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xda1a432825) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023e470881)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x153876)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc56831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31823) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1171a5) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1922a444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x173ee02a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2b45582d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1181c5)) (.fork (leaf 0x1d21a433849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b3)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x1722dc4b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14f8ee)) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625c49883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744c821) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c456831) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1568fc)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea1b434865) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2744a815) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc59893) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e43a839) (leaf 0x12581a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc56891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d22c454889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822c456891) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1776e72a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc31833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21a432829) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc598a3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bb)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44680d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x72064)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150870)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436831) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1578fe)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be35c698c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18e31461883)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11620c05803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x250c653894686ab2df45c083b886a7296452d820e86a3254c4a68212869f0884143434b91e22c5c49f434597da0e1c4e543438bd2254c48c432f93b60cba1a0c38d071e081a197c9df04250ca6092812704210c964b88975041d0c7e1c28381040d0c7619582c6809f0e2c1c48206806b0894045808f042200d402781228637419483a4285850a3ba218cc2851dcd0c5e1428ee4862b0a14771425184a23812189c2511c050c461288e00861f09446ff430d84a237f212ac2551bed0c2e12a8df4861309546f9430784aa37c2181c2551bdd095e12b8dd48603095c6e942ff84ae374217ec2571b9d0bee12b8dcc85e7002c6e242e384e235ca170c2711ae10b7e1388d6e85b709c46b642d984de359216bc25d1a99098e1318d3c85ab098c69d426784ce34ba139c2671a59096668f827304b23442169c2731a190b465ef88a2859b2f8c37142cb97be1b12164cbe105fd057e5ee815e815f2f84057409b97ba026a028cbdd00a10b1e1fc83e685832f943b88c750edd0aa6368876e854b1dcc35d8738851b2fbc44c8a9b14e90a1676f80011dc10a0e6eb86c31bb10a064018805100e2024109896912d62ff213ec1e917c909ee15b82bd17ca1b6c3fb4279823200c408f42778122022a135ca5d14be083a130cbc315c1097e6a28d4704b718dc5f342579b9208b46e542559bd637b40bcc6dd17ca05e2129cdd7185a3762128cdf9046637ea089cdb51b6630a46c6400b801636846d8400b84ee044c1388d7504de359c1358d5304c6350c12a825304ae096c12f8251001641cc8388cd28017002c670425184a233ba12fc25f19f1096e12d8d0684af095c68b425384a6349a12ac2611a69044e138826f04ba098c1338d891b1635dc6bc8d731ac635946aa8d4f1a7a34bc089825904aa343c6888d0b19fe04fc67e41139a3e044c68c427784e209bc12e8d9d1b3e363413a8d851ae635946a68d45182e351a13acd8d1aee30846bc427384e633ec10d8cfc84e7095467f42719ad208bc6b5426f84ba09ac6a8425d84de09c412e825904aa34846918d1b1a1e34446858cff026233f2138c2671a6109be1318d3e84d709ac13382611a6509ae1318d4084cf34a40018d2a84c734dc1128d3884c3094c12e8d2484a7095c1298d1484af096c12b8d0484b7097c12d8cf684bf097c130907120de3342130c00b19bd097e1288cec84bb094c12c8d1284a7095c1298d0284af096c12b8cf484b7096c12e906f20da333a12ec00b19b9096e1288cea84b3094c12a8d0084a7095c1298cf284af095c12c906d20d6333212cc00b19b5095e1288ce884ab094c678825504ae41a48338cc884af002c66b425584a23392129c25304aa41ac8348cca84ab002c66c425399ce09465f08ce280172f7466a4009801231b4005424f801231ac005424d801231a4005424b8012319c0054249801231740054007801231240054005800a30340034233800a302c003422f800a30240034003800a301c003400180023014001422d8002300c001422580023004001421b80022ffc001421397c62f7c5fc421197c22f745fb420f97be2f8c5fa420797ba2f845f9420180162f6c00441e797ae002a0efcbd5001507765d6800a83b728e400541d7946e002a0e7c8cd000d071e46580068387232400341bf918e001a0dec8c5000d06ee4608006837322fc00341b7917a001a0dac887000506ce44280028363220c00141af9102000a0d6c87f000506ae43b800a835321d400541a78df2001a0d2c6f7000d068e37a800683431bcc003419f8de2001a0cec6ef000d066e375800683331ba400341978dce001a0cac6a9000506463518002831f195c003418d8caa001a0c5c653000d06263288006830f193c00341858c9a001a0c1c64b000d0606323800682ff1914003417d8c3a000a0bdc615000505de309800282db183400341698c16001a0b1c607000d0566302800682a3180c003414f8c02001a0a6c5ff000d052e2fe8006829317ec00341478baa000a0a2c5d30005050e2e880028283173c001413f8b96000a098c5c9000504be00385c70009046e00385c50009043e00385c30009042e00385c10009042600385bf0009040e00385bd000903f600185bb000103de00185b9000103c600185b70001037e00185b50001033600185b30001032e00185b1000103262d58008818f169c00440c58af20022061c573001103062b78008817f15b400440bd8852002205dc425001102e618d8004816f0c5400240b5861e0012059c30d000902b61848004814f0b6400040a185aa000204fc2cd00110266165800881270b1c004408d831a0012044c18b0009021e0c48004810b0614002408383060012040c151000101fe0a5800080fb0524000407b818e001203cc0c5000901de061800480eb02fc0024073817a0012038c0b9000901be05b800480db0224000406b810a000202cc0810001013e03c8004809b01dc002404b80ea0012024c073000900de0388004806b01bc002403380da0012018c06b000900be01a8000805b00cc000402b805e0002014c02d0001009e002802b000d00960028029000d008e0028027000d00860028025000d00760028023000d006e0028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12e2124cfb504923eda01dc02b005200b401d8041006e00fc01e8019023a306410d800308ba0ea415e839908ae00343428407095623541e28917129a02743fb86d5041e06cc3818bc3095f2c845764425a07e1092255c3e907ca316223ac2b7023911760158029006e006422e43058a360c1222ecbe5056e0472227c44f20911096227904688131bf436b837887c318a420443db90920f6a1d3c2f1074d0f764968927122d0f6e386819c874f22845f7419d8e6a067439940498312012216cc1a3033e1cc2024c0490425063621287b50fe9057e0d281a10e61045e5148a1507cd012e0f989ca80930f840e389128033012401e802b005201041d48117007e086c00c84b108ba2fb451a8003098e115c265828b10be2f9c20386b50d7618a41f083db041d006608b8049005212c41d48117009238f401e8e151c0e00dc6d9803b1b1a00ac6bb825f05ae00a468c825904ce098c6a58d6105c236046ca80411a160b4c68e827305aa35246ae82df1afa36446d58dbd05fe36846d28db905fa378c18483111c1e38746ab8d5905b635ec6c78da31b6e0bec6ef8307061e383470c8e351c8e0b641718d851b3236bc6e083011bce0c2c1898e111c4238e47258e6105e6095c6f4825504a2384c7128e3b1c9e399473d8bed146a3b0c01f80030436117400c8bed043600341d386ff07b9006675382870516217c5f38e671d720a0c3d68e751bb6395474883031cba0c347388e0b1d1a385c7528e311d66390c7608e591d9a39b47448ea11d5e3afc7658edd050a133c0158117050e2f9c753802900920ea45f68a3508ba3b0c00c803f007a012c0168041000628745148a27142a0e740af841d08360f9c1c384070d76063423a88ad042627444f68703177612ba0c6c44f080e1b045f78487144211e42178b21202e3f047e786bb1e9e3cb482e8fe1205228547c68a2720ae28a47ce8f5b143a3edc75c8fab20963dac5f6900d1e3a3cf478880211e0a000c46b818d08f60f641c88943117623f44a88ef91dda408477a8f031e1e3c6c7948f391e923d5c7b38f77207a27440c789f11d2a3dec74d8f891d563e6475e8fa71d923ecc76c8fbf06323f2c7798fdb1e023fac7868f191e4a3cd47a28f551ec63dcc7c28f951f4a3ec47de8fc91fae3f9c7fe8ff72012404c80e9027205e40e4820904920a2416c831831b20c241648279047207e40dc8159025203640448028ff30e063f9439a8fd30eea3f1c7688fbb1daa3ebc18b8fa31de23e4477f8f811e163dbc78b84aa831b11d40018bed115a084c3d68bed17b227445b589f113da2e040c683b705e22462267c685080e1aec35a840303e62742266c3bd189a0efa265cbed146a115c00188490dfe101c39a819d07c20f7c45682130c460f721f0c18907c1131e340840717ce1ad435d86290c5e083c109835111a6222c48c44c596422b92260c7750edd12f65f2850b06d112c646b84b10e062c8425ccae7198e2b92258cbe501620da461844af8e6a12b63ba877917f91206125848089573d7c7908f531e623d0a243cfef09323fc2240c4d5092213cc290447b8e921d5c39a4479a066153c81a447597da272a237c94918ea251a0c6c3510136063c0c680070eea21f222ecbe506d2140a22dc8b913951166491892b122d115e48a8cab122511464f68bfc889f410c1269044884b2fb40f984248893065c0cc8730887f1b540f9443d8db61fd20f9c98b03e510b65dd8bd88857066c1094429831e084a213c7b70f6a083a212c7f513961edc3da88b3041d104e32e86868033104c00c88d7006e00a4015811d056e2f943818b2115ca331c57344138826006446b870316422b946638ae68827045c024802917ca0da40588c30880b05f4107415f942a057a1f1c49907fd0f3e5f68a2f13a50f1e10c8286873b28541f142398e062bb20f9c989041d02c60f98be4815f214c5f3409d8316067c109409b929e25445fe401984720ea401d825b0036003405780b10032027404d4399945228541f44239983210141e7802b07520f1c1438239047e00ac14580370052047412d841f07320e72204c4070d6a1aec107821311ba222c48a44078e66323439843db91660f7a1cec03d0076217c020868517ce2fb401f800304361c0c152873308061ad41ef88b3041e262c4e84399883e2fb4016802b145228540af83e7073a26341cc803d10be2f9c5f680410e061ccc3608bef085e0f6c4e588bb090910161e783a90dfe2fb412d821b001a0e9c1ee4403831a0d4410981bf12250ffe2328c4d08cd0f8e514838307cd0f860df821287bf2fb44e643dd9642235c5e2826b15d90f6e21784b708c1057e5f688b902bd0f664a08cab127d0f3e5f282b717ca012401483690a050f2e44e8b7914e10f1e01e801b003a00ec00f43c593221edc32e8620876b1c0c59083b191ae2b921d5c24d0afd0ea63218bec874f262c32d87bb0c410e96424870d073d058612683d10afd057e514834507cd028e4488914803f096c007800d17ce026c36180a302be007c0b0439f8bd61cca1c8c21306a222b44a3438b97de1184234808d092a08421becbe502ea140c13e41bb939606ec4e84379845a1ea435a86ac86ef05d42424373845a1ad438486ac86c30d8443e436983da2f921b3cbe7129e25443e487d116ee2dcc5fe8361902e0d7e40a835086bb) (ReplayFast.packedGroup 6 0xf1213dc2b304f5192e0268033024519265f387d118f61f3a0c9c233092e05ac0fb815b032513462688120837706ec5f643ff87fe2fba204ca5b0811191e3b58be48c8b1f345f346438f962f9a31cc7d117cd18de003887c8c5b1db45f246278ede2f92310c0011111187e1268bae8b53093c2d4461d845e196230dc9cd17d918664ea8bec859b05e416642dd80020b72307c0030c1d11862308bee8c2f08b40a9461584661bea309c225011500e610d803883df07bc5f2461188d22fba22fc45f17dd11962328bee88c7118c5f7446788ce2fba290c2330325092e125852083d707ac5f2460d845a1ab2167c007059d182e53b8bee8c1329e45f74607849e2f42302c9d117d9180e4e58bec8c0300245ec45af8f922f9a250c2250c41126e00485ae85ff126c2508bfa85bf1c0c39b426785fe0b7c6de81131b7e36846d28d9104ce35dc0758d7885bf368416f45ff85660a4a19dcf7b09f23df219ac3350676081a2fec0e701c6081a2fdce3d0ef638fa1e5c3cb17dd10ee21d82068bf300242d742a997ca1dcc15445f196322ba22d9c5b31a390b7e16f8da888f311e481c45ef88f240da12fc25f1a91165e2cb8d588bbb2f9c31985db97ce201c3e643759e7a0dd479f45d79d26202c74a45d597ce201435d87d085e32f9c40287d1032e1ff2168cbe717fa16f440487cc835b2fbc17881ad036e0b422e9cf7b13c23df22e8c0050421173e76282bd1d85173674f8e931d2a31122e5cf3d12aa3cfa2e4c1750919171e17783b88b8b0d0429f45c397de0ffa1aec94706ba122c45d8bec8b1b0d442c682128b8303a414941f183e22f922dfc17110ce2f922decb7716e62ff22ddcbef17020bbc23045b987d631441f245b79642150457045b597de0bbc2a4846085e7142c26942e18e121c3c10742d785320a22164c299051209d61118221040d05460a88169122509c638e871f041d09be10d85d684bb1c64389820e84af2fbc24983fe84ab235c48e425397ce1f4464287cc816b2fb42468485016a22ec164425197ce2dec35c87c8814f02040538206821b1b4c40287f88017094c2da825104aa098c6f4825705c20b5c005825d04de09c46e28dc704ea04346bc8db50cd2351a086cd4d1aca0bcc6bb8db3021a3552179cd731abe35c46c38d991b4236b216bc2d71b020bcc0898d9485c30bcc08982e11b3236bc0058dc68b6b381c70942539c4e38942da82531c2916d61318de506160c4c180ce071c21098e18085b505be36bc13182e11b3516d66e182df1b4236a216fc2631b2e365413a826784b235f2131c25905ae360a12cc2df0b6a16dc13182670b6609622dbc25f1a9516d62cb8d5a8b6734640348d1a8b633b3c0038ed08b5b3c140028f068b573c4446d8f128b4f3ea420f8faa88f311e481a8561206511e623c8bee8b474154127905685c74174004905e85c30b5c6c382e30b2e09bc6b142d785c2168c12f82d68b47165c6af45a197da3be445d8efa8b3f2f9c5bd86c10f91167636d88670ff9166e0b581f703e116665f281fb00b60da22cbcd550752355a2cacdb31b6a1a7434b821283db3cdc7a28f471e7a3cfc7988c571e5907a64718a150bc22452042cbe503d202140f645938bd6285422b4591842608bc108458f96f61e7c5b6458d912e24722c5c807100a0d42173c001064e0b9a2bec9570af916265868ae685cf0b9c16e458797ce1b045f38b7b10ae1f3a2c2cae9195e2b8a2c1c62f0fa516063e78be68aff1b043e7457d92ba084a2bdca4915cd15e646b8ae68aef23ac47883e6893f3fbc24f8ff08aeb2f943b5852702da084a2b9c56f102e026a2b8c7c717cd149e5f2852703321daa2b7c81b103e0d422b6cae319222baa2b5ca5316c915965258a4d041d15865c48be68aa703a420d83e88aa303a41f44547917227522a2c21505660a1a2a0c8e911de083a034c5f900d22f9229ccbef086614de23184df892a125c10840d981aa036410344d789ae137c5fd45358a9210dc29f453194e22fba297cfef153e3fc2295c54f05e229ac231452982b60ffa293c76717c914965f7849702b6119a28fc2b7051514762478c310911146e0918213000a0ca228cc3d10a960bc41db45178d3e1a845fe450d8f261e3c5fe45058f221e5c5fe44fd91ba083a27cc9f113d6084a27bc8df14ba2b8a277c81317f910fe5508aa717f9100e0f98b6487c3273c5f6418d94ae2954107403791be2452015c351122d00a67218e58803300ac01480370032063409042c191722ca41ec40498092100c342418d89ee0634367802b006e00a400c812310de1dcc2768703058106361f08bed006e00ac01480190436000c27b812310de28d40c6863f04260d44456841b11ae11ba0c5c18b030e1a120c6cbed09de10fc0c644f7806e00ac014801909da2f9227acbb1013513ce5f280b118620da2278c09b122d13be5f681bb13a2272c10988b3031e109c3fd44ed856e048a270c44905b21ff222ed01f049640821f0c02b005200dc00c80408097310414440418566048a01fc2b1078d00f67f78ff1155a2abc109403b97da22e4025402d857e048a00cc03b007a00ac020845d003200fc001802d043602bc1f08be689a3306408e44cf96d232745b743e1873218bc1f084cb87d231641f2403b8076214c5f344c78e062b9a258cf571ecd12ae3818b2111ae))) (q (ReplayFast.packedGroup 6 0x3dcc7c248639f0a3e522bac10b0206053c2ba4857856e0a1a421c0dd08020f9c196832704e9077632987a283b718143fd81db03ba200c5fe48358006250c0a687cb0d821b0c5f785490772118c411c09509bd207e5f688ad0c32071c4a4481990320cbc30243c785660f1a40dc351042622b44a4481997da18fc3b6481787fa0f9a40ac8991231056639981590e7120461708ae285bf0b7c406cc810e691ffe45c8b1712911fce1dc83c1012a1fbe1e682108fd7405428a90168fd3195c2d3844f0cb20c042128312892312445fd47e58532147a3f1c2190f0d1f8640382128fbf201c30e47858c7e1db43c2829f05151f6e19c833304e91f4e1f58c5307cd1f4637e8701041d1f3e7388e868f9b1e5439847cb8e620a7c14547c78f7e32943e347c98bd21f0a3e3c5f5164225123e1c917193e24623dfc5f51642250a3dec63f06a2084c1c888ad00d225242378be5056e145428d80848f7302e428e47818f02201c3fd425586a2084c44c82548f5f124427d848c8f5b201c31f87fa8edb2fb41978213115a1862346c5e7122e1db40b48c770d191e9631484a08f4703741fe83ea8c1314c40d086088f2717a448b816d0e691e1e36788050ff91e1635d864910091e0e44e8163922a058c48e478183761fec40282128eff28842f5863510a61a1a3bec29705560a2a3b8c0e9056e047a3b7c8490e911db60b481630d11061e2d781870b011dae06b80db040d087e422873b107d087610f821d0de91da636987fc8ecf2c74300475994ba09ac138826e8e9f2c3457547498dfe20fa377c35110221bba3a1c5e104dd1d0638a8711041d1cfe49f8943037215d239dc70b0e0e083a397c5e304dd1cb621a8433040d1cae38b8b2115c11ca61098351115e2522393cbef0c12182c44c86bf04251c9630581c30a611c8e35f86428e432114386883e8e37153c2a48b6a8ac303742b04153842a054a21dca9b153a084a21cc43908750b9617282dc8e0b0ba416e416f82de185a226c44d0896081a0fbc1f703f6084237dc70d0b091be62a4853e8b8f153c5bd8bef063e0fe42e3456185620a64149454f8ac2153c5f746f78e1a161237ac33d067e081a379ca4f14a2083a378c79f17cd1bbe04d880d06a11bb652788b30c411bae7e88fe2862b3f147d083148dd33dfc7c746e59eba3dc2363cf5d1ed919de7a08f508b9f3c7c79743079e3e3cca16ac2d5060d16ce74b8ea88b633a5c756430d861a3a0a2d6ce6d1d0516ae7368e8886070c0c72c40d581aa38d22d2ce191c69168e06a8e2e8b233864717437f861a173c742430d861a16cc737430d860616c472d430385f616b472242fb81aa0c347184277844a004c027827681ab0c0c17d8e1a8117089406a8091042e022a1bdc37f12b625841bd85908ad321c43634423979a1b92029c42300a511e62d2856884b3096433b427384b2369413985ab1b750c0e12c83030b46369a22ec45d08f119a622e86688caf195c33446e79fd63ff2371cfed1ff51b867f58ffa8dbf3f2c7ee46dd9f963f6a368cf9906311b367bc8f8a8d8b3ddc7c546bd9ef23e2235bcf771f111ab67ab8f688d573ce47a446a99e763d22353cf3b1e951a961888f28850b3acc14246a39d6a0a12350ce911d451a6e7478ea28d333a4475246819cc639e2005c00b1ca119fe0058e4e8cef369418142598cee09646bf46779af6364a171d04d05c50c4e82582e2861741348284301a0964142131c2631c710b4e1318e368017098c0058e3a84cf0b4c70e42638cee0c04189830b04ce098c6f3467785a6388a336c2d31c3d0b8e82782e2889f41042274479a06211e2334d02f08f117be81685ee8cb340ac2f7445da012117232bd00708b9168680285a08b4f400c2d04597a002165a18ccfa706310c5e7d2831684933e8c12485a71f5d09261248fba86233bd4188430f9de60c3a184cef106110c1e7778306850b3b0414242fd9d7e0bf216dcebd05b50b5675d82d48b9f39ac2d9ce570b6339042d6ce2d061b0bec70b43039b7209ca17dc5ab0b5a0c341818ddb1b6e0bea2d6ce071c1516ae6d185a39af6363a12fcd0b04bd0c6e684825e85c70c6c17185a320b50b8e171906286370c6c2d585a320b116ae171906088bb117480e900d2025117622e90268b43168480d900d2021168622e90248b2f165c80c900d201d165e22e902286330c642d38fb2863309247df4317862e169c7d8431784923ef218ac3150b4e3eb218ac2491f710c4618883150b423c0a18ac5ad1e1d0c462d58f1a861f0c3c18885a11e010c462d68f0c861f16ac78c430986120c3c2d08efe861f16b478543098b563c5a183c3070612168477e43098b5a3c22183c5ab1e290a1614283070b9e3b32183c5b11db50bf618c82fd0b9e3b2a17ec5b11dad0b6e18b82db0b9e3b2216dc5b11da90b5618a82d50b9e3b1a16ac5b11da50b4e169831104ce378418442d39c0e383a139c273061e0c1c17e8ddc84e7381c706425f85b6165c12f82d504e60b4c2d9465594a21ae43d4860c8ca728d45f6465186a2084c48d81b71289146e1d4863f0a350d86003836082a708b40b78152849f093c5d88bd088d32dec5f78b8105de11a220fc41f13ee0faa327c22d086a055c0a945bb96f616ea326c0e9042a0acc149452997de125c294442d945e28d406983ec8013002421643c5844a) (q (ReplayFast.packedGroup 6 0x250628084d2926f0a7c44a85ae925b037440b45158a2a140c572405f8ea2082c02f84f292572f9c40385db02fe1fea3f2c0d10fc922ae28a850315d505de44588ab0c4104fe0bb813f041d24a60e381b90c350b7e3bb870305bd2496107818d0db20dca48fc0630085244e5e18a4916e124460e381b90c31243e4c287288087010c01c490d97de084c3938899039e2472485c90318ee1c8a02bc01900ae00e2484cbef17ce042408786bf0e4e069c2c049078a06134a482cb2117c91c8e5f388050e45240e5f388050d7e160247fcadf15b22d9247dc8b9152923e6360840691ef0b8425c48f18bd60b840ce48dd85d2233a0dec917037a2452468cbe500ca2f94289817504f91b2638182a48d63083c12e86c90d61067e2d7819f0c89233e17c82dc919b011c01c48cb81720f4c10848c985320a2a463c27d00fe1bd240ac351102a084a462c3510426226448e488792a6221a460c55f0a7d2226055808a89ab13545fd462785620a1a04bc0970c4e037415982868c4f03741fe87d307d6194c4608be50e062c845f2818f0c4e2222461c7730425060e301881f0c32060c10948c1812e037442b48bf9fee121a45ec32d064e0d82458cfe51fe5228e71e820b1c7d22862fd8e2b0b21227e273889b8a9a16a2139cf5f1ede3e0212ccbe70c863204322411384b2044c139489796f62f9a44ac6c117cd224671e878d1c7d223e7f78ab31fe1223671e81ff1c7d222639f881f0bea084a43fc4910c21063e5f6818e8f8f254c3e346b184d61ac243dc489189e1232411cbe7053e21ec35d81a30e71203635d878d0e711fce5a28b4115c51cde40687368f970c0418947b99cd239c2313cbe50d9e1ff40d186268f030adc145423b94ba08ea295c7fb03361fd2004cb1d001110465f386bb109a160211dc8910c41077628a8be483330ab415d8490812f025c06e87d307f9056e14f82990549031619c8333040d025e06e80970802210c1f583e7065a0c9c5f3840101ba1ca45be854f16f62fbc177841d082a06641dc83c109c6139c02c820700fa118c06281dd17f5025e5f6809702b62f9c10b8215188208644a980dd0f8e2f942f48343122e0e9c20883e7083e14ac58b887f0476145439488228a57254c3e38be517ce310410c800301ba250c4a48069117222ec0ba872916f60d545f7828b012a03d426f8123047e12220adc09712a62fb40ad87c717c90d8610a8217040d07763de81db855a0a2a0ccc5bb16fa153c03e83b900b2081a0aec943194a25120adc09702b62fb404b800301ba0884111852d0a6607745f3819907fa0f9c1b08b17056e1f2c0b58343074e0f041dc87f3012a186410888bb0f71056e5f38bed0e52254c00180dd16fa153c5bd8b7717de1e8c1fe86530f022c3458e8515056e076c5f6872912a6000c0a4814d0be601a449986190c060ea432084ed04d604945b284df159624641d3852b0fe605740ad873683b7251c45988350bd20d0c48b83a703b60d54320809505c2137c1ae852b02f21b0c3fe87c102b1221e2f487c2906b0a64145478192a6250c4a48149029a22cc15b828b053e0a6439887350f8a0b8432087fa86c3254c4a18149056e1f941a183a7106906664a987c882c32f9c402887a812f03740cc809704860584590851506c21e045f3419997ca066410a821707fa0f9c37a84aa83332f94590819917cd220e7ad8f5e9103016c0f547e99fc2121c3708fe71fee1fa2411cb7b17de07c413e802f0066081c17480a106aa208c24548199dd60e9c776478590322fb23c0cbed01ba1e8c32987810c7e0e4403482b70a3602120b0c36117ce05821b0c0dd056e0a2c5f3829f053220143fe85eb0891063e31f8605031e1fea0ccc78702c3220c32987a2812f0374443865303322fb406e8729012e3104118823d0482085410b83fd07ce1e145f6872917ce2dcc5bb865301ba058452988b90ad62c5c1a586d312922a545dd80690136069414584ed053e04b41b0416197ce2dec5f7854f0ca603743d7841d082a05843de828a8f0b1e1445c8b171102180a3c2c0dd17ce0ff41f38b7b17de2fb432987850a2a121424688bb0142125c3018207005e146a3c2cbe716fa0ff42a78bed0ca6037440d863f051618144f881050779025e0cc87290ca603741fe809716fa2f9a04bc8890ca6037420e841517ce2dec402876917de1ff40bc87af111a1da45f6829f053a0a5c1788bfb012e124c266848907a21e12446c2b7051522265f38bed0f022dec441863f17de2c5c1c88069056e145428d816b092e1232443c3eb07f912462498490910b18640c1860290ff2c5c0ba87cb9642145424280a1040e00bc13e43cb97de292435f83ca8f7b0a7414b8bfa82c32fb4249848902c21e1645d86188e532dac6638b68833308645f3888517da08645f387a30ca606643c08b170ed218fc394419997da08645f380dd0ca61e04320841d082a0adc3f2819917da08645f38781056e1e120ccc3fd0f7a201435d87fd0d9606643e5828b0bc60a7c14e8587041e0bc45f788b3012e21fc30c83d1099922165f287871642220c32987a291072fb43c088818c7e206a438c80310e121fe0bc87af0efa2fea3b4c8050ed121f6030827490f72f9c14f86bb0b0121e6306820e90ef06842c046b1841e1ac4306487589f62fea439c2b7023121c64048bfc90df) (ReplayFast.packedGroup 6 0xc2618c86dc85b70b6c184426784ce392a40cc2631c991b7e4d586de862326ac7ec430f861e20641888f2a90b70c3c7934317861e3c92077cf97062d03b607680ee83bb2cbc0ee476d90b62f9a2b2c5650ed9113600a844c924b03f452e86d092172c64529823890470a6441148f789b623da3f1c7a10fc5171e5be85c691bb0ccc1c088dc912b288453244d18a9e134214fc299053e2254399489f92162f9a3cec43311b908ee46f823a8ddb136c38685848c77262437645c98abe172213bc00d04ed129607e892480870184021449f9fde3fc424f84a48c4b1e74312863b0941002651980088817102c44f48378f4220dc143497792ee38fa2d2c2830b490e8e315864107890e5e054811e84df09bc5f683a3072e29f247ac2bd056625c2479c8f511e6083a53fc89d122929f63298a2f01d20faa53dc0e90fa529e627384e317f529de1118a6f17cd111e5be8b6a888b1114223820694eb1e9c5b340e181c2184a538c29509ad299631a8a11913a2e1c4d649d590ce1ecc3b7488793aa2fb2137c8d704dd1e167ca831684d309a41f3406580ca00e23b6c20f04ba1b543cd8a4e84df0e8c1cb8a1104de1db2226c44d119d1db607483e70f422f9c42986350baa2fb44b98a6f0f0a088c110899b110d17662f5891484df2fb4117839700f601cc03b83d307462844137839707462844538426f92e6299430c864101d22fb41f38a7501d22fb4459897314ee09ac5a28b6114e6048c034828704e226941378be70c6a211c2ec819f0ed929de0748bed116625cc5188a7701d225cc53c82b7050e2f144e78be694f32c843e3881b0d9e12ac12e8b210dea08b410785f70ee618b253bcbe5056e0a1c5e289cf17cd29d65378be694e70af415b8be5164209742fb873e94e303a43e94a6f92e62df4535c79f0e5129965f689730c0929064b98a4094c71cb446e820681df03bc1034a5b837a084a52bc5df12bd293e35c860c9423284432e866117da293a528c7770c5921fe5f785a910fd29061358a40949f25bc5e1826b14822f9a523c4630d861cca521c219118129065be8a3d8f3e2dc251dc925041d28465088bed12de2f0c503457197ce15c42d74a0994122fba51cc5d904dd28de03084ec946b106c1f84a3181da184a492c0f1019a1e6c4924a2b81c203941034121823e303c09040cf8cda1b72021c0cf0085289608f8c11024526d67c08249936a3e441244a239c7a141471f447580ce11d2461c777118506960d28212943f3dec1e98f7c826736d40998db290c73dcc43183168dd33cf462b8f3e862b1ba418a44fd91c613f24f0cbe513c1286e5088a06943322e41a54a138ff6321c3fc4a0f8f3a19043d24a0d8566047a17fc65d0c521e7417f4a098d8214c22b8cc950ae1217e2f5885f0e65281673e85d71d0e3a6a4c8c5eb132127fe07686f48b37166c5f249fd80e207da4fdcbe710a617523dbc6410f6e1fd24c1c983130e083a17fc9870c821282094c12902560bfc19444d589b213522e6cea10b9a39f474349f7851e307414349f581ca00e206cc20701b200e2380c5f70e0227ce2ef826e894b12945fd44298a561fec21483e089a32df426849e393563f5a4f0c50b04f9121628184848ccf140c24646658cce1994107489785da225a488c91108dd27761d4860293b328bc30149d38f662dc244bc3c1182a0eea268c4d105de225c5f744d1881a0f0202ec05d09a1274642386350d0d273e3d38b7d16e1273600182128337066c31648b7916e18824e5cb7b16e107be5f281ef181e07c24e4c8e10471151e5178546880b0af43fe41b5857e09f2038c11d00e204620a3c147036a10124e3c5cb1e8527162af8b6c937b0ff41c387d29377037446449b996f60d541778bee936f04a40958bfa82cf059c30b495f8d821cca3f5c31f102d1f7e04c809306d119ae2f386710cd61f7c10947e9943a289c5fe46d1874e259c31046a5962625440ae431b86361fa2336c95f0da10c563f5895f0629165e18d85968493257c1244283850619b216ac81905a90c2640c8308861f206418742d390321a92133c28305a5097e141826681ab097c14180d484c70a0c131430d8506097c186437f8506097c1bf45a384be0a0c2d143038506097c18142fb8506097c17d41138506097c089468180161a0232bc31b0cad117618d845c8cd30c6c33445a1863616822d3c31b0b4d1b7e3f586de8dbb1fac36e431792be0c5a18cc95f1f360c624dac7eb1f8d26ae3f58fc89353196c32f820e934f289c30342c38ac613fc20e82c30935269632d865f04d505ce0b9861690432fbc10884df05da118a40ec821103a084a4d1cbe70f3226864038252933f140c0b8827c86f73cf41bd8f3e93370c9c196820693331ecc5b249978db61ff2395cbc50e5526561fe84cc93270ac4147499190a61cca4c7c25f05060bec01483030bf638aa4c0c8ed12fb28bc503497b97ca0ac44bcc17503e10dd61ba8f311e3a3c824bbc7911c7925762278659084a25724b8c7f7192a1fd24b6c27115c1259e46988d9041d1e863d08be69297235c573467f8ca628bc265400b850619fc4b38e29120a252c005496785a6002a482c88d1c291fae7e08a611f850a0e1418be68637405c3f5890484bf097c2f6831a92bf3e7c5148f9c92bb414c171494b84ce098a41ac0d1056e20d248fc0d1123d)))) (q (q (ReplayFast.packedGroup 6 0x81c1b0817290b32ec442c89a68bdf36d409c8db2884b11742cb844f0bde0c2c21282e284c3294c1304bdd97de18446158462827b0adc149413b9b6604ec09e427384e609225d6c3111fcd2e3e14a829292c31e6c5d6495b9e7a3cfc4b0895a938f271c5c74bdb81ba0b5a5eccf3117a5247e19c891e97af3abc17e4bd59c8e2e2a5e9cf43171d1636510858c896712cc7f84bd1900a18525e7c0291ce52f3601485ac978f165c5e0c5ef08492efe2d682d496f300142ca44b596f22dc216dceab05b504f609e8bfa896712cc25a8210977328fc2bc458d86a216325d7c5e7122d191e3238be4975b1b64527467794a62f142b7c70d17490d7e2b7835e8b9f173c33b4bab8e6604fc2b84ba99d26202c74a4093850e024c1444ba7856603a41434ba591ae2bb25d1c6d50c192e862f5819c8b5f1844232854f0b5d2a060658a80973f03a442b462b8f6218aa3bbc6c10ae117963bb85e50e690f1e33183c6963f38a458f8be4973b1e7c5f343f5882a0fd41f4457597ca15d43df4b9b8c3a084a5ccc7130daa2b2a315c6410c552c7e2d18b1e93571b844f189aa972f288444e89148f9711742f787ca972b235c5764b1f8bf600a20f6cf2d1e4607b47988b89138e3d8c58f49ab9fce3f4c7fb8fe5135625720cdc1a3033528e62f982711472083a58fcf73171e3e147af8b1e8b1b1f0c2f3858c972708bc10940558f3e1ca200cc01900a92c3e4708719161d052e2f3814b0d092e462f9820e969b19842f08686952f28bc54b495b92b6084a155c29505560a2a0edc29503b52cf6403880510e2256410947cb889e10943e54b1f9ede1e147c089e304923f9c7e98ff71fca19a47f9844f0b421f2c32cc6590849263e59e8b1f131d0c6e81e831a8cef2d3433b46ad969a1ab2258cb4d0961035658f80d4861b2c7c59e830c86ff2c7c59e837e8b472c7c2d142fb963e0bea089cb1f022500a659e80288d032cf4340400b967a002c7318e7a889f40f42274425a07a10925c7cb4d1ea52e3659e8e5e97172cf472e4b89969a3d52257c717178a292446b84ae970b0d440ae460f8d3a179c3074b839352283a2b9c06902b90d7e2b9835f0135015602a803897030f9c1f7cc2507dd2dfe20d80e907c91f8640287e08c2f055c30b4b67808e2bc22d7c6c30b5d05960b2861696c72f2c331883e96c31db4025495da07a19a44ae456186c215825aecbe500d2267a181cb3d163e168c0148905060517c652985f08b6316c416d4a7596f629d25a9c06904f92d465248ae2809b1e643904031806201342794b4f8bd2084a2b6c8e10ad91ba63748f2c969b3d341c38f4e8b9b3a342e64b4b89be01c420a868f883a1242345cbe7129a254c1a8809d8c5e0274345442b821204bc0cb8be7108e16bc2c0862f08551a2e3458c710d1d21de075841b0995069e0d38876813b16bc04e86449693055c0b74b3d9ca61e8472a4b3b819a17dc5934b398b720f9c3e9865311b611ba473c9e31fcd213e47388ed041d16ce427863685ab16cc16a4b3597de0bbc59a4b378536102a59ac5490c211c0633088ed0e0122be457894496670bbc22f4b31856603a41434b2f85660a640688292965b106c06983e89657083c4c18620964f15040ae4b25931a26141fc83ec9647285451483ee96272c4c58fcd7701d635e258dc3171e692c561fe80d307d5237e46f88e5041d2c4e6d0811296231c743064b0f8bee2c22585cbef04220bb41c54b098cc21d0a583c2db1d363aaa582c53d05112bfe57f8b648b6b2fbc21885b496071b6c54a4a8b8bb62a2a40cc15708c101de1dc807707810b6e40c82da85ab206416a42fd90320bf2351c8190d450a1640c828496032fbc2a484310c212bfe64b8b6e95fb2fbc3968afb89be0ffa57ccb2104ba2bb257bca53162e2baa57ac8bb12912bce158828695e3039c030803895df1b5432a4adb930a2dc2122c247048a09f2569cb7d12e62da2567c06710e52b2e5268a4e8f733a7c2e685d70f711016145804b080929461a8858d0bd21f0a4c9cbe50bea294240ec81d17cd189e4c98c1d0c4d2b1671e87951c7d276e5f688ad13b6221a4b0cf3d12c23cfa0d2c159034a1ce2561c8ed0bee24fa361c6c317cd191e2fa87770c8d2b060028212811b02343084a2582ea12123d5c0a914491ea63d487ab041d1dce35d88050ee6185255fc91317dd2af64c68b649577153c2a48b6c95732f94158837c956f106c031803901f6047255ac8090ff1206675c876d1d6d098e40c8263156638ca131c2631c952ace71e8e3f1c5630fc7144aad9fde12647f84aab97ce2dec2d74aa78cbe1d0a552c6f310f12a861c18816953f0374265452385da117a1dfc54f0a462db2059c0ad01660efa05cc0b9016e0efa17ac2f505b92a6e422895e953322ec17c893e86ef157c1bb41fd83fa07e45fd462b8c561282501ca0311b60f9a54bc65301d20f92549c031009a07aa548cff71ee63f9c7c2878513c52a3e06e82990097012c1454a8d883603142654a8b833e084a544c79f0ed21f843fe4a85857a0ac43fd49e5964208e2228c9e508a122ee45d8bec950722e45f6498d931a2fb2540c5410e0129960c28a5a93573fcc2d046a18512308c14746998d421a647498e951d16311473e46df97de2dec29846dd97ce2dec0c341858d120614343466d8cda1b7a18cc3190dbd) (q (ReplayFast.packedGroup 6 0x2de15b813d05261db405b4cdf97ca1f843fd87f902f207bc66f88330e5d337e15b80e904362e7c4dd828b04ea1db45b685e30e6a1e442de4cdd8bee2c841ec4cdb9ffe132425d8acd159233665b6858f0a9e2c2a019c1f1006609f2660cc6f1982266266bcb7b16d1335613a8a2b10ad334e3608b7b0c1533463868ae2999f30147c34ccd8bf62f5242ac123023a2fb41d48653130a180a426cf7d1ef6213442a8cc8999702141b4864b042133264f389ef17f9331606e8c0e99870f245fd4c81865204a46404cbf9632294c4e44c839906084265ecbef04220bac1c549e584d6279265dcbed145e221a65cc8bb0e09318610884df18c132de4ee8122996b3e0c12449cb8f4e272a659c25b0771151e2a38bec996306141a84caf97ca07dc108816b03dd32b6034893e8dbf1b0436f408381060842655cbef09ba206640c8bee99532dec3798b70994f16f45b84a4f82f2293a36bc6d710f125960c381a70425258e20784e8850325944b1828098ef2f9463b4c6385062f947158e3318c501ce7388e8d0f7101be037807307751dde5f388530eed328e46d88e109950f0e17783c29943081c2fe806300e1327e37f82a4993b17ac39e4c9b87fa28d264cc41b01d22b3a318ca210c61325620e841503f9324e10386f515e131ae43086370ddf203c37745cf9e3a173a31ec17903e1128631e84a0914738f471f85fb17ca228c6354c9187520462041c083010e07ba647c7b316c92dd65e189850ad5226e1058734909703b41b08af2849f212c5ba824e89d313a444d4c8d87062af2645cbe716f6190a644c2b306c20a1a632c5bd18c90abe26f849100b60abc09a811c90ef0cdc43b4c8589ba25024b2c87112ca0a02641c4df19030bdc2474c7f84d615ba63ec5eb0e692e661d487f4811b023423045f9854a20341b4455d856e2e6220cc4190aba17e2278c8d709e131ee0dd87e08eb70af43ad4c7989621ada1b8c2c509350dbe17b837106dd31de0fe81f098eb07dc0fa476b8ed60f9a639c891158a084a324c7910eea07ba0d1cbe70d761ce40d1864898df1ecc5b54c6d82ea199a635c205042131a65f78531949214c2223c7a7088d02de2f1819c815b02dc05681750915319e45d848a86fb0afc1be48b19fc2121c4584c658c3e2ff23adc1790eb609f2631c8a1120a2f52630c16b0ccd1fde3fb87f9193122862d28bd511422cea606c08518191eae09287aa956f124455b4c5d82d6125c43d4c5b8bd6237c48a4c5980ce106c4aa836e98af29244e943139cce39c41898be6872f04941cb442d8802266c2164c559d360bf23a0c74118610fbe60c834d06ae0fba60cc34d06ae0f9a552c31718311ace36586b31549314e41d883d15c1274632f89d0967b2c4c59e4c51978a29025edc29917b603743d08404989f2d7c5ac8ae0986f0cfc61b46ad9e8a1ab2626c2d50bae2f9a59ec5a517a9173e79685cb0b9d255e4ab8b3c87ef0fdc20a83ea989328842f08456988f088c110827513360b72622c2bd01d20a1a621c2db187f39c4502458d91ae16325dfc717178a1cac42389a518112c0618f8bbe871b219c38b8c3e86670ccc1c647bf89322c02375caeb09721c64135430b9cfa1baa171c30b05c518b65f287bf0bea18b2302c605194a0f8261fc84716c530ee13a8c28986f0cf461b4c2198422f9a611c351184530e643387990f0d30de13a8bda986b083c35c8580827704ec6da4c318bee2a9a617c7ad17c530b60c78be29857194c5f140ef9f0203ba614c0d1027928d60698a34984f216c79a4c259f0603ba611c5f51289308631a8847033d2f8e1a8881b0bea057243cc74110f126b62fe8a348a2f36d428b8db28c6318c44ef89ac8c5b05b431643138b562f8a180c3010625307e50282da93a328842f089d0983b0c8451a413d853204f260dc1130b21306679a8c179e8a2e2a608cf6b0d8d2f061c18bbf87f22e022cbcfd51fca3fe42d3845d0602165c1894b9984ea1702375cbe71cce175c5df45979782165c7f98ff5090e3f3437543079e3a0c1a5c4c019040d08ee459823a956f22ec28e4307860e172c5e944259fe61092238c4710b5d29ce20a8490919f0724279462b8cb618aa1c6c38d119d28e632f80cb14711a8e06f80cb14e5036e06d8339156d0c3e351830e850b0a1418742d38d460b4a227c28505a50c2e227830a8603113c18046ad97121ab25c6cb891ec92e2e5c48f6284cf099c5c6426384c62e3217eceb105f92cee7248b8a965f03446084a4797ba291a358c7a90d6119de58b8676878f03ac1e34a81819a2a0243bc66310ed2c2610c8b2e948b032c59d444d80221132492c0f712491b4607b80fd0da1267e21784dd120d089e3d0822685471db41514961948a25823cdc79b1731238e4718b0891bb10cc46e497f933e2f9211dc97f04750b2e36182ca982b2aa404d47b18f621904433843c80bb049c02e4c11853217fa607c38307fa1f4a606c3290239302e0ae87ff00d2194c08c4b67865a2d9a259c4b31fdd30264338799107d301e74d85b0980b3dac7b742c787060b1a601c21905661702600c65d0cc2083a5ffc3fd063e1f4a5fcc6d70ca922561978894805300a42d54bf78642154a5fac2b304320a1a3e5c5a70b2e1f2a5f9c7e10ff12fc610c8b3097d701a42794be993c60c6a5f1c5d71d352f861fc83ec97bf) (ReplayFast.packedGroup 6 0x214c317863880df3ffc28180b711b60cdc126824f02f2022c0f986cb0ac206440ca8989084e01bc1178807150a09f4019806902ba214c4c885830b362d1c66d406f811607cc12781910d9606540bc824d1ffe02dc1958337045a27fc37a84c90976236c281898b04d626242138973131a01bc7ff8503049a093c0bc8069056e09f2037c94702ba194c53e8acd14520adc48e8255132200cc1d38bef0b362aec585806f011e047c03d83ba8c7b0ff404883b88ac318fc4e08351056e2d4c4a3424f811607cc4c5826b1312109c1b9424d811607cc4c5826b1312109c36a837317cd04f63fa880114861f145b640b79316022c0f98989016e09ac21386d506e62f9a05bc0e9131a26147ff892d1316022c0f98989063a132c1f383fb07e60adc7ff83e71452194c281826b084e2dfc20e88d70ac23ffc281826b084e2b4458e80b7027a267c5f786b3049a211c5f3424d849e09340bc8acb17cd09360f7827d18ee07fc034824d128e026c1a8869318d502de7ff8acd15a20a2c5f3876d016e140c4cf87a317de293c0f74561927e01a413e817906e62f9a28dc97b0c7a1fe212ac35111ae2ebc12a43d5874e01da0f0cc71123104f61d288490bd61e4c35783dd0722012431f861a816f1ad41cf408b930a3ffc4c5898d131203a418e81e11ffe26344c280e9063a239410d8337098612ec26485e1016e01a42fb81430be62ae45f282b712fe09f404284f30dea05e409e8b9d0c9226147ff80e9066e02dc2fb8be5056e022c4c6897304360c7425d84c90bc2050c034897f0dea239455c84c3010a13cc13e8179027a2f9c4298b9d02822b545248b4317de146c2b08b9f00b201ac08c84ed0ca60f544a484cd0b1601ec2c084df0c9519263248bc50add192607482b717ce214c5cf828b00d604643298415083a25242c587f90c7e206c5d0829b038207f4328825683c324b45c08b7f099628a43298cdd17ca0adc7ff8cdd17ca140c34485e111ca0a2c1438be70eda1e844048069128e0f6405c894f12a625445688acd15922c7434580690eda2f9c7ff850303c21e8c47887350c920e442de85da8d1707bc4bd868a90132f9c2f088e51ffe20247ff850317ce2b445648b21122e0f7455c827d12a6162c3454809927e05040a185f3030a206c5d0899f0ca22fba2edc62f0bb51e8e281899f03922fbc26984430b1d1a2e0bc87f90c7e0e445d0899f17de2dec48446898bc223940668fff178a09c451c87410cbe02fc5f28689133e2fbc52483dd15d91a26424818511e20f7440d465196f6240a325c6c307fd15865f3885917de03a441f81ab10d221845f3805900d6046432983d5129213344a789510b161a2c66481a718c9146e0fd889a83572fbc074829303561b0c0e083a483570ffc26f808f014a28c209ec92707ba24645148a1d144e0e9c5f38fff163a2c3415b833d01d226343cf885310e21fe41d4864b03562d1c13a813d0c8906ae3cf8fff15922b345b68cdb011e0d5209ec25b01c102de0458d8d131a26144b98da102260a0c131800b1ffe03a418e83370b963cb4261833d11ca3c7410d8f8d1eb6262c4c480b717ca38ac63182b71cee1a6405f8ea7173e0a2c5f38e6704ea1db473890290f4202cc2278073140a04f43558bd705b626cc31f89c109620c5c7be8f6b128e0f641a586b706a22b445668ac91fc208cc5d0858f0b322fbc7e78cdb090e033c09986e106060f7a09ecfff131a2614074831d11ca0cdc04585e1016e2f944c4898b017e2f9c05c82b705161db410d833d173e09d43fd813d15b22b4456f8145022a24fc5b6894f12a228cc53e85bd145206ac344413d9ffe130c05b898d130a03a418e88e5066e17845f28989131602fc5f380b90ff205e40f787fb04360cf45cf8275056e0a2c3b684c90976146c3b68fff01d20c745668ac9163a2db42c7854f16ee2dcc08a809b03521cd40e0829b04ae118464a83a7027a0faa28dc93f02ba29f44a689531452065c59f8b4317490f7e18581ec832f2f9c54585810c5e065c328413d9452245208ac947122e28a453e40bf91ca09c455340b98b16200c404815d161a2c743f48916816f3ffc0748337067a239410d898b13122c8412e8a45186224fc4e080b3173a284c2c58be681670acc1b0828681173ffc19b898d07fa29f466e898d1ffe25cc1fe8a7d099212ec261833d01d2086c5f282b717ce022c0348143026217cc55c897f04fa021427986f502f2024405b89730122261407482b717ce1e7c4c687a3083a0fdc1fe827500d613b432581250652001405980b90fc21ff43fc851b017e2f1459f8823051502fe66c8a5314922d0c28e8bef16160ffc41180bf0a9a1b0c20281fd104a1cca05bcb9f027a0a4c5188a9b0eda0ea45f785f907be13e4266408b92e63d6c7ff898d130a03a418e83370b963cb478e8da102260a0c131800b18c639dc34c821b067a2f94733807305a61aac2588e7117ce1e7c1fe8f6b14fa1e8c26484c311ca3e344a383d9069625344a7895312a22b445668ac9163a3f8405b8be5067a03a410d83610ac22ae42ff81150eda178c04587330dea1b0c0a940b7940a337c17e89b30c7e0c5c7be83911e6a1adc7a28b8b1ee63e143c28319016e09d4814858f17de3f3c24389e30dc23f9c7fb895d0b4222c47e982491f023dbc7af8bd31e623c8416d8aa71d4d))) (q (q (ReplayFast.packedGroup 6 0x1bc13889c3063a09b4132808b11ae2f9c456842f0356262c4c483de83572f941b9899f0a061bd40d681ab0a360da43f0806907590f7e43387c70e821f840f986d510010ece5f784dd085e14a412d8be506e6267c28186f5035a023c58584df076616ba0cacbe7108e0b3209ecb9d027a06540378fff130a262c4c4827114922f145ca8921126622b44c6831d173a26c44e180bf03e615841ef882505990f7e5e288d7173a0f7c4298be687bf20fc5f382510cd60b2a166cbe716f6195435c87d70b010b2e3398916832b26145ce813d00de270c4df898b131a2624145804b057a1fec3fa8195056e0a2a0cacbe50daa083c46f82bd14923ffc04586a3101e204c590800915f213d4522413d85960b340ca8bef018e01bc4d88f7d1ed6270c4c289731eb6262c4c689891ffe0f7c0258271027a3ffc02582bd10ce0a4c5f28217042a1bd44cf413d827a3ffc1588293042e085437a899e827b2f9421788d70e8207cc1358be717461b5455d813c87bf3ffc18e8f1d1b1a2c4c141826300162fbc26e8fcf1f1a39f421182bd05160a4c433882517ca38ac6318da11cee022c34c8e8b1e5a1ee445c85cb115a0b4c7f086ab090e10bc294890709620cf419f86b704ea033c5f38e6720521b842eb8e71140a0bf418b8f351e8a2e2c7b98f850f0a278c7f38ff712ba16844588fd304923e047b78f5f17a63cc479085b10b5a0c0c099859516161aec40283de88473ffc18e8bef0ff61fd429584231ffe2fbc36a88df016e1f1c45687e117cd108e5f282b717ca05e47ff84dd11762a1c21780b70a06241c245827d11b622b426f8069045e2f9c1d6821287bf153c2c043ad8bce02e2165cbef018e01bc4e189bf131626247ff8bc516ae2ec45dd8add15be2b34145804b057a1fd429587fb056e2f9416580b70ae90b365f780c700de270c4df898b13123ffc00182cd178a2d5c5d88bbb15ba2b34145804b057a1fd429587fb05960adc5f242cd818e000c7ff8bef00de270c45d898d173a0b3426184bf0e0a267c5f288ad00322f9c3f081b914250b360638fff17de137416680c7173a000c03789c311b622b41d68989131609c40d68c3113c90eb6145804b057a06dc3fd42cd89a610ba165cfff0daa083c05b8a451036253c4a886ef09dd06e61b085fe836f1f845f341ad97ca0adc2cc4195818e01bc4e18985131a0ff41f583e7117622e44568fff09920cac261833f067a0cdc46d8be7173a3ffc5f78963082a06b420e84dd0a5206541498361036e124c0948491059605e40dc8c76859725c43fc886710162f9464a82ce83731f1c3f08a12836f3ffc5f784dd07fe122c0e2817912e21fe42f5886717d602e20d6c9bb032b23d40cc81790915062e03e824e828f29241458293178a09d42c740c79312262c17085eb018e2f9c429895e818f26144c680c71ffe0cac1fc8b80818f031c3cf8be6818f26244c582e1018e065c5f340c79316237c4c4820f018e01bc4df8985131a0af47ff808b05661a8c3d68be6818f031c12d85eb1312262c170806f1ffe051c10788df03162f143d988490cbe1d0405f883f0e6a2f94034845910d221842818369143a289c3cb82d083172fbc0378fff131a26144c4898b12e6031c0a3808b1172121c70a825f04c6002c6d08113114239dc34c8fe1115a172c79680e9041e086c78e8fcf13623df47b58f8d1eb63a9c22786ab09621adc06786e103160cf4145828701662f9c733876d020a09d4738807311e236348148a0517ae165416d8317131e0f7a0c5c98b11be262410780c70bd60b840378985131a2e0408b83ad18b611643a181950315051e4c4898b05c2065c5f340c79312262c170806f130a25cc4c680c70bd626244c582e100de26c44e18985131a3ffc0d683a717ce214c0cb88f10e6a083c0a38c5b02822464339866f011606e40b680b91735031e063819717cd031e170820f11be1d0c5f785eb1ffe031c5e287b3074a21241ed89d50d8620fc39a80e917ca0af40a688ad08b2084c08b842f00be08bc25d8afa818f1d0c03485eb1ffe03a422c8a81124628a408b8be51232140c1f584bb056e0e9c20a841d05160ee442f87df018e1b0c12741ad8bd626244c5806f1362270c0ca88f1035a17ac4c4898b05c201bc4b9898d0c92062a0d6c8d7122a24641a886730cde18742c58be6832f1ad44c8419590a62f9a0c5c06f12e606b445385691312262c170839f11e2062c3cf87b50595062e4c280eb131a3ffc46b8bef085e26244c582e1073e23c40378973035a229421181b7138626fc0c58b3f159a192c7ff80eb0bd60cdc19e833f01662f9c35a820f02822c9c05c8196831703ac7ff88d7073e1b0c0db8bef0bd619447ff88d70bd622ec25d8195022e1c143c989170426248445c818b15da09ac52f821b01661fe450982cc8ca311842a78abb159209ac52f8be7043605043258337067a2c9c05c80b3032f254c47e81970ff1192e5f3811716fe1e4c40d862f151519265f78bc50f66269455d83b91452235c5768921122d160e20d806700e115864c589890d6607ca1b9c22d12fe083c4d480690e85093e5f7842f049b12441ff41959ffe12ec40b40b7885e0cdc642408b866e2dfa03dcb21170901be0378be5011607cc4c5826b1312109c5f386d506e501be5f3808b03e62624213824f0d960644037858b06a2) (ReplayFast.packedGroup 6 0x267c46d84dd085e00d441c8833107a28041958337067a0cfc7c68f1d17ce399c3d6811504ea40a43f78fcf0a5206dc4c4806f0b963cb473e828304c6002c2eb869b1cea3a2c74f82d30d5612c44d989c113863df435b80cf0636278c3c28f851ee62e2c7a28f35062e0bf45028e7118c6337459086b117c506de0db852b00d2016c1a88cd91592057208ac0eb056e02ac4cf8bed070e0cdc0be88db09ba00d441c8827106620ec41e829305360a544c4865f041e08b437a8251056e02ac2b0899f17ce2fb41c383370656236c21780350a0620e4419806900b6137c08a80ab17da267c19b88db09ba10bc01a8503107220cc41e863f1382270c49f894717ce2c8456483510b16166c3fe8cd9168e10aa08ac7a318ce1fec29587ad0b1601ec4a38caf135e0014335811484a306dc1e383a91382270c20e841501c2096c128836716420eca1e3c119075206de28187a30ff631d413e80050f8e06da1dfcbed17ce02ac537899f107a0cf406189d10cb62902165c1710871030e61d80bd867e010a056c32b09a502ae5f780ab0cc602b41c38b4701d60c7446b865f02fa00d405e40ad815a2dec5f340bd9072209c419890312560d445f381e11126226410782130d72179c1658570815b20e441e8a4916d902ae32d865f17de20f43798be716f628f201ac83d006a086410a821717ce1bd44cf8bef0156292453a40ab843220e441e817d0cbe1bcc4664035818620e441e8be70cbe196c476856101d6198c16182b105260a5414d8be7078e05d42818839107a1374327842f133e1bd44d280ab017a124433389c50ab20efc5bd81fd17f614943088481015a00d2476cbef16f61bcc5b643c782ea0f1c5f7864f133e172619f831e878f030c4c6883d17ce29d432f865b0de5030e1c1856101d60f1c16182b105260a5414d85030886172452180c311da10541f583f291db05d41588503092231dc2578bee817b10541f580bd1419239620a83f307d5158632f865b031a20ec41e85608c032f9c31789a285e70cd417943678c0225241b386c3049d10e610384390c2d23365f38b7b16d9229e17683cd076d22965f786c10e490aa65f28b190551226e5298b1715c1225e1908a188197037c065885f94a62c5c4b6447f88fe09f236fc6df17dd21765b78c9716c9216632887f8904b09246088f8290271e844fb480f978626145178a1511da1984503480b8bee0b02385c70b0e5d20261e888968fdf29242c744b592e6292425a47b997de10c40f6cbef0422137c0f647b58a9e152455f47a382f205d43fa45fd8022003c03485fd11991d0e5e2826b19a11d0615f806703e91c565f784dd0a511bbe5f2850312f107860f0891c89ff13fc24846d791b21d0a348c5eb10921a422f6c76d108e0a22166c3f90599099e1338e3d04c6097c70a8c3d1c7d01462f680508a3326741d383b70a32330a365c8d713c91ace06686d68d5f2f1463f46938836194c54183d88d1704246114689930a244a339c0df14710c2e07e830a847b28bc11e40bf819602fa338ccd317dd0df61be8be48cdf1c54618438d8f320e32150c2a112c5194615e8c9088972ddc42c433388960cca315c9750c55107e514841e827b04f47bd464b999a318a324c32b1781100e06f80fd0805188e010801b1145181e01380231145176e3818ae68b63153c2dd8c5f166515d65f785699f9e2fa22b0cb171729146e2de8b6a89eb1c0c25c44a18c461282277c2330675123e42e860689132c845d2445982b22592211c26b1492086c5318bee87bf0e9c5ee43db883632821d6c48f1866122a1bbc6f515410dce4358008862717ac1ed430b85c2065a181c7950e690b364228a2907fa065c2f589a91962245a132c3fb07e6124211ec65301a60faa0f6c2ed17b906561d383b8827b3df450f87ee818f137c2d7406f81d201ba05ccbe716f6227a037c98913160b8405c8fff131a261418e813d018e2f9c14a829b0eda2e7403789c3137e22ec4c58989011622e445681ed1ffe235c5f38b9d14922dec44f81ab04aa084c1a881170f8e0cf419f8be519122e7c13a858f159a06544a182cd172106565f38fff0ff624ac3fa87e10b162f8c0bc857512860adc281819483db2fbc0f68805047a284c3fc8be502f2140c0e581ee847b10bc59885450586085c11e82430dea122453984ca83db01bc7ff898d130a02e404588b917de121c7f08f8d1ed626c47be89731eb6172c753831d1e3a04f40638e670d020a646c68b130506098c73a8699089e3cb435584b10d6e3f3c06786e109ba10bc29488ad11ae2f9c3b68b9d1176165413284870b963a9c78e8e670d020a646c68b130506098c73a8699089e3cb435584b10d6e033c3708be71ffe1f1c5f28e2b18c62e7c4cf8e7100e60cf419f8bd7191209d418b8a0520520b6c0f6830b1b420c0a132c213045e06ac2a78b47167e2c2c8148da1004203544518bd51ce201cc5eb83171e6a3d145c58f731f0a1e144f18fe71fee25742d088b11fa609247c08f6f1ebe2f4c7988f2105b60c4c5028b1f1662090c51241ab8bb62f9a0cac06904f902e609e876d1ffe26145ce806f138622ec4c5898d13122f1413881ab14920c74257808b11ae2f9c5f28aed0b1e22e40ee8933017e110c0f98377032a09443fd883f0ce202e20d5cfff018e2fbc26e8989131604f44c28b9d131a)) (q (ReplayFast.packedGroup 6 0x16bc1a68357023e034409686910731047e08f83a90f4a0f144c683ec848b03446d0811318c62f94439852b04892c0e58180690dae1d645f681f3141d1f763ee8644963f262c5074b0381a2303257dcbc50df52bb634c8aec9143235c39547499142331c4508a6109560cac5248bef104e1d246d08113050628944d284bc8e931e7c4508a6109560cac5248bef104e36840898283144a12f44228748897b12f47538ac31cee0a145eb8e6700e52be65eb82849143399c59088a10dfe2b82450c6811d4e12f473a8699050a2f5c4e28073151e38544508da102252bb650d828495c32f145d24579964215e256ac04515a30cb45784acb82260a0a37bcbc514921bda4e2ce7d0bae2712561c00b1cee1a6255fc1f313312aee0058abb0d311bce13586f29577399c73a4ab192e62fb2327c1710c9d0dfe1bf8c4c90c73cb479889c68aeb3f3c35e80cf10c615d2553c1dd098612e254dc3a9078d2a2e0c28313136e084a543c33716590f8648b895306a201241f0818102fe1a12460c5eb148d22de47488b6843b08744604a8597ca1d6a541c40106560fa20c1c14f0305185e08e8653196d17460bc86168b1704cc2f785d10b29052e5f386390b161f840a5815c950317ac22b450997de2c5c54a84990c21126e284849a94ff034415987aa91032f941058be5057e220248dc5e90e6921063cc88411235053e0a7893e93bf23545f146338c66201c4ef861c82a3179c0a88684830b17ac0c244a79fde3fc455884a70c090c9619286308de7083c35a86f28a1f110c29f44218842143c24d447388e611a20dacbe500ce144c0da49dd93ba326253aca3f15cd29ce4c980031195133e2a78549099d264e27c8bec897b098c58982828047019c25e401d804e008c00e8503195d109e2138b648c8f191c643899294cb106c074838307e10de636a8378903b04bc40e49e197ca019c4f04a63866e154a527cbc3197d15fe5f388530afd111e4b98446947328844db4a31874e2452512cbe51c5217ec4ff4a1b80e62f5a4eace6700e500de449803687b328a43e9436d80d20db41ec43cf87520f3a3b3c87113aa1d9a506c2ad171d281658f85ac89df13bc09e49d991722ca4561492192423dea3b5cbed1172276217bc2f7092a0eb2354c3fd0ed51a9e35386a90dd23cd211bc237048204622c8cb130b2115861d3846089cb20142c58560827704ec27281469403235c5f1481b91ae206a462c3510ac32ebc46241b597ca05d40da42db9d4e158416d49fd92de286a0f1c1e313f927fe7198bd493cb266c200876a811726344c2808a82ab10d40aa474990ce1d224eac86910e10086012802700422fbc2a487b893a710c452149cb978a323a4dbc5eb03790c8e47089b682cf0c8c0b349c59d163a7a4dfc6cf0ee526ee79685cb17b126de50a85eb17421e4c53249af835a32ba48dc861107d11fe5e2847e8c0b2b14302447f84e2246a23ec47d08fd268e58c8b02933b1e340f84979839e0782441c88317c925b6424896c929322640f0414f829e25224bacbc518ad25b63868b628c03211c300480184261f8431f880092c72f94033896197ca05c4441c51304f91cc62f587308ba7174c441495f978a2d424aecbe70f4e16024a1cf7b07923df2495c1ff12f51d9603481dd0eca09f2491c71d12c124866648f7c9237150444d491396e61ca2484c4eb0b75028e51080a29207296445a86d091f31cec47ac6c1132123c63c9821291db2dcc28248cd84d622aa0b3c4db128105560aa8166907304cc4488b791145209e26d89068fa3136c57447378a9e15245b641978e0e065a251c5eb0e6512762f08a7e82cb05540b241298252127425189b68df3083c4b3866e8de71f445d14679853a0a4a1becbe500c20df2335c3830df1141e4b98bec883317ac47c42b5856a141c20c464d969e0efa325c6bb17a1184e5f281f1182602c2263c4db1632131a302c8911726228a2ffc2750a7d16a620e89b68b331c343818af317c915a6381870d17ca0ac41484561843214ae5f38e67187d10e614e85a88857083c4598b2a87ab2fbc0ab843508c900d65248034878f18145f643bf8e06230c39b43b38676000c09e436797ce2df431a864486370af4433828a85e32fb419788ad12de32ea165c5ff0c9a085c37a87ea852b2fbc17684950b5d09b60f989d284a31eb41a841b786c22cba08ac33f0031035600d8be50cb6197c41e86ca81570ea44b840a58de600d65bd8b6c803720e407588330a0600d4055899f11b62fb419b80a500362f9c3d682b700b616641e38b21187230aa052c0ab085e1374052883d01aa29244e58be6814b20f406a8115028e0294055899f067e0cf4075838304ea023c0be40a5934a2662047c08f014a184a0bec33f067a0b2c37a41478a5207b208ac54f0a9231ba070cb0d163a21c206ac1150266287c0be8f6b17da0efc7ad80ab0ac2267c46d80351cfa20e441380eb106620f4500832b066e0e1c7c68f1d1e5a172c15b8be71cce175c340869b0cbe3684089828304c639d47458e9f05a61aac25886b701aa08bc1fe86790cea19ec178835104d6246c55d83d481ab363406a864b1ce2281417e83171e6a3d145c58f731f0a1e1418c8387067e0cf403781f3045a1bd404780a501c209b413a8147205215a208acda102260adc0be8f6b17da0efc7ad80ab0ac2) (ReplayFast.packedGroup 6 0x3a4000833f04ea234c45984430706290c1fe823d0f3e04d41498287131221140b085d5168a096c09c40f786a211bc5ae8946814702bc1fe838301d203dc550839d17da2624459823d110a2f9c3cf88d30bd61f74051845706a20e9c65989fa8297211464f41398da20d5209ac2bd056e2f94237878706a102be0748001026a2f9415b8549015e0cfc09a8be517da110c00080e9056e05fc2ae87b30eda052c2f58139033a20bc1c1821d09c102be4cf85eb015e04e4189815f089205fc5f380610c961e34279414b81d2000419f827517ca140c469863b1166262422184dd035a05f4506864f124a08ec1c785c517ba0e2c2ad826500ed04e609a8be50a062fb4459898901ee234c2f580a307c228a41c18a7d110e180c44283a906a207844a383a700d201dc1e083cd199504d65f680e911a622cc4c48383026a107c23788fd14ba188209ac13517da03dc4c4813917da22cc46984dd015e17ac20383e10d762f9a09cc1a50706000419f84430bfe156c2a4827501d222cc4c48139124a234c31d823b08c21b0c308812f04f203a45ce8b21141a052c1328cb284f317ac20341a5815e17ac5f688d3116626241f041858c7e284a09cc5ed17cd04d65f680e911a618ec459898908860e742a4867f110e180c237888507520d4409a84dd091e0e9c48081390d9e12643b98be68273118c36180af080d04d6074839d047608cc46988b30cfe11bc2a483830c7626242218b21127e01a452e86210da2240423086110d86069409a82bb055a09941e083f10176066443f876d0536101a09ac25b0c22046430b841d082a01d45858135027209940c2887e834b0ee41dd83f307f6232c0cc82790c2e107409a8490830b1db434240f78706136c195844301be03dc4838be5164203a418e826b178627220bfc0e911a903f60bf81a501fa240c5f78549086e00040c284dd120e32ac19f867719a906160bf8757034a03a407e88b517de00040c28437067e015c5788061120e19dc26c82b70c2e0a2c07d809f00a601420c2c67711a9014e1518053054d00ae0c2802a81fb037c07e81f317d9235613a88568eaf05fc0d28bef0656186a2cec6d3155e2a520d7ca150509069607b80fd12ce18ec5f6417f82fe27b45f286db14b22ca445a8a95038606bc1d3844307da224c5f7854909322f7423186c317ce110c3cf87e1034a157c33541a58b3a0692284c8d517d90696350876d0bd6101a0bfc9ed17ca1b6c52c8b29116a2a540e181af074e110c00087a1044208642968a2b17ce0fb44498a890fc22fbc284831b0ff2126426e876d08c61b0c2038639120205fc4a28757034927b65f689890a5517fe2a485fe8f0303443c0436f8a26019c20d836e85eb081c18f82f48c77224c31d47fb8ff6284c54287f893d326244cc40d781ae1faa4f0cc1b1799277e60b86b30dd31ba4798498f8b5a0b5202ec41b00b9261e3b68845051113f627e80a3041d1fde2fd8bce8eb71fec3ad87f68e231c44577472b84d61caa4bec8db19a116962d28bd516762acc2c8495781d20adc14345258a4a32f2499cbe7160e175a46ccb5b12c923565178182860717a418148c385aa228c5e648b784920ecc7c0485b97ca019c15b8084909f2f5448281128ad30d842b44827979a24142d641c797ca0adc4f041bf837e071c48c461f8c3e27b44f482128833214c20c481d92ae1f823b5cbed130e1daa3faca2f13bd1fc643387f48fbb17ac50a891688cf119c62584628f4b3a1c62a411382262f5459d8ab318351d265658a248dfb38542fd8b3c8d031a0457646f38c8e19bc34c89c515f1139640384e48d673d1c5c546a79e8e2e32348cf4517191a2e42d86a68ce7216c79b4317862e1a9a133c2671ce9002e133800a84c7098c73a466f84c639da323c263001516ae4c785aa8b5b263c2d64633931e39ca2d2cb130b490a0e58982828227044c2d242cb81a20b2a134c10f04d107963d486f283c707940f1461b885e209a2fec32d0bf910ae427842a8b6316c45f745af81fa1aca295ca55116d123e26d8a8086f31bf41bc445b8c8e2f92011c02317c90bc609782f0880326144de43ed82061a2a1e2c0cd0ce50db646d8aa6866318fc31940e581ca0cc400c435783ba0db200ec01d17c904565db8a17091d039e0738114817f037c05f430b81e20c2a17ec8d90cdd0bae084881c850b23544be426991861aec39e411f88b62fb207cc0f90e922f9408f8a6114922fbc26d85030159047e3a482690e1a047a134c2690e92047a134c0f915c20cac0ee826916f62fbc26d84d3085d09a65e287a7048b2fb456d864916d903e63cf80f90e921c3408f412d8e1a166402580b3117a0e04134411f9d4e38ac1338da11576044c1428c6317ae39dc733807281f31d24715826701f23a9c6d0811318c62b0c73b828517ae399c03940f9978a1d2471582671b42044c6318ac301f238ac1338da10226318c73b8e6700e503e618782fd15f60ec42f58853178a2f9415b8a49134a2c3446b872117de03446d0811318c6112c4208869023e194c5f68b1f0eb224cc096806904b603e430b8b430fba14aa096c401025a2fb44c68973099a14ac66487f10c3504b630187f10a55047e5e28be50bd60adc4d288d70a2a297c5818bc5134a2f942f58853056e298452488d70a2a2fbc06882eb092a091403487590c52))))) (q (q (q (ReplayFast.packedGroup 6 0x2f14339455d91ae2f1409c8bef08620e0c1fe87a701ba2a841f583a50d860fdc20e82b70ce60cfc19e84bb0aba09d433c83ff052e1242339cbed19a219cc1dd43df97de0cec1d98343092e0f7a434cf7b1efa0cec4f7850c9053249c7af46098c122432094c1290a2632040b5887a843b13ac10e47cd92ea1c7438f81f286930d24414477782e207ba09cc1390ded0abe19d8789055d068e78e892e830f05640c381a304251b462ac8c6c8d0730e403d413987fa1a0c3cc80d30da21ddc46d832b16f604e23bbcb8115420e1c66046d197da1e643fb42518ed20942341c2cd0da2034c5e58aa1067a030a09cc7770d0604e2210cf2113763d7a162c55b058a10822f4c5e90f991e8e448860502360e42058c1ef0162077465646038fb2180a3adc6410c05183e10a843516910eee4d28b1f04d5078e434800882ff144c5e280e9083605fc0da81750e2e1d040f188a10be2251a0bfc41b02fe03a415b858319320ea403385130f4e2fb43ad876b178a211c22583bb0e2e23c43f889a50ebe2ba21ddc80500ce0adc28989af09e6220c00281ff0f46084c02f83bb0c1d251e53082f68f730c845f0444188822fba3d2ce7d0bae1e92339c847017e017c0a04439826617bc3dc4139827219ca207c4d90a9a103c21c493d8cc61c341914295852a084249cc4db015920e678e8f2d0b962a9218ac839062924be79089ba90730b5441c492786fe22da454c94d11522512430cda10b451ba64488ac510c11a9e34886e90d4d1a766da869d1b65131638b84c4915f0d4445782129203016c27948959e5a309c44a48fd8e1a269446a4743817e1d0a478c7171811235652f826b0a8227ca469cbcd05aa22de7918f31138d0bae74a82eb1d25227e22a84530c7922562e58c16859b1e9c16648619582228a41cc5cf0d8d20b635c8b10905318f44cd476b8f3218fc403875a8aaf155c29f41438c821daa0a0c143028220fa3b3c4310cd51c1e19b8c9a8d0b182c39289648ce7227c462465592de225231dce15112227821f1c43107c517ce0148932894728541ec440b9c66213a166cbc50069017e414882f00bd091651483b88263106c06280e30599017e5f6876100d2017c5f784a30262197c32d8831081504c6034876117da017c5f784a30a062a1432a886110d22c7c4b3863b041e04c42f984a316f6211c5e2844b14922e541228b0d1272249c2df8bfd03c21d9c05c861f14ce2572251c8d712bd017e419805e881732a40f984a287c70e0c2a48a4283cf005c00a899b1601070e1d382ef03c1017e02f8bed0ec201a40e185f303ce235c3a18b1e8387017c0e18bed0ec201a40f3c847057a17ac0f384dd0412235c0748503085e20e433984f3015a0e140ff81cb07ba115c1f584e904ae32520f3c6bb0e7a07fc27941c38bd6017c5f68761057a211c03486f711ae2f1422587d70df6123c07481e7124e20e42798a6103f207ec0ff81d108161cf41ff8861122e16fc35d84990fd221c42de861e80bf2fb402f83e317de20cc0e143e3908e11bc5bd882d02861c1c0f98b6a83871c34423814903861d8415e806917da017c58f83e312fe263418f821b0d090f8e4c886c317da2c7c0cb8967108e17ac39a80690ec2070c4308869062611bc15e84f30f2e22dc21782090bd6211c074831d07ba16fc5c085050b7a21c425d83e30c3d231e16986ab096122de4238bb516ee269a2dfca1d129e245a1eeca2907fa00aa166c06b0231082633188c680bf1b445f78549038610dc38688470bd61cd41d286c306160c4c46b8383116e2fb43b082bd00d2028c07489a9059a140c4bf88c707ce021437a805f0446023c41041c3908e2fb436883a50d86234c38685eb0e6a06a40a4831311ae1d8415e80690fae2f140f386fb01d213dc16681c3178a1bec4d288d70fae077415e827d0b7e0c7c58f821b0e85070e0e183e707d629845f782ef069a0ffc230854d083a1054248820909e5070e4938b0d08962f1446b85eb07ba246450e87e90b7a24e4586884703561d9c10981c30c3d234e33188c6916f2fb449e892f0fae0cdc45b48c797920d6a45bc7d710ee2f14074835b0836132a3ebc70d178a2b92306c7d70c1922d664a83ea88cb01dc0a3440b97de13ac1778839039611942058b4a90ff31746414839838a13ca172c32705c916d636185b4855f0abc19d47f796f61a221b8c55b083a0dc23d9c2ef0a9201da3b9c40d01220e7211dcc2704751d5e7bd83d11ef918065838ba887573c84300414d979e20e43194149829a052439a42af8f16248203cc079075504de26f8137055d1b4636083a48d67130c4634697866e25f21f2c0e907c91a1613589ca8ce7267c4bf86f48c97269437d46018ce6277a2eac6bb0e7117160cb820e894719542818a84891f2c34572446f8d82128a22bc6c119391106220881887c30bbc2a483c0877721a4140439d85de15241dc438f81520494091437591a618ea1adc985035d0a9e7148be50e92168c3fb42a395622dc213cc38307f2307213bc8b71fa508ee60b83750d650876177835a834b04cc4514181938a39a4039417f81d211d20beca3911e104e63008be6826b1a140c08a1281ef1a5c3178684815f1bd44cf40a38a9202bc5f68989116603a4469844300020e0c1fe8a43047a180c44283a901460cfc13a82770dea2f9c3cf813501ee) (q (ReplayFast.packedGroup 6 0x2dec5248e2b0c16306c1a18fd30b2e3f947f98fef111e129c2548bcd07660c5213bcfe11fee3fe47f78ff1111e3f94254827684b3010c1c1884312ad077e1c183fd00862fb406883eb0ca6331446b85490a72077c45c87ff12a22bdc5ac8b5b17622d045dd803f04a209620efcbed11ae077c5af898b13122d6440841df890e3f847c6838300863dac7ad8cc51b421f9470a8113097a3a9c565866f1cce01cc5eb8683096214e441c84571e3a39c42a489d3183e3c844dd8f5f1ede119c3c2866d0dc2175c73e8fff077a0e0c1fe80430a9210c429c8cc501a20fac20e865311ae0fdc4ab87810efa1e8414e8491012e077c5d88b410a66058428e88bb04b22c340c143bd876a38ac60d8343175a3fdc2d3845d05c62f1c4588fd31f9e2dec5248a3c86873d6c4da8cb51ef63df450f86c7079a230c2e7425997da221c442860304b2096c1dc83bd074e27ac66483430822084a29cc3831086255a292c0cf0cad0f0e2a483c281a72fbc275852480bb034c02e4043808608245f6408397de0bbc18f8207009a01dc04185388c8f0c247af86e11ede0eec0778646899b0ff426647f189b611a23d5c4cd024e137a3d1cf6b0cb11dde22b86c7061230942ea476b961a16f2399c90707e2105426a44cd899a221a371c90513fd133604a83d309991b5626f8a468b631b9c2d846b58e721cd435a85e303e51b467e98311091222fc2d5c3bb0b5516be370886f07761e1447385ae8d9b21c4322403b8c8200ea32bc86f0cad1b161c783008d37117434cc495090d1a0e79685cb0d5519ce78e80731ce22f5c41c84570cb2033c7af86e113760eec79082e30be619a61c786230c0e169c09e8a908843196478e84208cb3115c7b780cf07ba195e37087850776191e47382e31fee15d2319c8a311a518964378613819e1e142eac6e111ce16c61dd85af9fee16ae18085758b4e0e3a157c33b055e17522b9ce3316750c4618886e28a430c447f4449593c61b8a244c9e31fd1119e7ba8f8688af3dcc36243dd9ee63e1a1ebc6470d35002e005869a878b191c34c43bba052195a1cbd0290cd10e3e814865886df28a44fc83ea86bb0fe41ee40c38f56030a058c6130161035e00980d684d304bc13442f58eee2f920a6c11302990bc63cf87f685cb214c22b42cb8e06122215fc32106dd059e217816685432dec2d840f181e216ba124c38105c908ee2338bee827304e42d5423782160bc211ac8ef078906b611d88948273169431940438cee010a061c397071e194c65640bd89221b42056c385111101364cd82f4808702b409c8bef009a183c14c80bd01a60c7c021806107ae08dc61440bd818602f416540c3809a12ac0d6404d97da1e9c5e280c3191a26941dd804d00be02fa061c13917de030c3d38bc5015a2fb446b88450ce6222438688d7178a14541fe80d3058610bc496823d081e0fdc19f86f5059608b40a982970d86124439983ad0bc622ec55f81f30eb609aa04dc09b145a1e8c24a835c83f3287c277813d09be0c0c0ac848d0d8608d429041ad815a0afc1fe80d302722fbc0d682c309ba0fac377841503f20714150824e835b235c5e287a70ce502b633b80ac82ff10bc092c503127102b609c8bef015a049405b817e824b034c20d8acf07522fb40618bc50f4e2114386810f14261fc436a87470e721cd43e285e303e631ba087c2b700ce034c1fe8b2d0fa60ce418f8960815b3dac7c680c3021e02b446b8bed178a1e9c09c822f0c7e201c3d68a130ff220bc0bc8124815b0adc2e588d71e5a175c73e8da11596191c34d8bed14de3d6c5e2902902722fbc38686830a2a38ac0d6859b1c6604f4427866f13aa092421784dd003602b40268f1d05a6399c3558e7109621e9441c857500de266402f8b1f11a9092646b8bc50f4e19ca092cbef0a2a06b44d781ef09be0bb40e881c508be0ffc5308736821f0adc5f680c303c6172c46b8f2d0bae39f46d08acb0c8e1a6c0698a6f1eb62f148148f8d02722fbc70a88450e1a044c28a866f138a043c43f842f12723c7416986ab09621a0c715824911222b1437483510426049445685731b4238540898e671ce115ce3d2876b00de15ca124ce151b42306c5378f5b1e5a172c2eb8e7d1596191c34d81130cde271478e82d30d5612c4386884503c62fbc2438fe1178a40a47c68fcf121a2f3c0378e870f4a31bc41c8b771ee61b340678869180e3c844dd8f5f1ede333c3c289ab04923e047bd8f7d13ce2e842f58624921b3d6c79685cb0bae39f456586470d363854089866f138a3c7416986ab0962306c3b58bcf0f4921fe46b8bc50f4e19ca2b9c9990c2e2b242b948699c2a306c7338bcc8d07235c5f68b2110ce1a0c3ae85f70f6e1aba3b5c8d71eb620e42ba8ba10bd6112c2df862590d21cd2087cda115963854089866f138a1c3446b80c3178a14542e58f2d0bae39f4323869b17da29bc7ad87a720523e3409c8bef021e040c3d6833b106621fc21789390ed63c7403482d30e5e1aac25886251cce39c2312c7a5107215d403789990c4a09aa43fc7a711ae2f14339487b962e252a3bdc77b0e69157646b855d04251f2656a8274824f049c02d8616828323f402f81408cf3144c43f455d86a21f220a4c14902b9048626e86f5120d00b6016812100d21a4a061c13917de19e42ae899f067a030a33cc7a711ae) (ReplayFast.packedGroup 6 0x2fb401f80571786261457f405785ce3d6c5f683e90086037417383fd1eb6015c1b580a1056e010c06e8adf081e08b45f689f7051601f414b80b5070e07cc49685e309760a7c18a83fe816b010c06e803f05161db478e8ea71c2a097c7338263078a113c1b589c517ae0c5c2588adf159a235c5d88bbb1f1a0ff45358b7b16e63f3c1e48e71183e298c0a440a1807e010c73382b71d4e12ac7c683650681015e173804301ba0ff47ad80570096028437a892d0702041c64940a18086012c3b682b11cce2bcc0ba88d70de23e345f68fff09560f0c0508f1d00863a9c70a825f04c60f1422785cb1e5a1aac2588e2b02ea0ac401f8bb11776121c7f08f6b16f62dcc7e7834f00e62f5c41c8457019e16c4473878510de0ef412140a1816a0e1c4c5898907ce29f417084b906da208c35a876512f600cc13e8795005e0e44103822f0142137c1d640b5807e29aa02bc2e7007e1bc47ad83f50dea24b41c3872916f60adc02180dd0dea1fac02b892d07020e1c54f8f8d007e27dc1458227045608a4182847901b63c740218ea71c2a097c2eb8e7d07ae113c7338263138a2f5c18b84b11f9e00fc2438fe101ba3dac41c8457019e1b8405a816b027a21bc3c288e71fee0e5c180838f0b4222c47e989b51ede3d7c0d18c1f1ce2368408940b58a0602d406485670182122c6498061117603ec30b43f5856e00fc02180dd0516399c1738f8d1d4e0d0406d8bfe87d30fa402183fd01ba0fd4378836b0dea0f9c646440b9316262446f881087eb00fc2c2870f0e1207cc57f43e9890e3f847b58bed007e1e7c3f78b6d15fe3f3c5b98b7700de262c4c482e11cce0f4678e80431d4e385412f85d71cfa0f5c2278263138a2f5c18b84b11f1a037401f82cb174a38ac58e834f137a39c441c8c1f08410abe4738f5f0f0a3dbc1ee4149890e3f847b58bed1072115c06786e103463d7c7b784670f0a239c7fb839706020e3c2d088b11fa626d410682af12d605221e4c8d7069e38ac2f58c7d0b7e12b21b5c21515e50d964b0836b06ca0fa2061c1750486121433388bb0186137a1e1c8d117fd0ef63d78a1f025214441bbc03309be12321a7ce1504be27fc71e8e3f12ee17ac3cb87e909e10d067ad8f1d1c2a097c2eb8e7d07ae113c13189c517ae0c5c25884ab1c563ffc2438fe11ed620e422b8da103490b9e5f6803f05ce0ca65e1898515fd0c561fb868f16290b9e06e824d17da08ea126c011002e0c9c3f5423b807e010c15b8ad5040e08b41fe80dd13ee0a2c03e829d052e09342a78b7b054208ec1a683f50d1e0fa2126ca6b070e07cc1f783f7162a1c3c2f1841d053e093211bcc17046d0b3e1d382ef17de1b045bd8530851b0c7c056842c84df26145e18a5310b909665f6875a849739c435b8c1f019e22542d742378d6e1492106c84d12420abc3c7891a840b3dac22b85d71cfa2fb47388c1f03463d7c7b784670eee0c242e785b105aa239c5e680ef12ee24820fcce1504be368420541df9c2a368460d41a59eb6097c13189c517ae20e473e8113183639c460f81a31ebe3dbc23383430f0a2eb418c85b0832b3dec7be884d13d627c40fc819d1399061e4738ff70b4e1af44da80cf1fa60c447f28424828705ac10281f082571b8c2d240ff8eda0a6422c40fd9ffe169a07acbcd034a209a04acb210bb50226106824a807f010c01f82b701a20a2c4fb822100ce0adc068841b01b60d04098847501fe28d201fc03f15622df402180d1056e2fb414589f70f3e1db429e81610bba235c044884301ea00fc02187e501a20adc145876d16fa1e7c0b089f70a7a14b429d8843012a010c068879f056e2fb401f8b7d13ee14f44218bc315b60a2c0b088d70a762ac4563850911760b9c3e4409596fa177411b821300062fb434481870d8608ec26f840d012a09bc1e140f58d122fba044c55d13b6107c528403f80860adc068803f069e0a2c42b822306ee14b407e850b00ce022407a82f117d903d65f78a4f10b62fb44c283fd01e90226021803f01a2215c15b834f044603f41bb808917de0bc45f640fd807e04ac07e8043056e034442b834f04460ddc5f68143101e28ea095c12b17de00fc02180d1056e0d3c42b82230a060ddc29e852d17da261429d85330efa0ff40ca8bed145e124c28e88bb024e133465d880918c1065637a83710e6504ae5f68043056e034401f8857069e088c1788376809b034420b812b08e900fe01f804d17de0bc45f640f59172151c30b80f5114e0ca2094cf7b1efa0f241e887bc81130b140338431056e03443c0877d13ee0a74299812908ea215420b8ab6809b010c01f804d07fa0adc2a4878113ee14f408281950b2501365f68043056e00fc517898513ee0bc41108ad50f921524027840d0f661dcc1f082ef08620adc068804d13360b9c1f888bb082a107444387ab024e0f4459a823b0422138c2738a79010e02243de85a9059d00fe02182b701a233141c183fd07d6235c3298bed03be2fbc360803f11722c5c51f828d029e2ee441b87810fc2161a01fcf8d03be3f340218f6b1eb633146d087e51c2a044c25e8ea7159619bc733807317ae1a0c25882591072115c0678bed01a200fc7f08113159619bc0398bd71eb620e478e8bef0d823f347388fff1cfa307c2eb8f2113763d7c7b784670f0a239c37382770b4e11741808bc70956))) (q (ReplayFast.packedGroup 6 0x8941c282e111be004c383851517da03742008bed007e2b940558a6f070a1e7c38d863d05da0192009c00f198e297c022822511be297417085150122004c00680571272005202bc03f17da29bc7ad8f2d0b96010c7538e1504be025c37986ab096219bc4e28bd70f3e294c2438a491f9e3f846638fff076a38ac0ef80570b8e022202bc90f00ad019606e82b700ce106c6064045807e2fb4537879f001e331c06e804508021c6c53580bb01e62fb432080dd080201941e340bb808602ec022800f15b22374289826b0436178c1038171056e019c0e3878103ea1db43bd40bb801e2fb402288dd14be297466380bb131607cc17088df04362b9410380ab019102ee01f8bed001e331c3cf8a6f0e36011452e88d7076a02ec57282e10c8201941e340f38c821e7c3818a130f8a1f0439c87470e9a1eda032c8dd0a260ff406e82b700ce106c064811d181a081c06288a701e60192055c75f0ec602ac64c40c9856e258a05dc93b126a2772022c00f008a140c56c8939002901162e58f2d007e2fb45378f5b001e331c70a825f00863a9c7ff83b51c56077c2b9866f0de627143558bd7096201144c28056802b00fc5f6800f198e010c06e8e6701763e34064801504d503265f682fe8177294c7f084871ed62fb45378f5b0b963cb470a825f1cfa175c1eb8ea71e3a113c35584b104c627145eb883908ae29247e780971ce2307c0d18f5f1ede119c18486e111ae1e7c663878511ce3fdc1cb82e3071e16844588fd3136a0d0c7bd8f7d03be27c44f58e2b0f8e19343f0815b0d9e101204bce151b42044a02bcf8d007e2fb45378f5b14a6121c5248fcf1fc2331c0218ea71cce015a044cf6b17da29bc7ad85cb1e5a385412f86f30d5612c433789c517ae20e422b8b771ffe235c1d8848f1cce2c74738820d183e21bc0d1864680af3cb42eb8e7d1ed639c460f889508ae19640678f5f0dc222dc1dd82d505c619a45e64045807e2fb4535800f198e29bc7ad85cb1e5a010c7538e1504be0ed471581df0ae61bcc35584b10cde27145eb8fff14a6121c5248fcf1fc2297402b803f17da29ac0078cc70f3e29bc38d8f5b0b963cb40218ea71c2a097c1da8e2b03be15cc37986ab096219bc4e28bd71ffe0ff4529848714923f3c7f082cf011219041e380971cce011417f8f8c808b3d6c7388c1f112a3cb42eb8e7d1ed6011432c83b7114e3d7c1e98632812f2fb432083c71eb63cb470a825f0ae61bcc35584b10cde27145eb85d71cfa3dac53e84d11cce06ec1e68e710c0a307c5e6889505aa3c8c4318f5f0cb20bfc7c6408996ee2fb45378f5b0b963cb470a825f198e0ed471581df0ae61bcc35584b10cde27145eb8fff11ae29247e78a531fc229747b5826b05c20ec42478e67163a39c41068c1f0d6e225443783090b62239c3c280151f19015e41c808905c2015c7c682ff17d902260218ea71c2a097c1da8e2b0ae619bc4e28bd7007e2fb45378f5b10722ddc2e58f2d0de61aac2588fff11ae0ec42478e67163a081202bcf6b08ae19640678f5f0b62068c4738c1f0f0a2f3c43786230c0e04f2022c3951cce3dec12540158cc20d6a007c01517da00fc0648015001e08941c28091008a0e14444404587fa121c7f08f6b17da00fc3cf8a6f0fde2db47ad8aff1f9e2dcc5bb89b900de26144c482e11cce0f4200acbc300862fb400780150026003442583fd01ba0e141f5865317fe280c35486f1008a1ffc45c834b04a201a415e89570f0201ac0808122808b00fc5e1804317da003c00a8013001a212c53783fd01ba0e141f5809114062ffc7338f8d0de208947f08487008a00fc5f6804314de03744ca86a918320d242e383470a961534535898905c20db43c083fd01ba0fac05d8bed0eda1ad414b83fd01ba0fac20e831501121ef2022c05700de262459f82e1005a2b343c0803f17da01bc7b58a6f1eb6385412f8263138a0f140218ea717ae0c3c34184b11072115c32985d70eda058435a80451c5636840d24057807e2fb45378f5b1c2a097c13189c5078a010c7538bd7061e1a0c2588bc31f1a1bc45d88bbb16d2025c5bd8b73057a3f3c145876d06822b3456f81490792310a022c74d185d00b67b58f5b1c2a097c13189c5078a010c7538bd7061e1a0c258883908ae175c01f84ab1c5636840d2400f97da00fc02b804500ae010c06e800f15e62c5c0258241020200b2022caff13162624170804481932bfc4c4898b05c2011658b8ba48073037412688bd06c20114030803881830cec0018f7b143e0e4c29b400f807e015c5f6826f07fa003c0878a870955003e5f6803f00ae09bc02180dd0de22b4c252800f01ba093411d400f890e399c3c08297053a255c6d083fd1d4e028456f800f070e07cc49683eb07ee178c37a84bb083a0a7c0c5400f8a06235c021803f01ba015c5f6826f0f021db44ab82b711722c5c02a812716f602d4007817100fa03044d1815b0932060c1ff84bb0cfd030646b8b1704fa07c4034880d06061a4c4578a9f045e12ec57e40b581ba2fb437a87eb0cfe01842fc818281433d6c70a825f022619bc0398bd71ce2307c78e83ab03463d7c7b58f6f08ce1bcc34584b108ae2fb41378f8d0f0a0c6446b8b17094a175c73e8fff10f613d43878e2b03e6306c02a834316f60c447e783bb1fa60c0429088bf0ae9015e5f6803f14de) (q (ReplayFast.packedGroup 6 0x235c01c802d001e298401f8b1715d61324530879f157a24b41378bec807300e45e1804307fa03743e98385001e0adc4fb8081151900e60168bed1172010c01c82b1162e2f0c06e800f00ae132425f8adf125a189c025836b070e01b43b680b480af00b45f6803f00720ac406e800f14c212ac43d870f0e1220dc2cc81f3042e2da45bd8bef0e5a018423e4039808600fc0168bc301ba36845f6800f00722fbc15b8b1714c23a9c2368fef085e10d4255847d1cce01a403080a10d260c7c2dc4039962e2f0c5bd837500aa26344c5892d05c2132453a402d807e003c01688d717da1e7c530803517de2bfc217898b13122042016c03f1786037401683fd0fa60e144de800f14d62dec5f78435151900b6016803f17da29ba016c0391eb6385412f8043007e2f0c007802d17de015c1e28487085e3f3c7968f8d17622eec7f08a611d4e2fb47b5898b13120b84733805d00ca2f0c0078039131a00b45f78433086a02b44f2405d9e3a172c22786ab096201745eb80731b42044a032c03f00722fb44c5898905c23dac7ad8e1504be010c5e1800f005a2fbc02b83c5090e10bc7e78f8d17622eec7f08a611d4e01947ad80f9005a2fbc01c86830962003c2178bed131626242438fcf1fc2003c53082e1007e010c5e188d715ce2c847158ea71c2a097c7338263138a2f5c2c48f6b17da3d6c7ff8f8d17622eec0fc8e71183e225422b80cf0b62239c3c2820d10dd01964e28f1d17ae113c341808280af097c7338262807300e401f8a6a8073003c0168bef16e610bc7ff84871f9e3f8402b8e6700ca00fc0218bc30e0638ac06e85991f1a2ec45dd8ea70072022202bc00f005a2fbc5b9854f085e3ffc2438433086a3f3c7f080910e0638ac7338f5b1c2a097c13189c51cfa175c1eb80431d4e2f5c1878683096200fc5e18f8d17622eec7b5809717860b3c02b8ad5063d025e41c834f08ae39c40678c1f0b62068c15740919c2a097c73e85d707ae00fc0078bc3005a2fbc2a78f5b085e121c21984351f9e010c7c68bb117763f845308ea717da3dac7338263138a2f5c1878683096201745e182cf00ae2b5418f40899ed6385412f8263078a3d6c7968f1d069e172c22780731ce21aac5eb84b11072115c06785b111ce1e1443783dd1ef63df450f8f6f079a228c7af81a30be6368460d408389620172032ce1504be010c01f8bc31cce098c1e2800f005a2fbc5b98f5b090e10bc7e78f2d1f1a2ec45dd8fe114c23a9c5f68f6b00ca010c007802d17de10cc21a8ad51095019678e85cb0956113c3558e2b09620d3c50d805d9ffe20e446b84570b12033c10685ae80af18f44f2402d8de20adc0168b7b0d82010c06e800f14c2015c4c6850700ba0ff406e845308aa019202ec8a5141206c402e4057807e2dec535402d97863e347f0800f14c23fc4338842f086a10cc7ff80570562020c4c68507113e399c4f2802c810700fc5bd8a6a80af003c530867108aa114c5bd804301ba015c4c6850707fa019202bc03f00ad019614583b904b624da02bcb7b14d5003e0328bed001e2fbc5bd86c118d206c402186f114921c94305898b05c2015a032c03f001e2fbc5bd8a6a80bb0a2c02e893702f60b8202ec0ff0515015e07f8780809b3f4c7fb88b1072e16841c78300802f307c0d1401590a631f2009ce150b4a097c337807317ae309c7b58fff0956196400b8e2b1051003e021800f14a6004c00a851305ee05d415880dd00ba29fc64c804d0e8219e410885630ab208fc10187bd0521011633089fc802f3dac5f6860711220dec1d98236802b004c02180dd17da005c4c68985002a189c496836b042e1bd200ac03f001e331c46b8a5314ba2fb400b898b05c2145452f81f30bc626147c6806f1c2a097c02180130562399c1318ea7012e1a040398bd70d0629bc7ad84b11ce23cb40ba848714923f3c7f08f6b076a0ec42478e2b163a1d940ca81df0e5e1adc06786e107760b8c1c785a71fee239c3c2886f035a17cc4bb879f11ae112c4298675002a0804168401791ae003c529801302ea010c15880dd002e189c5648243090a22ec09380c2802f00fc5f68a6b001e331c5378e1504be010c73382631d4e025c34086831eb612c4529848714923f3c7f08f6b1ffe0ed471581df008a02245f6803f14de3d6c5358045002e0bfc7c64017807e2fb453782cf1eb629ac0228641078e08940078cc7076a38ac0ef8fff0f3e1c6c70a825f008603740098e6704c63a9c04b868100e62f5c34184b107fa235c7388f2d14a6121c5248fcf1fc23dac56a808309f6144428a8065002e15a409486b7019e1b841dd82e3071e169c7fb88e70f0a21bc0d685f3158a015a041c04315aa0ff47ad80dd0562399c0ba84871f9e3dac5f6803f1d4e25ec0198083042a05940b78291027a1b0c3b686b70bd2033c37083bb05c60e3c2d38ff711ce1e1443781ad00ae17ca044c67305fe3e32032c22517da081c14682491176096202bc89109f204141db4045807e003c5f68cc7076a38ac0ef8fff16ee2dcc70a825f0086004c1588e6704c63a9c04b868100e62f5c34184b111ae39c45298175090e29247e78fe114ba3dac13582e10a2a0ec42478b1d0eca083435b80150be6225443783090dc20eec171838f0b4e3fdc473878511c63e3200ac977158a026c5114013801e297c52e8cc7008a) (ReplayFast.packedGroup 6 0x283c3a1402180422f9c11d822b11ae2efa099c37505fa1c440f98b830df100865f3823b02662fb41048be50a060dc41c1824908862fb43d380d501d20adc58f829311ca0a6c53881fd18ee134c17a836902f21bd4034808f017e26bc135802116f620b4136413382662f9c11d855f02761d9c5f7413b91ae2fb4121413397ce08ec5f28bed004e235c12182091f1a08fc79685cb1e3a36341418e2b025619bc1e289c505a61aac7ad84b1111a04cc6d0823317de152421c85a3179e1e9441c8e7d1d0e3dac5f28bed0f4e042446b824317de121c7e785d71cfa3ffc446805709de399c4378bcd0f0a301c0d18f5f1ede061c7f0889b105e1da2099cbe704762f945f6823f004e235c1218bef086219ac2ad85551ed636842a48f2d0b963c746c682831c5604ac33783c5138a0b4c3558f5b0962175c73e82091f1a080c15b80570f4a3a1c2e08e6710720a6c09985a3104e301c0d18f5f041a3dbc3c280ab17de121c7e788d71ffe3f840c383de82672fbc099813a84872dec3e68b50847f27443158c5084772fc45f3879f047608fc3c38c44847f092c11f802717ce08ec1218bed01d2024c1c1824c84a318fc4038a12849b17ac429879f0896235c16587030b7e2d7c0838c8710da11ec0b0807b0c7e2ad2083cb2111ae1eb4083841f0401024e07484430f3e2c84622828701260a243d688d705760a6c1a887f507061524472849117ba070a121c79f188a2fb43d683510485092e5f3879f17de02e45f38bef04762dec3cf802701d217b40d5835104862fb2124c5430aaa143a121cb7b16421e6c5248a4503e628f211fc3b504772f945cf42378db6219c400422b908e0354478420397ca0a0c715812b1cce39c20bec8530bd628540388635169a08aa0a8ce71173e0192075c89d170e1ae435f83250425009e07583e317ce009c5108ab10c6a2fbc508817d108e2fb45f7889d144218d41e58151065d05f65f880ea826b28845f78b87113a1e0c10186310c1103ae0138be701d627445f6862b18a103ae013823717ce1e7c5f3841b0efe03ac2f588531442255c5f287030d9204d40be8ca2846f2f9c0138bed046e2fbc4ab80b709562f9211bc79f096908ae18585eb09f908062f589b7077d06161708322804f009c1c18185046e009c5f38201030a0cdc1c18419056a03a40c58a0d045508de5f785350abd08ae22189410456135a100c02717ca2e7c1008bec8457150c2ab4185804e2f9c0c2822a826b18bc4038134830b0cdc1c1841b164603a40c78ca317da1e7c1788bef016e17ac4db82df077e1f840c2422b97ca2e7c43b8bed01170cdc04581af031d047617088f4804f009c5f640ab91ae2bda01bc5eb10a611bc01b82e080e318a4209403183aa07642b085d8804f00c45f783e300e22f941c18be70f3e08ac0388be5023a08dc5f3807117ca009c622811d01d20a1c15683830946235c6d0879f00622fbc2a484310a7e156c7b585f10f0e3d6c7538f1d1b1a0a0c032866f078a113c0c08bd7062e12c42eb8e7d1ffe17b40558e671ce2307c79083ab04760b541148a0484773f847ad83071ebe08347b78b0f17de121c7e78f8d14f61e14132818711820e847bd423796422ba2115c8530bd61c0c1348c7d0bca03a446b84a309ea26dc3a2874b100108a64db8594823b01c43818be481572984135822505fe1edc2e88a8c80e3009c4ab4031949216140138be716f6292451e8989131609745f28956804f2f9c0138be50e2e211c604865f0cb6235c395402797ce1c3401388d716a1009e5f7841b004e0f8c15b841b01d2019c038847511ae04744d28c53015600c208ec84701d2106c03382b700e211d4604803180ce2fbc2a48513004210c4018811c844f1b94412420d980a119a102cf6b08ad080e5108a4b149a083c46f849c840308240ca41fb806e083a0fcc6530836060a089c6b71f9e2fbc243895b022507de3dd898b16c902267e7808917dd07d61748a9905b907c61758342819338546c6863b019107b603084f2831710540c541eb8dd204cc09c41c78bd61f0a0ddc337099506c647087dc81232f0c048411d83da07dc0b582b703d5009e013838310921c3407484a30376328c4d281b0804f212449e40259f9e2fbc0138025027a04720ddc69707c906c63c98a8a835b106c3dc41a584c60f120cac337031f03a420d84ca83170fcc1f8417b88ae184c04185d310dd05be1d7839b1359059628b85a282c312b439a414991be13d2094c0e904f1049e38188510eea31f2091c8b313ad047625986248227305c312404591d628bc1d1804504d501365f78fcf090e0132087c26b084d040640f821281ff26d407f8bad1f9a121c2d840ff9fa6148407f81010b55041e6168bec820b17bc34e84ee82033fdc297827681ff1254373852f1fc103e632083c681e7046c0818bed03e618fc0c78ca5085103262ca85ac818710542a840bb961e2f0c36540b59f9e2fbc7e98521117e169c1c7869b060102867ad80831ebe172c5e9409b930a1c0450a8bc30d961974142409791722ca42fa83ed0582236c33f40919f1a184a044c6bd136a033c36840839ed6115c7b784670c2501961418a2480bb0adc2c1405783f6010e15b8900807f2b8c57f8709081500e60f98afe802f005c7af402d9fc22fbc7e784870ba9003e0218835007e003c5f68a6e801f)))) (q (q (ReplayFast.packedGroup 6 0x22c0ca8be705fe28541858c5b074e00dc5f388530042065449e88e1142a2fbc2a484370bd6088411183350a02250426c804f040e28ac031801900a20804381822f0da901465f282b70042088466a8a2b13ea006414580510fbe014a0a5cbe70616214c6008184809f0e243ce403797ce065450a82ff006d008e04580210442088c19a81f1011600841108223066a063c04580210442088c19a8bed17de008c5f382ff142a1e6c027821b0bd607ea027c04f040e000422681e90ac9008e0458443011600845f2822104460cd447582f3056e019c01181cd13ea081c0a541e9874e07a20f8c4dd085e2502045c08b066e063a045cbed17ce0bfc5e181510cc2022a0dfcbc3006906a662088d106c1052e289833305f20e9c14e40a59b1a3dbc0df402197da00845f380a511ae2efc0528be70f4e211c5e28be5029602940108bc50df5038e46b87a7108e2f1407185eb0e1a1f5c390898b0e6a16fc2478b1d0352146a0bbcbe50f4e211c5e2841b00ce052c5f287a7178a2db40fb89e904e20adc074887315d20ea40ee827d02f2091c3fc89710f8a017c05f87d50c1a2afa0a5c9a514be297458f820f04e202fc02f883e81c71e9c5e2830b0e42237c02f8742812f0bf420481f302961e9c0748097046e05dc58f835301c61be20bbc65b13520d4c071c96702ed00860528bc50041023e37f85eb0296219c42380e28043008404780a517ce08aa0b0c24f082a23942e4829680432fb40528be7011e0bf401086ca82430de401c4021804202943d386ff0bd6211c32d898b0c521dbc343886b144e28740b08b730e51038e46b81970bca1cd437c87470ea21d4c4548800811f2f9415680a50036008405282ad17ca07c45f7864f085e007426e8be7024208940718385011e2f945e287a70e421c3402b805f11aa3362156c0a5178a00845f380a517da17ac3d38847055e197c1568021014a2f9c00482ae855b20cc46b87ad09c2065c1a889a9007206ce0d9891880130ab4004424d934a0932157c0a500422f9c5f28bed0f4e2c7c10f80df04d627a2004cbe50a0617ac5f687a7108e112c4d288d700121c3463e8b6d0b7e23b44bd42ad905620c42f587a7108e269446b856f18fa2db42df8b0d163a06a42de429f8dde06741818390853b31640f0429781d2132a149cf6b17da1a440bd424d80de272a049cd8d0b4a16445e78e871ed6115c5f680930c26301c4378105061907c601080a5059a2f9a0dfc9b5020a0ecc2d181f0837b3d6c6c689b5044e3dec7be8a1f020a173c1e688a306fd05a63c2834302d102960528be682d30c645d685b0814b02945f6816917860d6a0b4c02117da029417f866102a103e603280f882a309ac19440f99cce39c2052cba7014a05440b4879f11ae297c5f687c704a2214c2f5870304d201ec10985f7037e09ac0f980f882d30544074841b037612aa0a8cbe5173d0296598824d037a235c5f687c71642008422585cb1e5a05a47e78f8d014a3a9c78e82831cfa175c3cf8a6f188a03a41eb878704a23d6c0048287089e2f8c19d8213056e1aac5168ca500ca12c433789c517ae20e435e80cf05023f847338151183e068c7af820d0f0a239c02689b51ed63dba148cb210f3e21c453582511426270450042818f3e265c4d18803087d09360ca84ab0379052658c84090291024e7ad8f210756024a0b6c16d17c904de5f2847500ce0adc28984f3026e26bc0e081c90a4506f65f28b9e82db072c45581ee809b3f8424386e1009905a61488bed014a0084598844b16f61e7c3cd8a6b0fde3114128898d131607cc5dd878711be1784074824d037a245448b821314d225a44b5828102d205b450989b30b663192148cbe512ad0a364ad83b317a63d7c4378f6f0f0a03fe18c80fe850b1c4c5fc416382c6296a13cc6291555029613c802117de2fb45e18375130a06bc330865d0f52029213cc2791661041e5248375020d09e65f78a4917da00843cf827917de31143c3825116f62da44c4898b050a00845f6879f17de2dec5b4898d04f209446228787031e03a446d83d911890a161a885651642291213ccbe512ad02865bd8a6b13121592049cf31014100860498bc500410276081811b013909de58b88ae84bf2b7c5d0409381262cc2083c25d0af1024e0108b5b16822f9c049880510a61aec2c0409384be008456e827717ce024c5f6802116b62d645cf8be501d20a1c15e8383020d09de0108bc304be0652049c27704be00845ad8b4117ce1a843b681ab17da024c5e1819481270d444ab8be5164205742fa82130126252213bc25f00422b745f68be700422d545ad8b410d421db40d5827900422d0412f8b5b0d421db40d58bed17ce2fbc5aa8195142a0bfc5d98bbd0492179c346866104ed09e64ab8be50f8e092213bc917122a0a044498c3484bf12ac5f28956849b128c20f8b211401058e0b1891714da092e140858084932fbc3938213113225e2121c251042508ee15b828684673684502413592de04d2013c3fb053613a2010cbe704762fb4010865b163d0086010823b04662f9c01383b508322fbc05186f9032d08ce5f3823b0f4e2f940c38021004e04ec5f6823317de028c10f89a9032d08fe39d86d7041d087e10f88d700be1c2c2e2423386ea23e20c3cbed0cb62c7a09dcbed0f4e211c37d88d70e1a2d7c4d2883f00be) (q (ReplayFast.packedGroup 6 0x12c6208217042a1bd45f2837d0dde140c22281c909a5007600e84ab00a62fbc26e8be700462fb40388f8d1f9e3d6c2e58f2d1d4e3c7473e82830bae0f5c22786ab096200843d0801d005a0194337818117ae20e410280cf1c522c8446b844b01d210bc294806b0f0e201415e886510da368450980f90752399c60f81a31ebe08343c2807914a622e44d18c15181501e65f3802317da01c47c68fcf17de3a9c7f088e7009a3dac052406b97ce008c5f680711f1a014c7e78f5b0b963cb47538f1d1cfa363414185d707ae113c35584b100421e8400e802d00ca19bc0c08bd71072081406788d70f8e0944590844b17de01ec50082130b1624c45198a2d1b420a9c60f81a31cce3d7c502820d05aa1e142e782271fa614840268a530502268c432843e805b094459088d7089603a4429802d0f0e2014432886d0ec2284c352815d129e16f453581a713663192016cb2111ae01ec50080690eba1d843298b9910e500765f3802317da01c47c680531f9e2fbc7ad85cb1e5a3a9c78e8e7d0506175c1eb844f0d5612c40748be51c560adc095828b1cce19bc0c08e7117ae307c41c81a3040a3d7c10683090f0a00b45f280e9056e0a2c1558be710a6008c5f6807111ae014c5f7802700421e8426e801d00ae10bc281899f01160cfc52988b9162e0434369859d07522a541ff8c0b034e055c0e089550a9e0c7c27981ef0902051c5ee88e500d2120c50c8693093629f43b88bfb074201e200ec05317de13745f38be5056e03a4429802311ae2fb401087a100ae0074217899f00c60d4404588b9162e2514034806b181500b67ff802d00462c5c5298fff17ca22347158be700e23e3446b844b0bae3d6c6c68487092a0eec180838f0b4e3fdc2448fd3044e173c16a8bcd094a00fc43d81cb17761c3c27981f300d229ac0ae8b731b4225440b2406b80d61aca045cbed003a2f9402b813d00a62fbc0118f5b1d4e0a0c715812b0cde06045eb883917ce399c7388c1f03463d7c10680711f1a1e142e58f2d1e3a39f42eb83d7089e1aac25882051f9e0c247f088e7009a26d47b58f6e80e3261417f8bc302a219840d74063845e18bc14a405397ce2dec7ad80230b963cb47538f1d1cfa363414185d707ae113c35584b101d22fb401087a111ae06fc01a8a6b1f1a2634037898b1b42014c5f68be716f629ac4c5802311ae00843d08063014209442fb80b900f5018e5f68be716f629ac037898d00421e840df8f8d0046235c7ad85cb1e5a3a9c78e8e7d0506175c1eb844f0d5612c40748be51c560adc429812b1cce02e40d5866f030239c412a83511ed62f5c60f8117083e1ffc41c8f2109863f841028f310b360a32029c10717ca38ac15b8853055604ac1458e67017206ac3378181053639c412a83511ed62f5c60f8c7106de107c3ff88390346205420e84151fc208147af869d093e08347b785a302d101465f282e115ce0b940ee892a809f16947338e70806f2f9c42985eb142a01c405d402397ce008c010804f006e0884111817d00a1013e011805317cd00de01b8bed17ce008c0108a6f0fb614f45bf403797ce00845f6802314de238401b87a100c629dc07485490862088451087db11ba009c1c1818b009e05bc1ed819917b901fe5be8bc3054501b62f588530e0609a2031c63514422e1c39187830ca9014e5378bec806f238417f81348047014c0118037178a2f9c38b884718122694450405380c6014c010822304420142031c03700462f9c5f6817680a700dc1048bec806f008401b82210446014401b8bed0046014c5f380630041013e5f784310a92013c13a80190bd62fbc26f8a3117b9018e1c187db05fe08841118bc3084615b2029cbe7004200dc10c82210446014450a8be500ce1e8420d80e910a601b401b80210fb629941fd80e908362f9415b851f00a6018c2c1854917ca0b1409b406d8bd606c423a80f700da0d42031cbed006e00845f3822104460bc4028405397de008401b8221044601445f682f117cd0146062818e806f008c255802100a200dc029405180a22f940108bed00c6022c51482b700ce063c53d8339063e01fc1b1827c811701445f38be510a617ac01087a100ce106c0748ca3122e01b423a80f706a101b622482d910b21382031cbe706520bfc52e814a80a306d45f28be700421e8415b8067083603a402888050a26220c3fd81790ca21ff2028cbe5056e03a420d802100a2128c1cc806d018a258a028cda117ca01445f6808b056e3d6c7538f1d050638ac095866f078a113c0c08bd7062e12c45f385d71cfa3f3c44680231ffe00843d0841b01d232646518e6700d6018c7388bcd183e0b5479083ab060e08147af80cf041a1e140168b75151a258a045cbe71f1a2f0c4c282ff02a219844c040639b1a08a42d1405391ba06a2028c0210f422f9c0df8b7b14d626340288a2914f5014601087a117ce2fb402880b911b62dec535898b131200d45dd80370896214c0d581630bce1784109820f11321ae412581e080a32f9c01087a1037e063a01bcbe717de2dec011803717da29ac4c58106806f2f9c5f78b7b00422f945f6805114d600dc15b8067026208b403f81f304fa05141b6403797ce2fbc5bd803700a20084535898d0f4202e446d8a4914f628a4429868d013a0922028c18f006f2f9c5f780210f4206fa011c02317da) (ReplayFast.packedGroup 6 0x9443fc82bd17ca38ac1018179111a307c0d18f5f041a0c246d080370b461db45e681ab0c720b545a28b4716821b0c0c885cf0dca03bc03588d7145e00a4459892501620724230406b9f1a089c7e98521117e1a643e588b1162e2baa029c021002e2f9c5f682190442088c3d082510dea2f944cf405197da00845f387a100a222742c68c49170e18d4081811b100e03ac32140518046008400b8be717da0144026403781d200da028c54904321e84299853d0a76014422588d706a209540e181e1145231c450e807714da29f41dc88150ffe096c00187c709be322c5f2851d01c22bd2028c04f0f5a1db415e80e9051501365f78bed00422f9c3d088d7009a2e1c5cb858d035619f4198404f8c5e2682026c021002e2f9c3d0852d0a7a013201bc251006d01365f78a4916f6235c42986df0b3e15fc1d3825b048a139201cc8d7095600c401bc51f17c90016064800501e900a6600835a802f005c5f6897317ce2df401087a10e51007646b81c6802f3d6c01185cb1e5a3a9c78e8d8d0506007470a85a50cde0f1422786ab096217ac5f68be700421e8422588d7061616fc00b8b7514a63e346d080290046005c58b8bed00421e845ba801d0bd6235c2df8be70616112c4298039024e1b2438180150ef200dc045403980421e845f38bed003a014c5f7842f002e2c5c46b80e91cce00e410a821706fa2ae437a8207063e01a433f81f48073294c5f3830b10a601345d0825f0e1e00e2026c0210f422dd47c680231eb63a9c6c682831c2a1694337807317ae20e45f38da11c5616440a68c1f03463d7c10687850bae39f40298fcf0b963cb478e83c5089e1aac2588205019e2f9428182b70bd6235c2df804d131201bc4c580b505c2089c00a85cf02860b542c58826809b2f9428182b700a62fbc21788d70896214c02a856b11fe153c5b98bbb073e0054282850d0d86050c2798043104201a4117827680533ffc25580ab10f638ac5dd870f013a16440f98bef1f9e399c0a68729090e01cc5b98bd7144620e401482051266033c0d18f5f041a1e1424a83bb06020e3c2d38ff709123f4c0de8f6b1edd00de10a821700a1005e00e85eb11ae16fc5f388531c2a2fb475380210f423f8400b8fe1003a17ac01188d70b7e2f9c2258f5b0b963cb47538f1d1b1a0a0c70a85a50cde0f1422786ab0962214c0748bed00421e840298bef1f9e013409386c9006e17ec3818b210f8e36847c6804f002a0cec2e6877917ae20e410280cf0116085410b8e670dea19fc5f1811b1ed6165443782fb00f1013601087a117ce00740298bef085e03a45f282b70a060a2c0268215042e0b0c1be897b0dea0c7c04c89070316136405e84d4809b3d6c01185cb1e5a3a9c78e8d8d0506007470a85a50cde0f1422786ab09622f94733807317ae20e41028e710a060adc01087a117ce2fb40298bef090e3f3c7f088531cfa307c2eb8071034636847c68f5f019e0834041878500de239c47f804d17420054113814300d6173a00bcfff09562f947158591013a2fbc7e78487002e02845d0815f05b2112435d870f0c2a160431c878d0f121e2c2de862912f62eec46640a180463d6c7538d8d0506007470a85a50cde00845f687a117ce02747e780171cce01cc5eb88391ce20c2c2e58f2d1e3a0f1422786ab096203a40508be710a617ac0108a15130a2f0c1ad81b11802254c1a880011166012407b8361079e28da050cf8d01063d7c0d185f30c02181c2c58da10271005e7ad80230b963cb478e8d8d050638542d2866f078a113c35584b117ce06040388bd71b423e3441c814d002e020a04ec85306ea1b0413c811c8117235c3e38b2104a2206c51985bd052101ae2c5898e80a723d456f803480a322e407486f50cfe0a5c40581f303f100f65bd828503e61ca200ec03d095601445f78027004600f45f688d70f8e2c84010801d042e08540748be70dea1374217804b03b619fc26985290eda014c40d808b130a01aa045cbef09ba0b0c07481d502c1022659088d717860d6c32e86ea80f31e142f988e7034609cc026406b97de1e845878bc306b6197413586b10e6e0004459892508c20d841ab81d313e9014e5f7842f042a085c37a87a10c5e018c0738361063e0ba4238870480a300f42558bed17ce00843d0803516f6008c1ba803d11ae1f1c590801d042e085407486f515be012c33f876d00d602bc028881b0d7e067c2c0862900a6066a035c02317ce00843d08a4916f6235c3e386c10d09014e2fb86b080a318bc46b844b006a1b741298bbb14da0d7c0f0403d803a2f940ba805700422f9c0118bed1cce36341418e2b025639c47ad8ea704c601cc5eb88390b963cb478e81a5089e1aac25880531ffe235c22580e900963104429888d042e1e84118824100e23e3403580511fc2294c45c8b1700f2042405c86d309de00f454a8aa915463dac437878501123dbc7af81a30be605b45dd851710c101465f3802317da01c47c68021003a08c45f280571cce0a0c715812b1eb63a9c131807317ae20e42e58f2d1e3a069422786ab096208140298fff011600845f3801d17da014c46b837516f62924535898b00a1022e5f78fcf090e064c309813d1ed621ba03ccb1711ae0d44605406b97ca08bc31781ab100e153c5bd863917de1b0c0c984df1042084439682ed00c2233c22f405381d2))) (q (q (ReplayFast.packedGroup 6 0x2984590879f01d20cac47f8ad70fe219fc24c881f08b626fc109404d81d20084026404995fe00840244051800e00bc5f7800502fe0ed2026cb2113161504375404996421e7c57f8b6d1312262c12e85b70fa22e8c01ac6c3054100765f3807117d90016074802f17de001c5f282b70092001428988dd00ce0afc02e81ad070a0072002c0491f1a3a9c0178bef1f9e2f9c0038be502fe00d46d08a611eb636341418e2b025619bc0c08bd70de6399c7388c1f0d1612c47ff85d71cfa121c7f08f2d112a08143d180cf1ebe1b8445b83bb05aa0b8c1c785a71fee239c3c2800517ca001c5f784eb00ae14a409e8f6b10dd00160ef800480932f9c5f68070806b2fb457f898913160b842c2403397ca3df44a18757136207f4058402f97ce00d43cf402b97ca0ac44bd81cb051d00864c68985063900765f2827d010a05c4108899b1711006e3878a568013096c31c40078036008410c8007003a235c5e284c517ca001c004801d00362f9c158817511ae211c2f586bb0fae1c340ee899d0e7900760038be7001200744238717004717ac134401d97ca006c003800906262f9c1668bef133e0cf4010850302ea0ac413e802f06c1002600d80210432235c0038bc5001213140048bed000e006c01180210f422f140748b2105fa0b2c36589a5044a262c10a84a10dea19fc500400997ca001c5e28bed17ce002400e80090042006c0038be717da0b344238bc517ca0ac40ba8bef0412235c2f5870d0df603a428a8215004e29844d2827d12f60d7403081d1038a0c7c12b88b4803b192c071400980421e8400d800717ce211c5e28be505622fb41668bef0046235c217800917ca140c5f38bed000e0b345f7842f00421e8400d8847178a0ac40ba802311ae137438a827d0dde00cc034806306a2057456481c30e6e07142304009874a0c2c00485eb0e1a1b0c390802b01d2054c10b805f0dea02fc33f811703e60a7c55e84a104d5006e5f38007003a006c46b8bbe8037007400d8be5000e2f9c5e2813a807f18bc403863f08a20b4434a861c803b235c00e8b2100462f9c01087a1000e2fb400d801d04a230e45f1803f067e0cf413a403f81d219fa00ec02117ce001c00d8be500462fb400e80a3007e26a406a830a807f2c7c3d08223044202bc5e2821e803b001c010801b07062f9c5f788d7108e1e8413f8223044202e402786f50039006e0038be700360134003802317da006c17e8be702662fbc21780210f4200fc59486db0f620d4c04b88fb09ba12641ff86c301e221e40f98048809b235c5df40499206133c5ee403f800e008c5f6801b17ce175c1418e7d07ae172c7968f1d0092013406a883d0dfa111c01f404d97ce001c423803880933f840118bed000e2f9c00d813317de121c7e782091f1a175c73e8f2d00421e8478e82830092035432d824d107a368470a86fd011e111c2fd866f030238a47ad8591179e1e9441c80928093001c5f3801b108e00e201fc66f03023d6c4634039978a23c200dc00717da2f9c01087a117ca00c400d85eb108e00e432f883b106620f43d68197033a235c4d48abf06a206ca01cc007178a2f9401087a117ce001c5f6803100362c7c10f8a5d13d100c65e288d70e1a00fc27b89a514be2c7c390805f047d006e5f28bed000e2f9c01087a100362c7c2f58bc511ae078c38685bf0e42210402f80bf0eb21abc3b58b6c803b045c46240178da62a7458b8a3f11f5001e5f38021002e086400e87a1007200845f38023002e2fb400e8029095600845f38023002e2fb400e80290f4214ec29e852d04422f9405c8bef11ae20142f5885313f61aec2df825b0c5216045a28b4716822bac408874f163a000445989250b7a03b45ee8355000e28a4132803105720a2a01cc5eb10a627ec35d86c917421384314873117ca0b8415e878d000221f427940298f42086405c8bef0a7614f4402822104461bd405180af152e2f9450986410d62086c66e8cb904e900760268bed0046172c7968ea71e3a0a0c01080171cce069422786ab17ce086413189c517ae2c6c35688d700a23f3c00e8e150bd6169416d8f2103461a9c02480210f42005c10c8bed0c7e2f9c403804d10a606ac3fc817904a21eb415e822f11ae088411185330a762d145a38b41005200e445c8b1715ee1bd40fc829680930d442c681b1122e3d6c7c68a29040a0e0c7af80cf14fa08343ff8aad0f0a3f8424a88e71fee2fb401188d70042005c0d883830bd6245c5148a7d0ffe169416d81a31eb63d7c7c68be70432175c73e8e670442088c75380490dea2e02024cfff09561f2c71588b10b223f4c7b58f6f068500e65f288ab06ed00a65f6863f020600745f388530bd6285451782ff02960124091401d80520d4400e8038808b2f0c022807e8073005c1c18023004200a40268bed0442088c29d80370956008c0108017044608845f6804d00520e0c29d803700a20d44074801717ca147c010853b0a92235c02b803903b2070c5148464806f235c26e86f509a62a5c0ee8be300a500a601087a117ce005c10c8bed0052201c1b3876d006d014e5f280ae805301340288bed02060cec08d859500a63ffc01185cb1e5a3a9c78e8d8d0506008400b8e67034a113c3558be70432098c4e28bd716361ab47ad8839040a15245f6863f100e18bc7e788d70bae39f43d0853b0f5a) (ReplayFast.packedGroup 6 0x308431589cf0c8a29044d282350e3e20fc19787d9078d00165f3800517da007c5e2884711e2197c4d28120803f001c5f280050f4e2fb41668bef02fe00c2002cbe7000e00b400280e90046214c5f684ab09b600842f58a6b006a101a009c01303e6006a002c79f000a331c5f68ad3000e3f845f68ea7000a007c011802d1c2a3634715859117ca05fc7ff8bc31f1a00cc7ad8e670b4a39c47b582830cde01cc5eb86810d0612c479685d7007e1aec021810b02360cec0898c27160e17cc303858b1b4204e2021c023007e1aec36180071fc22fb47538005003e00b42438e151c5616445f2817f1ffe2f0c0198fcf1eb6399c2d28e71050619bc0398bd70d021a0c2588bbb1762214c021854f054201342f980471c7901367b58f5b1f9e3e340bf8fff090e225422b861307de0d64437838501822b4439640438b2a3a9c6c68283004638542d2866f1cce01cc5eb8e71000a2f0c7c6859110a6007c7968fe1035631cc4ad85f31b42309c1bf88b7052500fe2eb80071fc22fb47538005003e008c0168e151b1a38ac2c88be502fe3ffc5e18f8d00663d6c73385a51ce23dac141866f00e62f5c340868309622eec5d88f2d008600fc097810b02360cec0898da1184e2c1c0f585f2807f214c39885e90f1a1e443cb803f0425010e0038fe117da3a9c002801f004600b42438e151c5616445f2817f1ffe2f0c7c680331f9e3d6c73385a51ce20fe47b582830cde01cc5eb86810d0612c402182b701d2214c1cf81ed0259011e71f897718e61e5c01f40439e5a39f460f85d7112a115c0bd8613116e21bc16a8f7b1efa2f341e689eb0c0900ce3cf8023013a2fb2016c79f17da008c04e8bee8047008c00f800517da001c5e18033005a2cc410a88bd005f2c841fc8b010bfa011c46b815d12aa0872016c033090e3634141802d00ca19bc5f6801f01d200145e18f8d00463cb47538fe1000e39f44e286f3005e29bc2eb8bd71f9e3d6c34184b11cce3dac7388c1f112a08140218b3707f213ac0748fff00de0cac21780c314d6076c26984ff0fe1010e309817b10de22dc082823305a900ce0168bed003e0014003802301d22fbc0178bc3166222f45bd83f917022634535402f96f62c843cf879b14d609444c68989131607cc1fc8a7d140609742fb873f127e321c45689c30c5a2fca016c0e9000a2f0c0038b67005a32240f3402d97da007c3cf802d004500965bd80e9000e2c843cd8a6b03e6008438c88ef15cd008e5f68a6f17ca0a0c715812b0cde3a9c0028e670d02007c0398bd70d060adc5f680e905160a6c73881db000e2d9c5e18f8d00ae3f847ad81e7096232247b58c1f112a0814011848709d605fc1778fff004a2f940038bed003e3f8400280e903b60adc145829b16ce2f0c0f38c891d4e36341418e2b025619bc733807317ae3d6c7388c1f112a1a0434184b1040a008c0bf8fff05de13ac2eb8e7d07f23dac3cf885312ae3e346638f2d0172006c027898d14fa16e45018415083a124401584f3022236846d985a3104e0b5479188b71e623d7c146820d1ede05ac3c2803301fd00967e7801d004a02442dc886f082a107450f875710ea32ba015cc950382152c23583b900b21cb2011cbc307f23dac0748cc717ca0adc02b8bef1f9a006c4c6806f14fa16e45018415083a127c048886f006605ac09e401f800a2f0c0038321031d00765f7898d070a0c7c535872d0a9e206200dc79f19ad00165f3800517da29ba009c85300350016009800514c20b2a002c013000a00bc5f6801d14ba1c0c5f388531642001c5f782ef01d20fe446b84ab0136008c19584db0a8a19fc5808bf717c6086c072822f0c5e1ea4063401d8596004a00ccbe517de03a4003832d00c2006427984df08c6021c00f401397da00bc5f78be7000a00ac57f81b51c56001c3cf871b14c201340ef8e1514ba29ac00e8f8d1b1a0a0c5f2812b0cde0f1417780e907f23d6c75388531b4205342e68bd7061e1a0c25880510702010c1c0802f17ce214c7968e150bae1e7c5f7800702fe00142438fcf1eb63a9c7f08d8d06b22b4418f836102aa05cc73386c3073e0b8431489fb0b1604e458388950025010e1508469011a1b0c1cf873105c219041e380430716232c05483b700ea28dc0594051805e2f9c5f6802b15fe2fbc003879f0e36298453582ef07f20d5403b83c104b601443208053000e00741f740538716000c4fd8993078d01460178be700562bfc5f78005000e1e7c38d8a61009a297c52e810f0a820b84028404397ca082c02140518bbe0142026cbe517de0bbc1fc84eb00ae2d9c307831f08c900ae026802f17ce214c5f7801d1f1a263400380e9035a29845f6898b13120b846d0802b1c56077c7338f5b1b1a0a0c5f2812b0cde38540a685cd078a3a9c5eb830f0d0612c479685d702fe121c7e78fe113222e843618053131a0fba029c5c3092e162c09c8b07112a004a028cbe5005e2f9c4298bef000e00140ba82ef07f201dc52384df002a1454440402b931a2f940178bef000e05fc00282ef07f22fb4275805708ca152c2a6802b03ba0ec2015cbe501d200ac4bd88bd192a2c92026c007005e2fbc5f6898b13122f940bf82e10b0900765f3807117d90016028802f17ce2fb43cf800504a22fbc07480070092297c0268053000a0074074841b03760ed2029c3b514d6)) (q (ReplayFast.packedGroup 6 0x12b400a402797da1e7c0078be50e062c8422d80dd0cfe009c01b802b17da003c5f280dd0cfe2c84381845b0f3e02b401882b30066280431f8807045e2fbc2178183078e22ec0c486390d8600f45f68070807b205c1c08bdf01ce137c1ff84b7075900de47788e915ba2b5c2134027930a009a01ac653145e2a0a019c76d108a0a2a018c0ad01ba1e7c018800f17ca2c8406e82cd0a8a1bd433f881a80630b343608b610db900865f68b210706235c53e8c4f004100be46b83e30af62fba016c8670cca1c82015c251020100a606e82b30166036c025400381ba151405686f50005009e4c68816804b22e4594880b001b07cc0c1400381ba012c40b8a9f001a26341c0865317da0b0408f8069075201042a28002804322b448840178eda2eaa008c31b002100260078be5002e00243264017801e2f940ad82a901a20c6a009cbe510ca1302008c7e3051100260078be5100e18fc128827b1025001e4708a15040100163f38c7a800703ec06c400197da00140008be7000e000c1958a53001203a4010879f16d2001c00184db000210bc23984d280132f9c0028bef16f62fb40018001000e09bc19583f914d626345c04005800e04a400380030022001419580070006186a002cbed17ce004c000801117ca00145f682ff000222e400382ef0006136c0c689a3001229a43cd842a8027000c324800680232fb40088bef05e22f9a008c0070c92000e5f38bed0022000c009871d0e3e260c5e58663035d004e001801117960004475889a802300445f680030002294c3d38bc503ee100c5e288d710bd00465f680030002001c074801117ca0fe41c182c70fa616e446d8653162e22e40a7893f0ffe017c3cc801307c62fbc529892316f62f14065826c80271da43d681f9042624a40e786410026033406f847e802700040c68a950db207ca008c001000e000c07482c711b61c5c5e2889a8007000458b800300022fb417f84a511e6004452a8bc315d500460018bed05fe000425288f305c20982004cbef0db62c643df88fa800b28bc4ec400397da000c018800701d20fe40028be5001229f433f8387070a0cb44cd80550476029c03e834d0b7500265f68031000600145f282b70002001c1fc8bf711722c5c52984a500262fbc167879f01d200241c3834500aa096430c83a90a9e1504145893f030601a423e859d13f6046430b861104b6107404f84e309ce23dc28c852a80132fb40188001000e0fe445c8b1701d20fac2bb80091312262c17084b880131e7c00383f900aa07e401689b8800b000400383f917ee22e452984a500262fbc07489a3009212640028a7d0cfe0e1c1c288db065a0154263872d08d1001600084a511722c5c4298005070e09642a08029030500165d88bbb0002294c45c89a3162e1e7c00383f907ce0fac5018b39112e053c40e85f703e601540fc89b903420022001c00717da00c400884eb05de000452980e907f2000c53e867f070e0cb400d801c800700045f6800707f22fdc45c8b170062004401384eb05de29bc074801700022fb400383f917ee22e458b8031002213ac177879f14a603a400186db1346094424c802507aa00bc4cd88db065a225c11287ff029e17dc0e7821315121ac4002898900b2171c02a401797ca0adc5b3828705560a2c01583f911b623a4477857716020e1c1168016805724fc034803517ca03a415b800716ce00041fc802709d60bbc5298a6f00360e1c01984f307d62d2c0154035803a000458b88b9127e01a40038be516ce13ac1f58415083a2f9427984910055005e12c820e80231e7c0008a5301d2001c1fc8bef0b1e006c5bd8bbb17620e1c5fb8b8107d6280c32987ff162e22e400b8897029e01a440e802517ca0adc429801109e610ec109857d03fe23ec30f892912b20ea43f68bfd09da1a7c31b40258002294c012403181d22fb400383f907062f0409483eb11b600c44298001162e194c45c814f0ffe1e7c5dd8b5917622d040fc881d0d76160200fc0cf003d00c60008b1714a62baa014c7030549000e5f88001000e000c5988c890f42085445e821b007a00bc5f7401f90de1b843c2801f11ce00a4362400d801a035a014cff701f9007e7ff83ba803303045f74011809e2f9a002c8671889000e00881e6800300140038129000a001c000864909560014000800717ce00c45f2895717ca001c0028bc1064e0e0c196864907f2236c5f68031059e000c5f784310bfe214c074879f178a061c00f87b3073a0f8412d89fb00322fbc5af8b470dda16d42b8401980320504135401997ca0adc5f784310a921bb45758b35071602340ee8a7308ee016c5498a9b09d9000e52486f712ae02545f2400197da026c5f3800310a62fb43cf8045000a2f0c1c1800705e22fbc1fc839d04b603a421882ef07c21ecc4c287b5145e0bfc4758be5056e049400c8001145e0bfc4c2879f11d62f0c331870d12da078c4208a07091e017c50588fd194d00061438275188e27ec00088bb05c232ec0c187f3091e279c58e81150d99000e0028bed130a2f9c3cf87b505e22fbc1c18045000e0fe44e9843105de1ecc51788eb09d6034c220800300662c841c68251006a088c0448029006d00d6622881f0f0e084a019c05717c900c6110822313362f02016c25b13f5008e42389a511e1007e5f3879f16fa2ac431a8847178a) (ReplayFast.packedGroup 5 0x2f9c000800301ba001c0028c0f001e2f941c6400397da03740038005181e0bc45f7800311ba247c1644005800a002c0078be5001230e2005c003000a003c5f288050d9e2f6a002cbed001e001c06e8be5080200145e2802313310016001800914de037400384010f3e1ca45bd800f17ca0ff42a78f5b1c52175c73e800b05323a9c0388f8d0fa60b5c18d800d00fa02047338267138a2f5c18780111e3a0c5c002843d0c82298c0a440059ed63a9c7e78bef1fc202dc2438019000a0eac58387cf1b421d22008cb7b12122fba006c3fd0fa60e14546400980122fbc003800311ba247c0db400980060b345474007800e0e0c0078be50012001c001800d18722c22006cbed001e2f9400480071642000c14c83fd14fa300c3cc8a0104a100260078be51642235c27a800701ba000c61b80090532003c5f2831b160a1e7c5908bed00222a5c3d68a00801303745fa8007801e2f9400388d7177e000c003800f17ca03544238038800f1e7c001829901ba003c5f280070636012c389871911ae2fb407987c703e61e1c109807b115a1d543db825d04d6222c310400791ae003c5f28b2109ea00341fe8bed000e2fbc46b800f17ca1e7c590800301ba2a3c26e82510f0e00245f183510bee24c433f8035047a0cfc4c6801d063e0e9c492822d123a083c33d8a0e801b000c06e82bd1191001e46b879f000603740078be50f362924003801b04a223244c681f314fa1a8a004c8d717ca2c84293807a800f12bc547400598f2007a001c003001e01b45f24003801e2f942558003000a0cdc1fe8a64800b000c19b83fd0aa6000c5f680dd08021e7c3948b7b17de2374002800f17ca0ca45e18a5d14be00b40148251000d001606e879f08021ca45bd8bef02cd000e001800517da003c5f28b2107fa0e0c46b8a7d17da22e449f85f708120032001c00517da22e40078be516421c0c06e826f0812294c36d89a300260054485867710f600945d88bbb145a10fc0018008802b2fb446d88ef0a8219fc01d400597da003c5f287031642116c00280dd07fa0e0c53e8015002e2fb43cf8021048500565f68b21002a28043cf8250802b08644c38014802f2c84381802e802b110c59087030706235c1f18a4317de153c52486c104722294338815911b100160078be509562fb41fe800f17ca1c0c590845b0f3e009c00a833f067a13245f6879f001e2f943818b2108b603741b08987015a06e405986f517be2f141b98039045a1b0c1658739080e29743bc87750bc604fc00b81e503e618e42de8641078e075c002401584a2206c5168a3314fa2634535891316ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4818000000a000008020006000000004000080086000000810040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4818000000a000008020006000000004000080086000000810040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4818000000a000008020006000000004000080086000000810040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 59, 85, 86, 91, 103, 122, 157, 158, 173, 183, 205, 207, 235, 236, 243, 246] 0x4818000000a000008020006000000004000080086000000810040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
