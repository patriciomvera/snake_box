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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9167f784991fe109063a487570e6908fe819854f206908e64a48c75128d08de491892b122d08d648a8cab122508ce8218111208908c605980b50e6108964c58224845f2eec5ec422d8f6e1ed407b422b8cba1a1a04cc09901ed08a65f68a2f13a507f650a81fc844f1c0c5764225931203da10ec85317cd086e05680b901f9084e4a7895117f9083e5148a1507d108363998c8d0e61081e05781d501fa0364489420188ca313423341fd94520e0c1f341fb81b203f20fccbed139907de4a08cab127d07d64c887b70cba18820f9c703164207c646b8ae483df190c5f641ed90921c340f241e9912224520f2c5eb0e65078e07e81d5115a251a021cbef08c211a4021849501f5032e4e580cb13a1078608187a90d6a1ab20efc1030d6a1c2435641db97662ddc5e841d99286329c4a341d796fa2e041dc41d592a6253407e41d391e22c5c49f41d18bd2254c48c41cf97da27420e5c9db039507361c6838f01e9072e4ef80fc8393049409380fa838f25c44ba80f6838b0e141c080f483870cac0b441c187160e2407a41bfa0ca41d20b1c1631dd106f60b18ee68373058c77241b382c63b8a089c1131c0906ae0898e02834f044c70041a1822637fa0cec1131bf904ee09d8df6832b04ec6fa4193827637ca0c8c13b1be1063e09d8dee827f04fc6ea418d827e374a0c5c13f1ba1062609f8dce830f04fc6e64185801637120c1c1491ae506060a48d7082ff05246b7417d829235b20bdc0711a99050e0a18d3c82f3050c69d4145828a34ba0a5c1451a5904de68f814b026e34420bbc14b1a1905ce5ef88a282e32f7c362416f97c20bfa0b6cb7d0c6a1f4a0b4c3f907cd059e5f2877118ea1dba0b2c7730d761ce20b1cedf00023b820b0cdd70d8637620afc803100a201c40480fd12d225ac5fe41598232008408f41558122022a0a9ca5d14be03da0a8cbc315c1053e39c8c6f0e6d051e6a28d47028318dc5f3413f9b92040c6e5413b9bd637b4098c6dd17ca05e2097cdd7185a3762090ce09022f06c43828be4822737e40838dfa80e736d46d98c291b19002e0058da11b61002e0a78073029235d409e8d67028e354c0a18d430226048409781310276045c005907320e2334a005c00b19c1045e08b8cee827704fc67c41318276341a097c1311a2d04860908d268227050469a4073829204f40388143028a36246c58d771af235cc6b18d651aaa353c69e8d2f022604dc0978d0f1a22342c67f807319f9044e68f81131a31053e0a4813d00e236746cf8d8d029a36146b98d651a9a351460b8d46829b36346bb8c211af1052e0a58cfb01fe33f20a5c12f19fd05266b481051ad504f603881471aa101c60a4814b027a04dc0978d211a46346c6878d111a1633fc0388cfc829705146984149828634fa0a3c147028a05046994147828635020a2cd29000634aa0a1cd37020234e20a0c121027a3492090c13102423452098c13b0262341209dc13f027633da09fc13f028241c48378cd08283002c66f413f822e33b209ec121026e344a090c1310242340a098c13b026233d209dc13b027a41bc8368cce827b002c66e413b822e33aa09bc121025e3402090c131024233ca098c131026e41b48358ccc826f002c66d4131822e33a2097c12119e204bc098906920ce3322098c00b19ad04be08b8ce482430484097906b20d2332a097c00b19b10486673811797c2338a005cbdd19a900260048c6d001504560048c6b001504460048c690015043e0048c67001504260048c5d0015001e0048c49001500160028c0d000d041e0028c0b000d04160028c09000d000e0028c07000d00060008c050005040e0008c03000504060008c01000503fe0008bff000503f65f18bdf17f103ee5f08bdd17ed03de5ef8be317e903d65ee8be117e503ce5eb800a81e32f4c00540ef975a002a073ca3900150396466800681c3232c00340df9192001a06cc8c7000d033e46280068197230400340c9917e001a063c8bd000d03164438002818721fc00140c190ea002a05fc6f9000d02f637a800681771bcc00340b98de2001a05bc6ef000d02d6374800681671b9c00340b18cae001a057c655000d02b632980068153194400340a38c9e001a050c64d000d027e3258006813b191c003409b8c8a001a04cc61d0005025e30680068127182c00340898c12001a043c607000d021630280068107180400340818bfe001a03fc5fb000d01ee2ea800280f3174c00140778ba2000a03ac5cf000501ce2e5800280e31724001406f800e171c002406d800e1714002406b800e170c0024065800e17040024063800e16f4002405f800616ec000405d800616e40004059800616dc0004057800616d40004055800616cc0004053800616c40004051884a0022027c31b00090136187800480970b64000404985aa0002023c2d3000101160c880048087063400240418316001201fc189000900f60a680008077052c0004039828e000201bc0c7000900d60618004806702fc0024031817a0012017c0b9000900b6044800080570214000402981020002013c07f0001009603b8004804701b4002402180d6001200fc03700010076002802b000d006e0028027000d00660028025000d005e0028021000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x400416941bd9f4e06f20dccfa5037104267d1810905b63eba084c1091f75069e77a81a686033bdc0d341a19de606820c9cef103250646777819082c73b040b141899d7e06220becebd02f905e675d817885cb39ac171ce5705c339040cece2d031f048470b41879b72052a090c2df024206740c78ddb1b6e061a090c1211c150b7e6d182d99af6363a0a3cd0b028d06fe6848146830706fc0c182d920b5060e0c19062837f06fc16f82d920b10b7e0c1906084c7098c80e900d2025098e131902685af0b5c80d900d20210b5e131902485a70b4c80c900d201d0b4e1319022837b06f416d8fb2837b04247df41b983720b6c7d841b982123ef20d9c1b305b63eb20d9c1091f71069e0d381b305ae3c0a0d9c2e11e1d069e16f8f1a834306840d382d71e01069e1708f0c83430b7c78c41938326068416b8efe83430b84785419385be3c5a0c8c19103260b5c77e419385c23c220c8c2df1e29058e0b1819106023b320c8c2e31db506260de818906023b2a0c4c2e31dad05f60dc817d06023b220bec2e31da905e60d9817906023b1a0bcc2e31da505de0bb81a7028a37840c941778242383a0a5c14b034206440c48ddc82970484706414782fa0b4c0a38179029605dc1724391946a2fb213ec1ef0c7e09f21c4cb7b17de2e04177846886fb107c4fb83ea8507040406680ab011506165bd8184845f2fbc24b82828013002411741f5820207d2011c0250046048a1bcc68918f21a3a1bacc3905190dce5f387d118f61f3a065c0cb17d908061008bee86e31dac5f2436f8f9a2f9a1b6c7cb17cd0dae3e88be6800f001c43e43698eda2f921b3c76f17c90d960008888822304445d74363822a16a21b0c1050cb10d7e4e68bec86bb27545f642dd80020b721adc46117dd0d6608386fa86ab0404045435388d22fba1a8c45f17dd0cee2328bee866b118c5f7433188ce2fba087c10f0a4107ae0f58be480fb000c03e432f82061ab2167c007059d0ca653b8bee864b29e45f74323822a2f4218fc9d117d90c764e58bec863700245ec43198f922f9a18bc1010c410c5600485ae8317126c2508bfa82ff1c0c39b4145831605fc6de80731b7e36846d28d91028a35dc0758d7882ff36840bf43139ef609d47be431197ce18d45be86c30f91080e10181ea861f38f43bd8e3e85cb0b9468e417f82fe36a211fc23f20710c3611f9036828f051c6a442d385a63562185cbe7100e1f32184c50f09f22fea178ce9310163a520b9cbe7100a1aec3e840c397de0bc406180c702e50c1e7bd89e11ef90c1600280fa86033b1415e8ec285ff3a7c7498e9518890bf679e89551e7d0bee17783b885e72fbc10041d9928e076424588bb17d90b260ea82c901f90b9e5bb8b7317f906165f78b8105de11820c0c3eb18a20f920bdcb2105222b820a6cbef05d61254232414997de0bbc2a48460827f1c2438780f6827b088c11080f482771c7438f80f6825f03fc2eb41138e321c4c07b410d91ae2472038cbe70fa232143e6400b825e0b9c089813b028637a409f818102f6002c038813d029237146e3814d021a35e46da86691a8d04366a68d65030a35dc6d9810d1aa906166b98d5f1ae2361c6cc8da11b5905ee0bd8d81030a01cc6ca4181830a01cc0c08d991b5e002c6e342e78242384a097ce271c4a0b9c0978e1485cf050c6f28195035606360908e1082870634173817f1b5e050c0c08d9a85cf370c0bf8da11b5105fe0a18d971b2a05340a2c1371af9050e09b817b1b0504de0bf82e705e6050c0a282e5026d0bce0a38d4a85cf0b4c6ad42e59a3201a468d42e39d9e001c76842e19e0a001478342df9e22236c78942db9f52107c7d5423f847e40d414a9032847f08fc5f742d9a0aa045482b4183a0ba002482f418182f6361c0c182d3027a358a0bdc18105b2051c0bd42d985a6357a16bcbed1df222ec77d42d597ce2dec36087c885a735540f78d5685a336cc6da869d0d2e03f2166c0fd020a03ea165cb7b0f3e2db2164c89712390b1e403880503a90b06000832705810b0e5868ae685830b9c16e42b997ce1b045f38b7b10ae1f3a15acae9195e2b8a158c7cf17cd0abe36087ce8557235c57342a991d623c41f3428197ca1dac140809701f90a9e3e38be685032f9414080b50ed50a965718c9115d50a8e5298b648543292c52680f6852b2e245f3429381d2106c1f4429191d223bc07b40698bf201a45f2428f892a125c07d428b92ce25b407e42898a9210dc29f428794e22fba142c54f05e229ac231428382b60802140c76717c909fe2478c31091109f609180fd000a072213cc7930f1e2ff213bc7910f2e2ff213ac9f113d603f2139c8df14ba2b8a138caa1154e2ff2137c22516c909b64e78bec84d7295c52a80f684d3390c72c420791722ca40fb40a98152081c34240ad815a028c34242138426245a133c2b70245099611882510ff9098e80f810f204109861f48c5907c9097e3818ae684bb3d5c7b3425b8e062c8446b824a82133ed40848fb684af40fc12b4259856e0472119c2332091095e119904684a7212412941fb85e207ea12ac92d124e245a129c70d016d07ee4508bee816f1cd405b8732815302a40fd4251817a02e439841fb83f603f2127ca29142a0f9a0fdc1fb01c2244a126c3bd189a0efa0fdc0a903f5092e5738cc715c9091e3ba877917f9) (ReplayFast.packedGroup 6 0x13b411d851508be2dec0eb81ad17de025407a828f08b504c64a9846517ca086422f84d281cf02cc4a98bed01ce11945f24125842a085c07a40ef928632944a240e78166039c5f680b30006037411082230a5a14cc0778be7029e0ff41f3823d162e13840b581d103f60f041dc8483012a0d7407d88bb08b1039e5f38bed08be254c00180dd16fa0a545bd8b7717de113c1fe839109a62c3458e851501ce2fb422f8953000601fc04085f300d224cc1ae831d03de19041338153024a2d941478acb123207ec142848302ba056c39b40e7928e22cc0cb85e903a2245c0fd80e703ae190404a813f051e076414281310d861ff43e0808488d317a4231423d92a6250c03f819703a207ec234414f92a6119a05acbe7100a1332059c0dd047a02cc12180b30a66117c249819703622f9c40286bb0ffa02d40a7449389262f9a11ecbe5047a085410b83fd07ce0cf412d423d97ca2c8411e8be689e73d6c7af44f180b607aa23ecfe1048a0f747f38ff708f9137e77581fb1dd912962528bec89272fb45be829516f62fbc22783fd0722032c31f80fd115a0d7413a83bd078206a40d6802908af0ba407a40b18c7e0c7c05887fa847b11142678391089d02ce06e849308ae0374059823d042a085c1fe83e708be137c58b84d289bf06b426980f50a2a137a059c45708be0e4406e84f117ce20143fe80b50166065c0d8814e89e32f9c5f680cb16f6133c31f8bef162e078c03482b70a2a09f40b584970919124e1f583fc88f7124c23d44ef86ba027c18e44ed962e05d4270c515090a012407a801e89bf012424244d9853a0a5c5fd44d786ba0c7c26ac8ad0c7e03f2269c1af036207c459e8ae688bf2dac6638b6888af08645f384d3089e2fb410c8be701ba0e440658641032e0ff41f3845f100a1aec3fe86cb016a115a269cbe5088a2c842678391089d133e5f680cb0c7e12aa25dc803097510e64028438899b2f9c14f86bb0561131e19780f6898b02ec15844c181ee1ac419744bf856e046225dc80917f912e67b98f84811b02341aa44b7892210545fd44b581ba10041f3832d064e04f2077c391089d039e18f87fb01ce03bc4018bfc88d3000c4a1808108d21b043618bef0a9212ce1dc8335012a0a3a258cbed115a0d740708948894b12940e5831e8957075407e88ad129112965f6863f08a512861fe83e6893f226448c40858e66021439c449b827e2b8a0bfc17f0913320439a448791722c5c4a4448387720f0404a8481879a03ea23fd0150a2a405a23ec39305b608cc1ca818d04ae06aa23dc49117f511e640380fc88e70ce4199813c88e30fac62983e688db1bf438080f688d31cdc08b446588c2329423244678bd2118a232c5f516422512231c917193e2462230c5f51642250a22bc01f022e115a22fc63f03aa03f40f188ad00d2252411c8b1717ca0adc28a827d02d607ac00f8045027a116e024848a88b3013c13f40cb8196201c3fd410d83aa03f444c810c88af04f439b80010bc603da22ac8070c7e1fea229cbed039603f4456835c810f179c48b8087012631dc34644518c520c5a227c0dd07fa0faa226cc370519112e2f489170893025c39a44478bba04ba222c6cf100a1ff2220c6bb06e62012065c0cb0ff6201407e443d8bd6245206dc8490859021e04980870d11028e18c80a30561035e06b80db01e910ee4228429107d10e636987fc86372c7418d443794ba054c09d812e885b1bfc41f442b8bc204ba140c93f1286032414044298e161c1c07b44278bc604ba212c435086603d2211c71716422b82192cbef064a0ca444c86bf01f9108619480df050d107e35f836c88332114386883e882f0a542a48b6a88270ba416e440f8e1a0ad2204c441080f152429f42fb852a2dec5f781c507f20bea14ac2950a9e2fba202c70d05690cf619e833f01e9100e5278a5101ed0ffe52781db91660d9208aca13022a21540ed43f59fa23f8a0d9cfc51f4206ca1f4cf7f1f1d0f8e7ae8f70873b3d747b6437f9e823d421bdcf1f1e5d064678f8f3282f305e40c843039d2e3aa20c7c18f1d050b967368e8285c739b47444187830e3962170ce191c69035606a8e2e85bf3864717419d831e0b94742418f831e0b8c737418f830e0b8472d418782aa0674722415581aa063c7184121820200440e0815481ab061c0908e1a8117040406a8091042e022a166c37f12b625841bd82cc85b321c436342638b4a0c0a09bc1370739052e09b8da502960b7c6dd4187826e061c16c8da6847f098c11f439984c60e621c9c39307310f867f58ffc87bf3fb47fd43dd9fd63fea1edcfcb1fb90f667e58fda87af3e640de43d59ef23e2a1e7cf771f150f2e7bc8f8887933ddc7c443c79eae3da21e2cf391e910efe79d8f48876f3cec7a543b5834e3ca2180c3011e51058e759816287673ad40b143b19d223a8a1d7ce8f1d450eb67488ea48743398c73c400b801639421cfc00b1c9d0e766d28186826f0e7409b8d7e873b35ec6c94183a09a060a0d5d04b030506568269050831b412c8284143828638e20bbc1431c6d002e0a1800b1c7505160bb8e1c82870e740c681ab032a05140a18de6873b05dc711439b82ee387a0c1d04f030508ce8208232847f40c411f4399a05e08fa186d02d06190e56815830c84c740241314393a00e098a16bd00505ad0b6e80182d685a7))) (q (q (ReplayFast.packedGroup 6 0x68c07a42a7992a0a9a2a5ce7d05e23a1c74d450b8bd6142a2a3cbe710a605ca18bc983130e03da0c5c9870c820c5a095c1290256062c0e442ff9d420bfc73e8e868a8b17dc38085df025d03165be80c48a8714947eb453985da124a08dc1191836046a29bc1ef063914d63d98b7089270f0460a83ba818b0314177849317dd031620683c081332384113402f823a00bc08c407b80f6031404c453185fa3d0a297c3fd070e11c2295cb7b03ae0bbc5f74529825204ac5fd45018d821cca23ec1c509410f5e50e8a2717f90ed60fd850306c90e6e589895101dd0b4e28083d6836711f428081b2837f06fc16941098a0204220b0c161073505e626f81788327137c0c941a189be06820c7c4df076905de0b08176828b05840a2414382c2050a0a3c161028e063a0cec161028e067206ac14702c203520aac161028e0552039c161028e01ca1d0c00b07410e4e0df8392847f06fc11f4399837e0e6216bc1bf05ad0b6e0df82da87b711f41ed43d988fa0f620dcc501037106f62808f9b0379149e23e8fc68a4b11f47e445218cb6197c07b4323944e0c8a28fc65b0cbe054a28ec4bd0495146e0d481ad01e914665f780fb051e0bac19a4517836a06dc07a4071900e01c2166cf3d059a3cfa28ac327065a03d2288c63f04d9143e36d87fc88472f14211450d87fa0932285c8530e65061e0a3816102aa09a40c3830f1c5514265178a068a0f1e4471e450582762b82281c8d311b203da27fc7a117cd11fe46b8ae6873f0e445178260801705841cf847f1c52032c27f800a88ff05dc00540cb8196385223ecfc114c23f0a0b0c16117cd06fe80b847f08f9051e0a385ed037d14067cf8a291f3913fe0a2814289eb0a7c101831889db037425044e18a2a140c57244d3835e06c457144b381c203241af417f8eee1c0c0bf449f81ee09ac36c81de89132f0c5248b7088d3261422f441f88d231dc20f447d96422f9220fcbe7100a107a234cbe7100a1afc158446795be2b645b243d591722a521b3c6c104190d0e2f5813f016d098e1748262819f245c067891486832f940d643018e06059213ec0f702261b2424440b9863202e41b7426385f20b72027c04f07a603ea0ffc80b026d07660ea849f01f9059e5f287730d9e059a0b7c1d501fa226448e413192a611a2026c55f0a7d011e055808a807b03741fe83eb07ce11c4259827d026200f41808be7052e0a741c881a9035e007c1b38b170a2a05d41ea829516fa01342b1816f008e01241e081ff091505be07a808b012207bc126831d00a224cc490847b03b101365be8b170a2a2fb42708485091a004c04888bb009a05bc17d826306860d021eac46708be101a1b3c117035e092a180cbe509a2096a01ec0dd07fa11c41f58391007a2f943818b2117ca02c41b384ec847b1dcc07e409f863a12c41ae809f01f907fe028847a807b09f45f382f11cfa0a640b08e151cce0a7c75c84b301ba0ff42388f2d07ce3e740ff8fc11caa3e34753803d09a62c8458b8e2b047a397c73a8e8b1d3e3abc0c48301065a0c9c17781d7012203d40d4430196fa3d6c5bd8fcf207a3dac7538e7d1caa05840a2814300160e8417883af02c63d3c78e82fd09be0c041e281a104ba3c9479a8f451eaa3d8c7b983d507ae0f6423f81451c6635dc7538da1035e01cc7ff82df022e39242418e5d205239c423e8e871fae3a6c7e48eab037205f47ca81931f0e3c847b78f3109ea3d7a27ec32d064e049227dc53304fd09f606e83fd08e20fac0988375051a2f9438182b317ca2c841c88be504fa02c427644f99fca3fca27bce3d041638fa27acf431ea5133e1878e2b05bd130627384b78a9a0d8a0a5cf5f1ede3e0209bcbe706da32041b74073826e01cc0a544b397de2924259829f0532080c5f38b7b0572028c2108329017e03f40428116896703745f78131051a0acc01e849396f62f9a13ec2b306cd08f6715817717ca392c72680cb1c6638540a242038d822f9a0ffc1bf0bde051a0b6ce3d0f1a38fa0a7c6bb10a605b2073cfef15663fc2065ce3d03fe38fa01ec0dd07fa11c41f583e7007a0e445f680b101ba032c05a837517ca2c84381836701ce0dd2065c4c117ca06c406e8be506ea02d414c829f08be032c06e8375016a0a645f38297053a0a7c22f8391094a053c0428349069a1b0c360835b06762fbc2a0841d096d032e24985490a7e156c2aa80cb05de0cb419383b9012203d40d440cb8a920a645f3829f17ca0e4411e85150196000c04281d10d861b040fd84b281972f9c5f28bed07220374065863f03c6105415b806909b209f40b58202847b08f426744ed850212c42fa80fc899b11ec1a944c19642119425540b197da02c2232c95308c9124e5f38bef14920ae436088070842021407e40e781ce2f9a244c1530981119e2af845e889317a4224846689072d145a08ae288b7122439b4459831a06aa208ce691ce10d9e5f286cf0ffa02f41b3433992a6119a11dca5d0475002658e8008850b2f9c35d884d056108ee448836482bb14545f2415b855a0aec23d4131807a037423883fc81cf0a7c14c816481670ce419980f4807b03740598401096a0f9c196832717ce100422f8b7d052a2dec5f782ef077200a407a803c81672fb405980e717ce085c10a821912a6000c06e846517ca17a40e8891703f610441f38131162e) (ReplayFast.packedGroup 6 0xfe41f64323976221641914621829a03ea22cc23308b10c366da81391b65095e11f81bf04660c340ca82570305054652981508c3b18745f7461f832e2f9230ec35318560cd22f6c2bf0231052e0a581088b9f069c7f344478f36111a2cccf3d1e7e16642e745318a6217b230dcf310c29186675781888c2f391c2ee46159e8617b22f8ca210be1184e1348e728c2309a4172445988b2183e0df860d861a095a305c00505a105f6755817c8bf328fc15545f183aa17e22b3c5e7122d0dc61b88be4888f1b642b3437f8be2111a1bdc37b06fd18263cd879d01ed181e749880b1d2918162ca80848c07235c576432f8daa0cba05bc5eb016d0c661a9833b052a0c62288cbed13be1442300c6c1054d17fe3bb85e50e69035671480d517c917ee1b080fc8b3f1c4c36a859e81ab03542fd41db912a076a2feca21113a2452262c23f061a13122fdc30f04d117e623185e70591041608280fc8bdf1e7c22f45b591c21c642da457b945e15ea2e7c95b01f916fe40388050976256407e44c58466095c22c4395872a095a0c3c5cf0b7e061a1bfc4c506fd0f1e26283c684bb131412e41478b7e173c0a3419d8b7e173c0ce40d58b7e03520aac5bf02a901ce2df807284d3173c13443a18b9e0e82005c5cf0016398c73d4233a07a08ca12bd03d04ad17b62628f528bc7173c72f45dd8b9e39722ecc4c51ea9175e0ea80ee8bab0f9c1f7cc2507dd174e20d80e907c911e640284788633165418c45d194922b8a152c8e105490fa61f48f2c898b3d341c38f4e85ff3a3417f421b8c5e086c3458c710d1d02fe05f84c484370c6410d836e8b9f394c27f8e548b8701542fb85c2804b009407d45cd83020f9c238839111b608e22e5c5431fcd0c0e47388ed01ed001e427800682f30c0c0bc45c997de0bbc2a483528a8b1984476854486a30bbc1a845c7856603a422645c581ee0c5c1b245c3852203ba2e0ca1514520fba2dcc5b90b7f35dc0758d788b7b0bec79a45bb91be239407b45b99b4201ca2dac5f70b6916de5f780fb05da010a2dac661085516ce0be8e9b1d5516c60848fd28b5716ac5b245af8db62a5205cc30b0171137e0ab835a806b0ee401a83c082fb137c0be417989be05e20c4c4df03110ece26f83b282c7137c0b145ad97de152421883528b57325c5b745a994a62c5c57545a78a0e25222d2c98516e1168e5be897316d1168603384be8b3f29342b344119d3e0bfc17884108ad72f942fa856a8b3b38f43ca8e3e8b372fb445689db0261166679e89611e7d165e47685f7127d16563618be686e317d43bb83708b271ea43d580f686b31aec402877306b116462448bee8b1f19840a9458d88822d922c5c2950a922db22c4cbe5035d161e40487f889bf3ae41508eb68287137c0a185851c65050e0a18e4a8b0b38f471f8e2b187e38a22c1cfef09323fc22c0cbe716f60c622bfc65f0855131e20184c689430e0c25042dd85ea0b72223c8e3088d15f650188db07cd15ee1c880e907c90086010802503d515e67fb8f731fce3e1401c85428adf106c0598260817302e407e45258f3e10e423c87fc8a3b2c84113450791762fb2220c98d17d90ec6050856e875b0ec41d68e931d2a3a2c6228e7c87b72fbc5bd828681431a24050868687b311045f342d385a60f6a0dec1bd07b5064e0de83d882fb05f40c9417782ee392a26fc1431c990f6e29283da834f14947ec41a18342137c0d38f2a8983068479342fb83423c920dccf9703710576597815c8543216c5f34037854200da14fc05f14ba0ed214ccb7d05f5098e199838104c5031614a80c484070a6414f82030e65107e20f8be68477237c11d43ff93120ffa090c00d0241127e02f849e801328cc004440b8816130221fc5071c7d0b860b082e0874718ac1cbc64103e900c60188bed07460e5c1d343ab91ea23cc07b43a7872228bc07483ea84cf03a423841e789ce138c5fd413193aa2fb2018c8d7006100e67ca81b8806f03dc08986d50f36159a018c3a3072e10fc01880e907ce13fc5f388530c6a05cc5f689730aee129411182210a2a04c2018cbed020a0e5c01b8031006a0f4c1d583a3074e10fc01c8397074610fc2bc403992e615cc1ae864101d20f9c2b081e714c2331c0a98a4909a21c3c1338515035200e45f2835b16421472133c70f03e215ea0f3cbed116615842be80e90afe099c0f3457f9642119425586cf04b6044c590833d020603dc2fb877306d115f65f2857d17ca06ba2bec1a90a2a15f408b892115cd15f62f584628af7178c49084628af303a4238457792e62df42bac79f08bd15ce5f68973063d15c6212826301e915be06780fc82170374085456d8bbe14022b3c6b9065d10fe21f865d0cc22fb42b3456b8eee0da2266cbef06c613322b3c96f1786054c2b38be68ad30cd43618732809b0864026456796fa15963cf8b70887f28445f6896f1786281a204c407081210fc07a42a797ce0a9c18c44f597ce215c36082a709e9018603082668ac7106c1f8456181da0d5224fc05900aa1e6c24f443d913a10f22aec2d307b1149e7c081098a4e3e4408442779c7a09dc71f455980ce096211ec7770479155e7bd83d31ef904ce6da81331b650fa679e8c571e7d06ce1f481b28aa7284450341d39172074a2a8c7fb190e1fe22a7c79d0c8211420c5c65d0c521e740c5419f833e)) (q (ReplayFast.packedGroup 6 0xcea117ca49045d174e3258bec88b71c0c11e845a8b230c4c00181708a6b2fb40e588ad12de19ea201c2250a690d56201822f96f62db2052c08f014a0d520efc22f03bd162e5868b1d097504be2ed85f3025d15fe5298b1715c1074e19081d28ae7015c029850594a62c5c28243db87b62fba2b8cb6f192e2d921bec37d0ff1147608485d91f05081e2fb8206884f1c2c213451197da18fc4ef89730a2215ca165ca490595076e47481da83bf2fbc07d828f03bd140614a85490b2113a65e281530d11123e34d891c88572364215448b8bd6212434842b987f20ae20bbc1771c7a050c0a28e15187a38fa244c8d70a3912064c2848885b3017c16c40d3945e034a1c5c0530afd087e38a8648819b0e2c10f408d819a02321bec2bd09d10c8e5bb832284df28a41be417182e23dea00ec32b07e9006602b805f04dd005e00c801709ed006e00e801b09ed0d463818ae6830b0a540c28c5f06a1012e024804b0909107e381824a8753041c18943a58542212414643439642180a185c153149203fc2b88bee85db123c619848a84a717ac12942d9827e031a15cc84514520ff406385eb0a4219d448b423787f60fcc23d40d38722034c1f541df85da18720b8cf7d0aae1202075cbe716f6107a064c30b17cd01ee03d8fff0349030e1d283a906a502e65f386c10f3e0a8415c808508f101ee4c4898b027e17ac03d8be710a6140203dc985088201ec7ff832b07f2175203dc989131604fc0ef8441018617ac4c4898b027e077c4d889c3130a11047ff80b903f62f9c42980c706861cd407b807b0cae01d448c86730cde1a6406480970d2617ea061c0c3018e2f9a061c13f01ee16ec21585eb1ffe03a411b824f09a102e62f589891316077c4d889c301860d0c05c88d7122a24640ea86730cde0d841638be6818f1ad428540c390a62f9a05cc1df12e6030c45382d91312262c09f81e5068602e43cf87b502e102e64c280eb08823ffc46b8bef085e26244c5813f0686077c06389bf0b162cfc56680b91ffe13422c5c0eb1ffe235c0f28595018e2fbc2c58fff0979162e1ad82950b162b2426880b997ce093c2e9844b095618bc05c402f8836019c0174699866e174a2ebcb210bad077e3508be50d3208944c58153131208b45f386d503bd1a867ff81ae8d3f0ff404883b8821b075446b856702191a6e63889188d3326147ff844101d21a647ff84d08d33174c130839103ee2f940d7430b8c5e0c2a34ac595040115fe472813b0afd1a4e1638803101203bc5868b1d07ae245a0fbc5f7164207da145c0fd0516159a336c66d15c91a3e61a81ea88432fbc3608b7b08411a365bd8b68843f024410f468b94c229241608bee8d131c34571437986f21a3c344814114520ee2341cf7d1ef6213442a868193ce27bc5fe463b81ba18ea28ec1530a3919ee5f68a2f026114de2838412824714dc09141ff828207fc5f346799f06042233bc141077119d605081d487b71b041ed408d814a023226fc4df17dd19b66618ae282bf19b44b1815e8cb305845f28e2b1c661962208ce711d1a1042300cbe710a61802102c77b040a2f92333c8db11c209821e1c2ef0785131e02a84c68b43106c07485a086d328841b445ed815617b21bdcf1d06f50dde1bb810e89ef38f471f830f17ca13dc33344e983de0462151cbc3130a0a8a25bc4e9096d19c65f38b7b06d90ace15981250899199617386648cdb12ec4b2815e8cd728842f586848cd317ac39a431583de1fd2109c8d704250b16162831481af035c1f3443d82da167407e4373944210f205ecbe70d761ce405e83728b633e042d884f88ccf081407d428794920a1a27ccfe1048a13e2332c11117f9196626780cb0c2d129604284a4899f0b8430b84cf0b85195e2f585bb12290fbe32a834d06ae0fba32ac34d06ae0f9a30ac2fb0c29131e36586b3098d19462dc8650878f3d141e3465382f20bc45f3414797ce051c17881788ca30b8430b437b9e5a0bf41bd45bf92ae16fa327c4010ba90fde1fb841507d5193651085e1046917d615e80e90899152e738854a8be3235c2f845ad8e2e2f1421188470a3e18e21c7c1c5071d118624c85ac832b2bac125871902a5060e0ca818283572f9423085f50355192e18f8ca504d919262fb857e816302c431841b99f0206e2323c4c11e690a0e7c181b8843f087c141463183aa12ac2fa80ee86d318c44ef89ac8357025c1b4418d831a06aa322c54b02f9144665285108c870c842b141db9496076a31ec07305bd185679a860d9e8a17722eccf6b07390fd61c1838f87f217521c6c38d071e067a0dfcfd51fca3fe416d823f031a06ac30681bf1fe63fd41228fcd07e9064678e8190847722cc11d43b39eea3e120c8c19105fa185212bcff304ad06861d981a082c7058c0d0418f8766063a119c163031d06561198194831b08cc0c643c78bb20f1a2f1c5d91ec917762ec8f6282ef05dc2f141438286178a0c4ceb10311170e72485dc8ad318742b4427d8b2609f20edc97103b5167e02985c2853f017414f43b580ba017c1da4447948a111a257c79b0b3d098e2198262847725fc11d41718b2a05c2256c4ad095e072231dc38307fa11c231cc8670f3220fa31bcf6b1edd18b61c181688c57197433080f684d309a4171429386420a4a262c2db037e1312313c4790ff1189610c85c68c47) (ReplayFast.packedGroup 6 0x234c45989890135026631f8550809f045c0d783a5057a059a019cbed01d2234c1ff88b31312110c0fe8549073e04c418e823909de07bc0ea803309ba029c0fd8901009e1b3c24c835917cd013e19a8595043a0832019c0e903fa08ec08388d311660e7c11c854907060ffc4c48443164224fc0348a5d06ca0ed4480835b06a61654027803305760ab411b83c107e201440ad84cd05420a6c106403382820d4c08c8123083a105401985b7026a04e411b80990999013e1dc83bb07e60fec027815b02b2048c20e813508f50266150868480bb0e0c02b805d035e2f9459080e90386054c5e180988917285409642dd8a92176a07ac0f5038a0b721ffc89307fd114631e86108677183419d83e987d23cc2211c153084510de46d868882c3058430b85c30b0a0b7a216c68f17c90fb65f385b305e10ede0bc84f70c210e8608485911f010e2e30b80cb00e5038630880cb05c9036606c80e11231044608889ed13d203f2022c85300890dc62df847886c328bc1b0436f8bd6285448b43318662312c19a407380e6185c2e185850c790da670a830f0ca10d7e1d084ce86af0b8c17583ad0ca6180a0b7c80702dd0cee7a385dc86333d1c2f143039e8a178a17dc4c1076d0bd62608f3682ef0bec1db400b82ee002a0a1c1431ce90bae0a18e7685c7050c0054187830e0b8a172c18705c90b860c38e7282c316e4170411f8b720582039c07305c101ae035811e85b318242f9426d86060cea0c2c18517dd08f63da84c6843f09b45f640a789b6029a0f0c6fd03c1083e1b88be4840b01bc29a41f5930a14ba0e4c8db0985071e31f81c68313015c1c5405980b20b620b1c8d9043d04b646a8508823f08f435d873c81f303e42168be5035d03e63cf80f9085a1c347538e2b02ee3684319807302c6196430c8e771cce104207cc42d1c5605dc07c8ea71b4201cc32c86491cee058c30c8e67082103e65e2842d1c5605dc6d080730cb2192407c8e2b02ee368403986591cee399c20840f98342062435981f10bd6214c5e28be5056e292428f8b0d11ae10645f780d11b4201cc32c832306d221a408f839117da096421b8933025a01a40a080f902462d0c1b7854a825b10040968bed088225cc126854b0d021fc41af412d863a1fc42a5411f978a2f942f58853056e147c46b84e114be07245e2851f14a62f942f58853056e298452488d709c22fbc06882eb092a081403484370c520c641a68357023e0344096848b041d047e08f81ef08a207d422083ec840b03446d080730cb22f9410282f50a9617b428d420597de1254176854a839308140e48069085610dc5f682250a9d0dbe3ee836e84b3262c2a7420591ae147c52f80d1056e096408f806903de10ac21b8451044a2fb20e4cbe5039205ac0cb81eb040a1cd2359cbc5081d133e1d686b2885b133c66384cf04b606bc2168da100e60584353851f0ad510b63cf825b035e368403981610d4e15ac422842c8ad715ac75386491cee058c30c8e670821180e30c8162899f399c12d8b21099e1bfc30144cf87423a9c2b58e75075a058c30c8411034a38542678da100e51ace35181628c072f1430146b19786238457142ab96420aaa0a6ca6114920532349c07302c110165e28a490809194e73e82f10d2519260058e77075918ce00583ad1cce39d22b0c97317d906760ce865289870574261824a88432f9c5f784210171028605082530d3603f2278c41b09e109b64ef809d0ba5026e48b895303aa02a4136809d01361a1204fc083013d048e08e8391024513c603385ec860b0fec1f542bf82660c3418282d0814f17ac11a408f811e029c1c282170ac1082e5f2820b17ca0afc27844a78bd21cd21b4c79910821922041c083127d0d8646a8630838f18cc40389df06c102862f580a082d33fbc7f88ab1094e0412008c1c706d10036008800d038a05a22f9c0f70d6a17ca357ca3f15cd09d613a8bec8ad7050c2dc8160845b08b45b2437186e2321c2b546ad8542211414646ab883603a41c183f083c31b540f042af97ce214c15746a994421a6a353cbe51c520c3c35246a388221862325ca2908e108a60f78228863712ec351831a81ab035417243a9875205c22cbc8b91652165a1dfc64b1ef50bde17b849505d90ede1db83bf07d23cd216fc5b905bd05be40282c702dd171646b86308957235c255411b80ce106c08d456783aa05be2b3816e82fb3a9c2e2817c8aa725bc2a946a59c66185a06bc5150802035a34cc441130a1a62216c86708591a8e43484ba8d4310c4026469b8bd6033a1d8c8e107611a4e7458e9e8d231b3c1ac461b9e5a0bf430d43b1942a17ac05b844b07611926430883e8b3b2f1432441058b3a0412324c13b0c9116be58c85ae8ceb0394247408381062522337c0fd08f218fc40044f38bd61cc2183c30709e5195e2dd8ae2888f1c74223464b8d023df2324c2910afd07a651081e88c3b10a4305c6c10a1517ee22580fc8a5304cc0b6860b09ed128e26d8ae8818f1c1c063449d8bd61cca095c12b093a128c294450381ee140c10f45d191c217422f9c46d065d0dce5f7843108f60cc21b3c8d706e501162f58366804b0114012425f89b62c6412f410582da041427b45db827a14fa2ecc41d0a5112b625685288b8b08642a5cbe71cce152a1b1c29d06c50cee07b88b30b89055e5f78157086a)))) (q (q (q (ReplayFast.packedGroup 6 0x157c28d81c9009501767f080730d260bac20886191eb6082478e8bef0d823f347388fff1cfa19141788f210c363d7c7b783bb0072172c1f0805d05b608fc0c6860f04b62dec5248e2b065218f40e88fd3037e3f947f98fef01ce05a425486110b2206ca02ecfe11fee3fe47f78ff101ce3f942548132807b01d40688383096a0dd40d882030cfe2dec27a401f91ae007c58b824b0361007e5f688d7003e2d7c4c5898916b2126a00fc2451fc23e341c180751ed63d6c31d8da1032e3854039856b1d4e1a4c1758e67082218640b8825d017a08241d78f1d1ce2152435086451e42186c7af8f6f077600e416983dd05e239f47ff8285048a3f847c6838307fa01d47b58f5b0c7636840cb8e1500e615ac753869305d6399c208861902e2097405e8209075e3c7473885490d421914790861b1ebe3dbc1dd803905a60f745f6843101a20fac1c888d709423ffc15b81b116b6120c12581c917622eec01e8b0d01c6141c4568921003e017421880b908ba13ec146405d9f9e172c7fb82db047e063430784f91fa6149c2ab8683066a000c2f4828f00b9007e2a483fd06c606c41c18bed01a20fac20e83f7032e141c456801f054202e414b80b506e61654042401f81a2128400f83830a9210c41fe83eb083a0fdc15b828d0a6604f413f848505d21244256847b03ba07fc1dc428583e638ac31e81d10b9e3fdc16d823f0306183c27c8fd31f9e2dec524856483a33d6c29386791ef63df42ab839d079a0edc1bd40e397da04c427783ff026e05041dc83bd03f627ac34081d1050a03f2042c08501c507fe0ff82ce817b034425080bd035102562ae8358806310042a48383012a00c41e1416b82d6188217cc4db0711048e0918127051d017602e891885073dac1d6424d875e0e740c9828308b1009628d802505f20bb2091c24d0261032e06586a4820f0d742778123024e041c126c09507a6093224ac0030bd20a3c2b4410780d2251c0ea810701f60f3429c445787c2115a228c3dd09720e4c01c85cb08a10d6625c835882e33cb417e83c4802f3c742088e710c3208241d783ad0aba3d7c1ee861b07263c840c181350686005c00d82db02e215e21d6c3af1ede15741d6835987ba00e41c985cb03063fdc1ac4481897211fe2ae803908b30f742e58457872611467fb818d06b30b6c1a1433586260d6419a43df9c66170a0d3c1a707bd110e2a183de879f150c7f443bb9eea3e1a1d7cf73079d0eb67b98f8685c70b8c1d7400b80160eba1ccc2e307590e4e8148392872b40a41cc4343a0520e52037ca2913f20faa035c06f00d50206039808086631e7c1dd423d8e060d0a0c2cb7b0309017e02f823c85c30cc45f7418785c2061a102c06504090b860b082e0811f00d40478456886f0e1402340f58a2a03d203ac1af0f4e235c5e2807487cb2c5c23f434d800614643024127824e016c09141098a863dbc7f38f811fee042416d8fd3047e13e422c407597da1a2403a83e484f33dec7be831313de09e21a4c34d1ebd01de1a4807686b30c4c3c4835886a73c741a940bd87060c9c1d280d68147021405180bd01f90ffe3ec831c87d3190418e43e58a3e09640a9438b8642188a03ac847031201fc03a435b8cc61c341d842099e3a3cb417e8614836708240d943539e42186a104c17904110d360ce825486330c0c1f48318868f36d434e8db284a73cb432382528637062427442b98e2e18e212acf231e6214c2129c2fd0c1908261bd839c80ef1a7c28a407580ee01d441f41ed9c2a05b42284015886200520a6cb7d12e626b209ac26907d9046650a864a81e738cc1c540e3814603f203fc82900fd013651483b88057106c05980e3005500561c185490099004e00a80130a2a0e3a06fc1fb05de123a03fc07f032d030650e894f122d00ae015811880ff06bc4238bed06a607b42ca83ff0e1a17ac39a80c100fe094c46b806907ca2f14079840f01d209cc15c80df07020e1428d825b17c9037e06f83e707d629845f782ef069e0d1c1a68327040205341ad854d092e107420a847b041209ec28d80a5026a03ea06fc927161a0c8c5e288d70bd6095448c8a1d07ae0b9c49c8b0d108e032418d80fd01be044209ac13500f90ffe3318bc902b50f963868bc515c90d661ac831287772dec24042c58ab6107416243b585de152401a43a5881a02440f443a18b66181a17acf2105e90206309852905c101fe040807f0e690d967b785b086b31e2c1df43538d8207b219fc337086d0cee07483e485eb0bd419d43358d761ce214fc0c701ed08ee0a081e884732c3457242358d82127210ec2ef0a920f020f4c2ef0a920ee20b3c8d307fd056e4c2848a82b315845b8413987060fe4321413387423f4a090c55b0aaa2fea069c13309ed029e3298e690821026e35485fa80bb07ec2b4404f8d2e18bc34240338a9200cc5f68989116603a4000838307fa034c18e81ef009e0cfc09e81210a2d013e01983fd070603a402e84a103fa2fb44c488b301a613bc5f3879f11a617ac1b781e9046a07540fd86770a8d00ce0198be5035d00ce5f680e911a622cc4c48383006609bc11c88fd14ba0d92019c03317da01744c4804f17da22cc46984dd043a17ac106809b0d762f9a027c0a700020cfc2218549027a03a44598989009e0a7c46983ff06b616540d285eb0419029e10e85eb17da) (ReplayFast.packedGroup 6 0x2fbc2198435086e035a039cf1d05fa08cc1e2825d019a18642088da100e5011e00f808b17da262c4c4813f1ed63d6c70a814500ea2f0c00580b517de03441cc8245085e3f3c7c68bb117763f845308ea701963d6c07c80b517de022c0b8825d001610bc5f6898b131209147e78fe10016298409f801f00ea2f0c46b8ae7164238ac7538e15028a399c0a186530c320b0c7b58bed1eb63ffc7c68bb11776011c738864504a60ebc2ae84570b9600e404884b88197194c78e8619046605c406540d1828a399c0a1408b8116007c2ba408b8116045a065c25d0199022e70a814500ea007c5e18e6702860e6400580b517de2dcc7ad8245085e3f3c7968f8d17622eec7f08a611d4e2fb47b5808b001602d45f78295086610d403b80ca81173c7417e825b04660f14715825d01161a8c066cfff0412235c1d782c30aba024422840b5816a045a065c1ad0a36071434f40c59fa63fdc27c839505ae0d0c0c640c38c8a0d4a05ec8530cd102e61d7855d07ba38547ff83ad07263d7c0c1819106860b6c7fb85cb007212e47bd8f7d13d60f34082814703e638aa024ce1502c2051417584110c32191c7b58fff04b60eb40248e2b06910256330855280933dac5f6801b02da0b342c88048811f262c4c485bb0935022e70a81450d4a38f471f843f0bd61e5c1eb8212810b2f0c4c285aa80931834024407783f60bbc5f786c116f60a1a028c9851786294c2b8403f97da0fa2005c03f001606c40d788e1049624d45f68985145e30e418e81ef023501261e48094807f007c5f68577001600fc0d8800b035e1ac4024403f80a206c447081af003e2f0c336817518722fb44c280dd035206b40e28a2f07fa092c0ae85d117de1e7c2348417011e01dc12182490d5a00fc045808480a33d6c17e8f2d1c2a051403a81af003e096c71581b100960f7c17583991d4e3c7411983c504ba23841258b1d161a2f0c33685d117de09147f08fcf022a3ffc32986190412399c02840918d060efc19a878f094d00fe5f68bef03ae124c0a08495007d01de5f68985090a1234283812280a33dac1d782f11cfa2fb4738864506a63d7c7b783bb049a064c1bd845702f2172c30881b9087e0efa024c1b1035e007c5e185d117de0bbc0d481ad038a23845f68985145e0ff406e879f08d2105c06280770d3e0fc428d80510582141c20e81a9035a071420080dd18720a545a18299018a048c083835d018604a41e881e6808f38540a28da101e5002e46b81b100162fbc360850a8017007c0058bed0aed002e1fe81a9035a071406e847100ea03740238375035a06a423e81b1035e092c58b815d001605d4024812480173d6c17e8f2d01223c7403a8ea705e206bc00f825b1c5639f40058233078a09740d8824b162e09147f08f6b1f1a3ffc70a81451cce050c329861904120ebc6d080b8809738546d0863c8093090c0254047836206bc1258b1702ba011c00f82f11eb60bf479680911e3a01d47538e15028a399c0a1839904660f1412e81b1035e092c58b82451fc2096c7158f6b1f1a3ffc329861904120ebc6d080b8808f0a5c14e81ad01ba06a423e81c5089e0fdc20e804708f6146c02482ec81733d6c0a281430ca618641048e7d00e618f4738864506a63d7c7b783bb03a200e42e781bd08ad02460d88091016a2fba048c1b1012202d403a81a9035a071420080dd03620dd4205844f08fa19541a785150052214c0f2810b0b2a080420e812a816b1b0428540918122007c5f6857681230a5c14e82a101ba06b40d481b1038a113c23e86550a2a02442868051083a11ec0f282350d29028e7b781b90b963fdc16d83cb0a4e15747e981a71fca095a046c0cb02c10216174851a8083184406980e0807b235c19c403196420d4200fc1af003e06c458b88d70495007e0d781a9035a073401e8bef00ea03440cb801f056e15840d888d70f3e144401886ad00822df414680b5052e0a74218803d0352092c0ae8085040a028c07e8595000602e4046828f05c2140205cc01f17da01d40cb80d1056e235c0d8824b0f3e2df4018828d016a14440d4803d0d5a0a7414b8561008205740428205014616540d6851b08121e7c5be8bc30b4a10c429182e108ea1a2a042c511086215841fb81810c9e0b141c8851508f6166c229808d0146000c2ca82e10a46150424681e702d500c600f85110f3e235c0d88561032e021400f8511007a12d410288530a5a06c40cb879f0862007c5be80a307b2165407e82e100060a3c018408590a6010202ec365098901065f6844907b20b242298a23074d00f603a80d111ae06c400f8561056e065c1b38a4909a62f0c25a8181051a0e442cd80b8803f06bc00f803d17de0cc45f6403f8f3e05cc13a84d6807b1e7c00f88e107fa06c4241803d003e23842a48075035206b40e080d1056e010415080b5007d0106146813d05d20ee40a08137058e0dba01fc36f0192075201ecbed003e261451781a9035a07041d2851b066215240e0840d076a0e9410e82ef08620adc06880f50a2a0b041f88507082a10740988123024e0f442e482e101f6138c27381e7007e010426c85d9059d007e00f8bef007a2c5c2fc8116807b3e3400f8fcd00ea3dac7ad863b1b42065c70a80730ad63a9c34982eb1cce104430c817104ba2fbc01e8209075e15745f680d10942017406681b102ea)) (q (ReplayFast.packedGroup 6 0x12ec0978673026d043e0b48be48213014c5e1805d01f1041e02e81a4815f2fbc5f38099034a01765f3805d10a602bc08b80b6815f235c0578da11ed62f9c02e8053178602647e78bef01d22fb47538f1d05e2363408f8e7d05c608cc70a816105d6194c30c81770bd6214c7c68bbb06463ffc5aa8a21143a3d6c1c1825d0232082412d81311c56157416f811701021cd41f2864504f23f841a984b9048a3d7c01c8443021102be0298bed00ba17ac5f3885316b21a6c083862f0c7e1a1405785d2820f03f408b844a81632fbc1ed8893028901760298bc316b62f9c05880e9089a0af415b82ad05762f94222838d0862235c5f680a300ba1524203855501aa041c03285e708ca099c1f9823702420c24145891509ca043c0fd81bb08d5041e5f68be700a62d6c074844d057a0adc5f28445014603f446b869a81ab04641378b210b89031e31a81cb029902c60298be716aa2d6c5a08bef07062fb4074844d11ae0af415b845517ca111404d84650232159a04dcbef064a03f444c86748133182c08b40919b42035202ec3fb053612da029cbe700a62fb402e865b04b1017602e805301222f9c04c81f3008a2fbc0198503018d02465f380530f4e2f9404d805d013202445f680b117de00cc0838521018d0456214842b01ed041e21d88d700fe109c14f40b182ce187204dcbed0cb60962048cbed0f4e211c20788d70e1a2d7c28f883f00fe153c18d405d80ba2f9c02981a511ae16b202ecbe5032d014e02e805317ce0244312805c812301145f7801480bb01745f3879f00a602640488033013620145f680e9088a154415e85f50c820a3423680b08137017404c8be700a62fb407481a50706026a058c2a102c9028e31f88070aa1026e2f588530f3e0c8c46b823d0e0603045af809b190e21b412080e70bae18fc2c3409b9642235c22a80b104de05a2048c05d17ce2fbc0298045034901760f9805380a6005446b8be517de2924269405397ca06bc7ff809911ae2f9c19182fd1e5a3a9c78e8d8d023e2f94715808d05d60e6411983c50ca618642de83c702da026c7ad820917da01740298da101d20adc0cb81b11c2a012c305857f022a07c411c80811f9e3f847c68b1d012219141228353014501765f6809b01320bf47968ea71e3a363408f8be51c560234175839904660f145f386530c3216f41e38f5b041204c47ff88d7064605cc7e78da1032e06c40838e15009615fc0a981f1047202043148397163a02443228f8d06a63dac2ae805c81473dac051417391ae2924269409b91ae2f9c5f28a21032e06c44298511013505b646b8be517de2924269416b9ce206bc03a4011913a2e1c35c86bf002203f20a6c897029905a62f5869b08b5028609f83b0813302841c1809902d602845f38169008a06920b5cbef0512157a0b4c0a117ca06ba04cc0a117ce05a419b838308361704074866717da1e7c0d285eb0d3605fc22d8479013105a65f281ae82bb0cdc34c848b01e9051609f860a814302845f6412d91ae16a208ec629045502860a28bef002a04745f2838317ce1e7c0b4811d17ca04b40b58be7023a2f9405085f5025a03a422682ad0706046446b879f028a2fbc2a484310a7e15542ad826308aa11140cf8101014a054c2f0815d0cc20dfc07e80ce82d72c84574416990a617ac381806b0cd217fc07488d70232107c34d87450e9619ba0aec0e908362fbc21883830a92099c18283f3046e0c245fd84e503be08441bb412d823a1c0c5f2411d87062f9c0d8819710a617ac05b82b7083603a446b8067023a0464027812c828f016432b414594920ad45f38b7b149215944c4898b02262f940d840a197ce02845f28717108e18e432f865b11ae108a050c41b0142065a09cc3e30a3904ce31b83ba82633dac1d7412d8d3617ea095c3910836027a06bc3c91f9e2fbc122859901ad04a63dd898b16c9030e70a8d8d03da030a093c5eb08c5048e19b8260823723841b74115889a0dd415086b10b1e0ec2050c11b0706212438680e902320454333851f0141046e424835a822b0cfc19d409b816e026a050c44b0141042e20d838a81473d7c1d980a2820f235c269410582860e6207dc0d1097103e619b80f581d2106c13040f3875e11fc04583070971039e123873481c703a409c40e18e0621443ba866881af1834240405d9ebe12e402e409591d628bc1d1809502a5017601c8fcf17de09142218fe10b963fdc7b5805c818b2fbc7e782450189034e0a9822c816302c45f640d1861a0d1c1d440cd964229244758bc3044d032e32085d281870b4417240b58b6a2f0c244408f930a151450a8bc309121974096408b9ed60ebc7b783bb08fd01d608f86a6805f0adc017407395c616ac384808e808f08942d5401f81863d7a005c19711ae01cc023800b14c2007c58b8aeb099229843cf858d09da01445f64073803e011c5f6800b00e62fbc58b842f0496045a039cb1717862dec0b385ef0882262c276813f09921aba023c01f0016011c46b8bed0f3e29841178bef0b5610bc4c589890935011e00f8bc301ba011c1fe8471070a14bc005857516f62fbc21a856e808f011c00f8bed0aed011e0458f5b1c2a051403a801f1786002c05a8bef01a20e64122842f1f9e3cb47c68bb117763f845308ea717da3dac4c58989027e399c03980471786002c0458441016a) (ReplayFast.packedGroup 6 0x12fa004c98503162f0c0048661091500f60b08e671ce100ee5f388530bd6285408e80b4806f2df45e18158805b17ac429870300d500ae003802b0442088c016802b17da014c01b8be7000e0e0c239818b0442088c5e1830b054900de5f38007005608641108223005a28545f2806709fe106c0748853006e2f940cb40378bd6046c2ac804f00ba0752016c0b301e900ae029825b000e00b40158036805b00ec5f2800717da00f40378a2901ea099c199802d0a3501be01d8be717ca214c2f5800709fe019c20d80e90cce245c02e8559009e075202ec23104a20df4132403d97ce02140c58a5d00b900ee5f28196806f098c01b402b97ce001c27f8bef149200ec5f38bef16f6014c0158bed0aea262c057403b8162214c31482d480572f9c5f78b7b000e2f945f6806f0aea00f415b80670056040c01d8225085a01e40e4403d97ce2fbc5bd803d00de001c2ba844109fe03ac46d8a4904ce28a442980870132026a037c0f5007b2f9c5f7800709fe00f2029c1a517da001c029822317ce03e40c5805d0002145a02ecbe700b2214c31580a080a7014c19b80f480a72fb45f3818b17860024330815c807b2f0c117403786820492003cbed006e2f9c00388d70b5a001c5f387a7108e2f145f2803d000e00dc5e2840e807b147c52f8a5d04b203dc09d818900fe20fa01bc007178a06945f6800717ce00dc0b1803d0911011e0f08046807b014c00387a70dfe17ac423865b131618a406d868710d6289c50e80e716e6117a01bcbe5035d00be0748260804b3dac5f6830301e5005e7ad8d8d0a4e04e47bd8f7d0aae03441bd83cd09ee0672003cbe7000e2fb400b8bc302b5005e0298bed000e062c330800982a60212003c025000e3e3401b8ea700a63c7408f8a49198e294c7e78fe1048a00bc79682fd1642002401e85c6801338541b488530bd61c0c12d82eb060217fc0048399031e18641e285bd078e03a40d781b509a206dc7148bed1ed60b7c1cf81c500ba17141278f5b0c5e02a43428e67013a005c03d831e807b001c012802f0f3e235c52f8bed08ca028c42985eb0e0601ac2eb80fd0bee03640a98225019500be01280e90836048c12d4025804a0bf47538f1d1b1a047c5f28e2b011a0bac1cc82331e5a0f140298bed000e00bc0258e151b42020417f86190b7a0f1c0d78fff0bd6235c060885314a600dc1228fe114923f3c66383231f1a045c05e81f1016e2c7401e82791eb60824098847f1ed612e2017cbe5032d00965f2800714c200dc529851301d2106c15b8067005e1564037817505ee13c401281ea80df2f94074841b1b422fb40298007006e294c1228fe114923f3c6638ea71e3a363408f8e2b011a0bac1cc82331f1a39f432985770c323d6c0bb812304ba3ffc0378e1505be02043228f2105ea04c42ae83dd0726060c1a182db1fee172c01c8f6b01f602e2037cbe5032d01764298635144225cc33580c7043e03f2004c11f05d6399c208400780de017400380370646235c5908bed08ca02ac2e3806f00ba235c5f684651642014c19182fd1e5a001c7e78f8d006e3a9c78e811f1cfa0bc43cf85770bea03a4171844501463d6c004844d046618c418980fd056e0f145168ca500ea097417586530c3208241e5855d01263f8412d8e6702d619141a98f5f026600e42e580450a4e3dac7b740ab81c2214c2f5825b0e0608f418080bd03ca03045dd8779048e165417380e9099606d425e84d1036e0714100857b049e171405681110931025e590879f097615d4051855113821712049c79f0a1e16bc401827080df03e412d805d97da3a9c78e8d8d023e2f94715808d05d60e6411980071f9e3e3401b8053064601bc79682fd11ae0f1402e8e1510a617ac16f80c11b4206bc04081b109a63ffc17f80b7017a0f945738bbb0c3209e47f085bd048a0f1c01e8f5b041204c423f8f6b097100f642988d70c6a00f433581270be2072c04e8925124207e202ec5c700b901be02e8be50b4203a405581a90add01765f68ea71e3a363408f8be51c56023417583990466001c7e78f8d006e014c329879f0b4618647ad817704ba024c02e806e812708240cb8e1505be36840d78081036219141f283531fc23d7c1228fff011501be2f5885300a62fb45f280e9035e106c3338073036206b40d480b7038a01bc34d844b0ab2013c07e405d97ca065a022cfe1048a0f74062400781e22fb401b805300ba0c8c0228b7b0f3e12bc2ba82cb0bea028c220898b044a2eec22285bb0bc203a406a80cf122a245c07e8a6912d225ac0af8093012e15444d980070cc903c65f280f0820f18a42c04037806e014c5f78bed1786059c4c2848b0cc219742c98354806f00dc02e8bee815f29240b380ae806f2fbc5248bed00a61e7c0838bef008a17d422280a316f62da44c4898b006e014c5f6879f17de2dec5b48441020e028c02285f5088a03d407488db0c96159a01bc1d5006e2c842cf410797de2f94078c1b1032e182a02ec5c7022e182a029c05d178a014a04cc06300da086a02ec05d17ce03c400a809917dd03c602e85c6815f044c155405d80a62d6c5a08be700ba201442986bb0561017602e805315ba04245f3810717da02bc02e805316aa2d6c5a08033035e03a45f280a3022e06d40db81cd021e289c50e81fd04de0cf4318810101e231d458982d903c6))) (q (q (ReplayFast.packedGroup 6 0x15f408985f7050224fc64388ad138606ac313403d81d200145e18001033200f41598012807b2fb4019879f00a600d201dcb7b01d2000459084af0aea089400f871911de2b9a01acbe5032d0036076800c806700145e18001064203d2015cbef08820e140e28575084a0a5426f40178f3e1a32002cbe7000a2fb42bb400990a6005a002c00517da000412d808f065606d41c781b6800b2f940028381070a146a002c02b17ce2fb401985ab17de00043cf841714c215d417783f903ae00d41e08141000a190401d800100120fba01dc0430006151c13a85d2800b00ac5f380330b562fbc3cf841714c200ec52f8a5d01a60a4409f85df000900ee5f28196806700cc0158be710a62fbc0048f8d08820004074810b14c22fb44c58989027e368401d8e2b0096399c7ad8d8d023e2f9404682eb1c2a020417f83991d4e18640d0817104ba3cb417881af048a3f3c7f0850b016e165401e844107dd00f61798497057e061c2d98253009100165f2802b17ce214c5f78001000a05d417783f9006a15a414780bd09c2082a01dcbe5032d00ce5f6898b13122f940d7813f056900265f3800917d9001601e802b17ce2fb43cf800501462fbc07480010072297c01d8041000a00cc074841b024607ca020c1f30aea2984590879f01d20cac2338ad705f20e7c24c84b1041e1a4407e403b81d2007c01d40398b56007c01c403d800a06bc0f9403b9642262c148819480732c843cf85ab16da26244c5811302f6128c19780378b2a0612019cbe700122fb2002c0e900562fbc0008be500660014131810b070a146a002c0331f1a3a9c0158bef1f9e2f9c5f281af1b423d6c6c6811f1c56023417580a70c320d5c7338e710c8a0bec12e8fff05e239f41228fe11e5a094c1418f5f04aa05e40028be5032d0016025800480672f9c5f6800880572f9c117879e803f11044c281c2802f1c3c2b6400782820daa000c007000209ea008cbc511ae1c3403982730a3e297c12c841900fe0452000cbe70022007c0038be7005600045f68011002e096c5f28196803f214c05b8116802f13fc10c80eb17de14ec29e88050442088c19e8033033615ec5f285510c8209f407f81f70a6e04f2008c01717da00ac17e8f2d1d4e3c7408f80070002399c0828233078a2f9c10c81430ca618642de83c711ae00447e7801f1c2a17ac0b0817d1e420d4c18c8037000e13fc000821917da2f9c42980c901462f9446b8b451682134a01bc1d50be2046c48b8f5b1f1a28a409883831ebe15741d38133090e160c01c8fe10886172c7fb8bed0056235c003800102360e0c2f5891714520e9c243816102fa0d4c7ad8f5f1f1a2f9c10c82f11cfa399c11082231d4e00dc19e85d4806f3ffc12d84c51c5613e416f8fd31ed63dbc0e8402f9786025401b401f834a096c5f2819680232fb40038be709fe007c017889d0be219345c3863500c601b4403801106d900be015800700022f9c5f6802f002d007e00b800117ce152446b800709fe17ac42986c1003e13cc1c181d5021a076404480df091e0de453586730c0100be2a4821909fe14cc29e853b005e028c30f402f8646235c0ea810d01be123c5148c71143a00d453683a707720764243814100061194147867117ca09fc2c585a6802f2fbc5f6800717ce13fc46b8017170e17f42f880c90cfa071a00fc62f00e1005e003800117ce13fc296853d17de29245bd88d710a60f6c16a82af03f60504026816e800b030c0028040800300045f6897317ce2df400384ff08bd00067ad802b05fa3cb47538f1d1b1a047c02e8e1502c20bac1cc8233078a09742f58bed17ce001c27f832311ae016406080010546294c7c68da1002e00ac0008b1717da001c27f82a300ba17ac46b80c117ce016419188530b1203841808703017a1de400f8068802f3ffc12d812d07ca38ac5dd870f00d60b7c1128bef1f9e399c040845f048a10445b9861904ee0824134813107da15741a98f5f026600e42218393031a0d0c16d8ff7079e3f4c00b8f6b1edd007e10a8217005d000602e8be710a638545f6800709fe3f840008fe100ba17ac01588d701822f9c1918f5b05fa3cb47538f1d1b1a047c70a816105d60e6411983c504ba214c0748bed000e13fc0338bef1f9e007c070830100760c3c3818b2108ca36847c6803d017a0c4c17f87790c320824098855d00d2085410b8e67067a0e7c318806d1ed60b4425c81550089007e5f281ae80033ffc12d8be51c560b7c0358bef048a000405b8116800300ac7ad8ea71b1a047c02e8e1502c20bac0038bed09fe2f9c0358fcf003e399c2088619041239c402c82fd1e5a3c741cc8233078a0974074806f17ce214c2f58007142a26145e1815b023618ac4a981d5000222cc054804f024a08a4030406f9f1a022c7af8353026a0e8400d82bf1b42061a00fcf5b00560bf47968f1d1b1a047c70a816105d60e6411983c504ba2f9c05380090c3236847c682090102007c045406b90a6059c3608107028901a646b84651642028c2558a3305ce025a033c60b15be08ba017c8b901d20cf41cf802f040e0894095405d80ba096c0d24045807204d42e583530296011202ecbe5032d014e0518b2111ae0c8c074885300a61114402886510da1d842a8839b01de253c1738575017e26cc33240539642235c2eb85c500d21d743b08391062a) (ReplayFast.packedGroup 5 0x3c36d85af0146126400f8157007a145446d832d03a6040424380830bee039407e852504fa00244c48029053217ba011cbe5032d00865f7801f17ca065a00fc00314a600ea009c0e917da00041fc838307ea038c1f588db0026214c0018b17072222e404184870f3e2eec5ac8bb1168204ac1b886bb0561004e0018b1714a62baa008c70302c9003e00085c7042a13f401e400990ce17d2002c00f0025000e00280010006007412d80050006000400e838307f20fd446d832717da2f9c01b800917de0cb421882dd10a603a41d38be5056e009428d811702020294008800517de10c42a488530f3e00044b98511003e0c4422982e1092e0d32008c1e90282009c0088be5000a2fbc218854910a6000403b8b4502a60a9c2ef85950ad20524147846f08ee0d2c1a2805b0042008c03e4011828e2d04153859507de0522004ca49080a00bc5248853074e03a43cf8001056e0dd428d844d022e134c080800916b2004416a823b084100be0188be48023076c008400397ce2fb43cf802f000a0e0c000833117de0fe40f482ef043a0ed44c2850110a605045f78431022e151c0208003006501065178275039e135433d40378442088c28a83f4806b05042a34033851e17942b4402597ca065a008c0f700be1adc252400597ce00145f68011178a211c15c865f0a3e011a008cbe5000a1e9c5f681af002100160028be6803f1e7c402814e800b0004020800501d200d44298bed04b6136c00f85eb0aea00dc106401b8012089400b40058f3e00146638bed0b463f845f68ea7000a00cc01a8e151b1a38ac16f8be5035e3ffc5e18f8d00863d6c73381611ce23dac08f82eb082218641af817104ba3cb417880450d760094032806d0626035c32385b3026a006c15f8da1030d009601a80450d7616540008ea7000a00cc02082451c2a38ac5f281af1ffe2f0c0218fcf1eb6399c0b0811f05d60d7c0b8825d004a06141f78381070a146a012c2d11d4e363408f80351c2a05841758e6708221864738800517863e3416f885300663cb47f080c9087a166409a8da10c8e067412a8024808b00d442981e5022d010e3cf803500d62fb2020c79f17da00d40358bee806b00140008bc3006a171c10a84fd007b0e3c0d14035808609146c6811f007a01d41758bed006603a40028bc31f1a00d47968ea71fc2000473e865306ae01042bb82f10c323f3c7ad817104ba399c7b58e710c8a094c09880451ffe0692022c47f01e612e412a80d1012205e2021c03d17da00cc0028001006a03a45f780411786171c27e8b7b07f21754220857480832dec590879f095e15d405184411312262c11283f9074e)) (q (ReplayFast.packedGroup 4 0x2f9a008c001003a001e5f38bed0022001c009871d0e3e0c5c5e586630915004e00380111796000c475857e802300445f680070006294c3d38bc5025200645e288d70a0900465f6800700060004074801117ca0fe41c1862d08e2060446d8391162e22e4041893f090e01fc3cc8013002a2fbc529844716f62f142b98402802710e422a812b01fa12cc07286410026015402b859c8027000c1358a950db20892008c0030002001c074862d11b61c5c5e2857e800f000c58b800700062fb40c5849f0756004452a8bc315d500460038bed0316000c24f83ab027e0542007cbef0db62c6423083d4801328bc2cb400797da004c004800717ca0004002800f070a146a007cbed0026000c00083f911722c5c07483eb0552003c4c4898b027e092a007c79f00020fe42f7812b006a14aa003c00300020fe414988b914a6127c00d8bef01d216bc01c8499000e0e9c1cf8387070a236c19685ef04be10941c440078006127c45c8b1710a6001c1c3803f0522004404f400797622eec0018a53117216bc58b879f00020fe41f383eb0afa17340e9808306e217dc11285ef025614ac05d8006801300045f68013004213ac177800314a603a41fc8009074e0e7c1c3832d002e00aa004c02300062fb400083f9052622e458b8013004213ac177879f14a6) (ReplayFast.packedGroup 3 0x2f9c0008003001600b45f2400380162f9412d8003000a0cdc1fe86aa800b000c5f680dd03ea1e7c22f8b7b17de098c1fe83370ac60e1428b400380162f9412d84d1036a06dc0058be5164203745f6847d00062fb426884cb036a06dc0058be51642037423e839f038a03344c2836117de10dc28b84130a0e13ba001c79f01460d82000cbed0012000c5f380510002001c195800d000a145a004c00101c6001c0d78bed17ce004c001801117ca00245f6818b000622e400082ef000e136c13585af001e29a4257826c8027001c00e800080232fb40088bef0662)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4818000000a000008020006000000004000080086000000810080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4818000000a000008020006000000004000080086000000810080080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4818000000a000008020006000000004000080086000000810080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 52, 59, 85, 86, 91, 103, 122, 157, 158, 173, 183, 205, 207, 235, 236, 243, 246] 0x4818000000a000008020006000000004000080086000000810080080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
