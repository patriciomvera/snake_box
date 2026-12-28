import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16fed829e)) (leaf 0x1622b45282d)) (.fork (leaf 0xba15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xf61742d853) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b235464859)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x188f0a2ac)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x105139) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x153876)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xb215c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235462895)) (.fork (leaf 0x1021e43b839) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xced96242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1141f7)) (.fork (leaf 0x1822844e821) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10d1c7)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee62a2)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2dc59837)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be35c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12581a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15587a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1181e9)) (.fork (leaf 0x13e2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x172ede2a0)) (leaf 0x15a2944682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e635469853)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d638c6586b)) (.fork (leaf 0x117197) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc598a7)) (.fork (leaf 0xf616c2984b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c63857)) (.fork (leaf 0x104a07) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1161a7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152874)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3783f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842c821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x185703604)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023045c8b1)) (.fork (leaf 0xde1a433827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023846c8d1)) (.fork (leaf 0x12223c46889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x109159) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150870)) (leaf 0x1622b44682d)) (.fork (leaf 0xea1742a815) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d452895)) (.fork (leaf 0xbe16c2984b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1578fe)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b847) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14e29451883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1151c7)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e72a2)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235469855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744888d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642b855) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x184f022aa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xee15c29817) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x118a2f)) (.fork (leaf 0xee1bc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11719b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x116a2b)) (.fork (leaf 0x19e27c4780f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x173ee02a0)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa15422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1151d9)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b3)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4768b1)) (.fork (leaf 0x17a2744a88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c6388f)) (.fork (leaf 0x10a16f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a6ed2a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3746689d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1422744c821) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1568fc)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x18e31461883)) (.fork (leaf 0xee1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4681d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2e45a835)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23646a859)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1706d929e)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc33857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5689d)) (.fork (leaf 0xea19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf61742d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15787e)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b857)) (.fork (leaf 0x1f61ec3583b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744a88d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0x10a139) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1538f6)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1ae1642b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235462855)) (.fork (leaf 0x1021e43a869) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1161f7)) (.fork (leaf 0x1c22844e821) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1131c7)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x176ee65ca)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2cc53837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2344580d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be35c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239462865)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x10d19b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1141df)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1736df2a0)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101d9)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18ff1862e)) (leaf 0x1822c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c6384f)) (.fork (leaf 0x10116f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1171a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1548f8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a232463889)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1528f4)) (leaf 0x17e2c45788f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea35469855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15687c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xea1b432863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1508f0)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x114197) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18bf102ae)) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c63897)) (.fork (leaf 0x102a03) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0xde19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1422744681d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1131a7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e6f52a6)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e42c839) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1181c7)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1be27c4d897) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1776e75cc)) (leaf 0x1622bc5388f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0x121812))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842e859) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c434831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1171b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x151872)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1d42a815) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1181d9)) (.fork (leaf 0x19a2744688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x1622bc48831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43685d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da39471865)) (.fork (leaf 0x16625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de37c6784f)) (.fork (leaf 0x10c16f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee1642b817) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x10e195) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17aeee2a4)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e29c4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10f18d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c4b857)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6d05a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1887092ac)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c69897)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xba16c2984b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10314b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fb458b43319316264c4eb432f90e621c40bb432d976e2f2a194c77318fa1dd20b2c319114a0594190cb9917d50c7e437886d02ed0c461888bd6863b3154246431b8fca2c7a18cc8af191a229a18ac48b17bd0c4e4f189e517d50c463ab8c7d0ea90c3e2478bde861b2e4c5cb8bea827b04f40bd430b93aa32644e942c185822f72182c54f188a1542180cb2f0fca0bfe5a082fd92fa2c5a17dc1b70c510be64bd894913490bd61b3836102e90bce3758bdc85df149429680770ab605e2175c5bb0b7a20aa174ca7302f50b5e5cd88a485ab060443187af0f4d0b4e4318b8916e10b460c087af0fd21e9a167c22105c10b361668be9042607ec41642cd83fe086441642cb93ce27840bd42c989c21792157ca6b055d0b1e1f583ed02e90b061558a37055f29bc0bd42ad93fe280c0bb42ab97ba28cc09e8a368553412c82d424b84963b12153c24b1d850a961258ec08547092c75f429584963af20f0c1e11bb50a4e0f08dd8852307846eb428f83c23752146c1e11ba5080e1018dcc8517080c6e5428984063722143c2031b8d0a161018dc4840b08146d74283840a36b2140c2051b5509fe1028da884f708146d342798016367a113c2271a9909de1138d4a84eb089c6a44271844e351a06ec0dd1a59081e1038d1c84df081c68d42098412343a0f7c2091a19078e67f81e303de33c2133c1e319d9096e5e8869c82df2f4c0b7425997121b9c4434257906a31cc419425587ce05d2129c7910f262faa127c06902e9092e75c80011d75092645988b5116e22e40bd89f913f62faa123cac9159605da11dcd251a4e08763748bdc840b368c0c08da4840737046e187c283eb36c460d8db283cf37740cd8dde83c3373c0c28dd0838f363c6c68d63182a3592005c00b1b1235e2005c23b048e089c6a781f71a82087469882071a4608140f081e703ea080c0e3800b20b2415c659400b801633020e3c1c7199d080e1018cd883eb07d467341e783ce33da0f0c1e11a0d08161028d14848f35446b0423b844e07dc06e8d751aee358c6b28d511aba353469f8d2d1a4a302469341e383c6336c0be8cdc83c7078c66f42279a86060c6a241f781ba087469740dd844e08ec0fb81ef03c634046818cfb19de33c46758cdf01ba337211dc2091a21089e1038d1e843b087410482051a2508761038d20841334240018d0a840f345c0bf8d18840b07840fb8d0483c3079c0f08cf483cf07d40f38ce483eb080c0fa8cd68407080c102905720aa32c2102c00b197d080e0e38ccc83ef07840f78cf283c3079c0f08ce283cf07d40f38cd483eb07d40fb905520a632ba0fbc00b197907d60e38cca83df07840f18ce083c3079c0f08cd283cf079c0f7905320a232b20f7c00b1975079e0e38cc883c7078466881e303ce413c8268ca883cf002c65b41e3838e33120f0c1e103c641448278caa83c7002c65c41e1998e071e5e98cc280172f3c65a40098012319c00541bf8012319400541b78012318c00541b58012318400541a78012316c0054007801230e40054005800a2fec0034185800a2fe40034183800a2fdc0034003800a2fd4003400180022fcc001418180022fc4001417f80022fbc001417d80022fb4001417b97aa2f445f3417997a62f3c5f2417797a22f545f14175979e2f4c5f041739792002a0b6cbab001505965d4800a82bf2d340054143956e002a0a0c975000d04fe4b98006827b25c4003413b92de001a09cc96d000d04de4b58006826325a4003412f9282000a094c93f0005048e49e8002824324dc005411f8fb6001a08ec7d7000d046e3ea800682331f4c00341178f9e001a08ac7cd000d044e3d2800282231c74003410f8e36001a086c719000d042e38b800682131c5400341078e26001a082c711000d040e387800682031c3400340ff8e16001a07ec6d5000503ee369800281f31b4400140f78d92001a07ac6c5000d03ce361800681e31b0400340ef8d7e001a076c6bd000d03ae35d800681d31a0c00140dd8d02000a06dc0070cfe001206cc0070cfa001206ac0070cf60012068c0070cf20012067c0070cee0012066c0070cea0012064c0030ce60002063c0030ce20002062c0030cde0002061c0030cda0002060c0030cd6000205fc0030cd2000205ec659001102ee32b80088173193400440b78c4a002205ac623001102ce2ea80088163174c00440af8ba20022056c4d7001102ae1ae8004814f0d5c00240a586aa0012050c3510009027e1a7800481330c840004097863e000204ac31d0001024618d8000811f0c64000408d86260022044c30f0011021e186800881070c2c004407b830a001203cc183000901de0bf800480eb05e4002407182ee0012037c175000901b60b9800480d7050c000406982820002033c13d0001019609d800080c704dc00040618192001202fc0c700090176062800480b703040024059817e001202bc0bd0009015605d800480a302e4002404f816e0012026c07b0001012e03b8000809301d4000404380da0012020c069000900ae032800480530184002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x36e4144426783ce379211dc23b051e0a1c13f8db68477079c6f141ef84e210cc11d826f03de099c22b458b955a2f6220dc45907be05dc357841a879f2a141e7458582ae098a244cf6f1ee20fec244457f83320b6a2bacbdd170a127a2b9c17f0db21b5a03ec17f010a01f2248cb2f05f90f6624883d8828b0604272814d028910660bf841887f305f420d403b80760fe22b7c17f015201f2112c17f044915b60d38a7b15790cb60c0819f02ce0512004c00906590efe5eb8727077d15a60bf835c86bf0d7c5ec4303847e0c0a2b3c847041e363c6c6878f0f1212540938bd68acb1134622844e8897014402f844a8ac70b6c61382de830f06142ae816103f2054c0c34561926600245a18aab1795032e0c180ca8aab001c49d4547800225122a2c1b516a1150e0db8bb08a8306fc32840e381c62f5a249c49317bd14ee2488bde8a671d5c5eb451183061c7a286ca3917b9142651a8bdc82df1f0c0b7432380020c8a282ca3717b9140e00186ca89fb069c55e44f78302051226ec1a709b913c60c287dc89df05fc03e40e581ca2f5a06fc0df17ad03860708bd6805b05f40164073800601ca276c1810f4d0c5e003831689b706fc5e244d980122f2a26bc77917b1134e0bf86d689a31df45ec44cf8ee62f62266c77b17b1132e3ba8bd889931ddc5ec42818012197213ac8b50631082614082751b2e36640e38d791afe35a46a8820884eb09d426484cb04ea35441048d6b1aa609c4219823b04de07bc22b826719d22ffc67544cb84ea35946b48d51041113266b18d691aa20822262c61702d6080a25fc4ab061d12f670888411c2512ee27581748973002432e44b382fa25fc3588686896329ec5418bea895f2c6c64d8b1288af115c67e43bd877a407a256c3bd203909d613a8d84847708ec6944433886634da252cbdd12aa2a6c51944a384c2307413244a18b7e16cc5f4449f97ba12ac4aa8a3a80f7055403d8262878b3cac1e28f2c8937398c45d8e6489333dbc5388f70892f398c4608e64892b213c10b817b000a05e2247ce9f047e3a72246ce711cc6399461b448b9e5627a4796448994fa2faa243c37f01522292242c48b17bd120e5808b0316e10b1e16385e4885b0b2c216817a89032e0c5bf8bea88fb1244624848a88eb0c845f58b7f16e911ce5a083df162511c65368a6917d511be195855b0a5111765eb80e517fa038a22dc70105ad11663f487ef02ed08fe4988bd8847b08fc11e817487e7066416d427994e22f72102c7fd0ffe05da101c5c307e507de0be868683eb1fe43f9817683c325f459389ac81bb01ac04c8174801707d422c81e10406081c6df82050016354406e8d5904f2071c6b6400b84f2071c0fb8d711b0e002c6d0445983ce37a20facdfb1bf211640fa8dea88b3081c6dd828b05260a0e0f38de6840f0a0c22c82751b0e081c0fb8d7288b3367413a8d831af109d61038d6f1aa208260f18d54840f078c06e8d5a83c709d422c845b040e082422b81e288b708ec6954459886634e222bccf90d6e33ea22aceab000e3ab2220cee7000a3ba221fcef513023bda21ecbd91f362ab47ce44379fe62cc47fa4277a07606fc81e4227a086002482241f781ba357c113843303ee34f206ec277086e08ec06e4437886634ea11dcd2504762f5c0498d26886b3b6c1a68ed8857b398c15e8e64886734cc1bf8d3488633c9479b8f391e563cb478f8c4f1e2d10be34789a4885b253c4d6442b952e2a445f54429916e22d4165442780020da4193832288472c6c64e8b1488432afc20ecb291631106e391868d0d0d106650386dd0dad105e5ec83ef082b1c843918176882725f4208cb271631103e5ec86f50eea0434455440d97ba1b8c3918a35024605da205cfd90aca3f6a204c82f022a03dc0bd440797ba100c64f8a38880b2f64082810f0ee9100e5188bdc880308645f441159056045441743ff92521f0441543fd97b224a441583290f7e1bd40bd43fb9ede3dc45428bdc87f3085c0e043f796de327c5bb425587c609521facb15190e2c72050c447014211321f9c34b0a910fc65608ac302ed0fbe5ec877702020fb63c1817a87d71d745eb43e182a207e40e44225844a01f21efc987131205da1eec4e30a4e0f6e2ad855d02f10f665568bd887af27dc4fe817a82032f643bb81010ee501c6038807b0a9d0f565198bdc87a70a740bc43d195022a1c0bd43cf950229f4543817b10922faa1e6c55d02a614a21e4c55d02a614aa1e3c3410ab60f0e2a98c210a990f060c2855d02a6083c0c343bf8dba1d5a1ded01920362e2c5ee43b5a042186481143af906631bc41843ad918e2faa1d5c2cb13510ea670b8e2c8543398c1508e64874b1bd445543a398e21df21cfca3b17b90c865ca8320872f17cc131438d97660c4a1c5c313134d0e2680281b5200d0e1e61882da870b05ec1c1c94f14750e065ca8b9906250dfe3818bd886fb3d247ad43718fca2d044be835486df3e9c0d38fa886cf2d0458f4361a04a0d8219ec33d205d0d8619e902c827b042c09e817a86bf2ab4359832886bb1c8436b435b891a2f7a09ec13d027e268a09ec10b02790d665a08b1686af20ec41943559632329c58b4353907620fc5f543519fb2157c7ed434f93ba31cc4ed4349936a27044d34345934a32644d1433da05206dc815432986522f6219bcb2f12fa) (ReplayFast.packedGroup 6 0xa8c3684719869a111c228837f00ae22941ed87c30a991bae45986ea8e2f253c4d6813f073d1c5663689aa8e27162c4eb87098d662f620b9c8b702f622e421486210e121c340b989dc8e0f0dfc383844d0e2305ec1c1ca8107051c3e386817b0dca1414543834d08a11c364a78139073d1c2e20285048e0f1c1c5ee470997ba22dc459817b085a253c5958b23073e29e45f547078dca041428241e192aa0782382c03702f10bce17986e701bd1c0e6c78d8d024f049c09681788de713b40bb46f1868e0f0a377c2f70b820a022d8c5b10b32165a376c1770f5613b2375c8b917d503de7b38f7881df03dc077883480ff01fc27746e99e6e3f147a38fbb1eae0a8c7b38f791f0d056e6d9815b1b61102606880cd01de1022370c2a31f751b6e0298638816302c45f446d7859605ec4ad89dc8dab116458a46d38f862292368c6071f761b34367cfc51fa23f7a366c389054e0cf421e828b06c2123a365c54f0d93155c5f446c787660edc24246c5916e05ea361c10709951b0617b8be88d7f0ddc1b9823c8d7b2f7c29d8c4b06b51aee7208e568d731a1c64b869c8d4b1a5c349469d8d562d044ec4693965e1a264d38c9113511a1e3558b4113ad1a1645b88aa8d070b2c0bd895103c11a0634881768cff155c2da85508cfb1a2c0fb467b8f7e22d44564679964e19de4aa80f3934a03cc4d6438597ba0b0415786e5070919d6157817b129e1432339c7fb05b519c617282de8cbb240c32e466f97ba2e44252466d82ee19440fb466b915a22ac3df86f5059519a6304861916dd199e5648247040a07da313c549088e1f0c1bf8318847308e4313466586fe133a331c34d14c2111a330cb3716462c7232fc8fd0cbb1f8447b465b97ae00dc09680e08cb3071460c81ca8caf06ac0d682548c370b2c461861a8cab08cc118861e8ca71a3c0fb46518fea1fc40bb464f832a05d2326c94712b2151a325cb3b107e20ba324c2ed05c5191e4e989d7026e1022322c69103ed190e27284e302e908961f382248c831fdc5a08b12898b05ac30b84c513b6275c1a685c70a9118fe47e863d8fda23da2b9c6f10ae518ee11582290c3d087610e8bd6897713a425d4639806206340164637868e0c8a31ac153039118ce5eb808501bd18c62d681570c5f070461281c28c5b072c315c1f903fa05e2314c7ed165e108a313c2ed03160b8a112c0a9010a0892312cb85157e2dc2311c72b09a5188654d8bdc8c3f0de41bd81748c3b2b1456381768c370c4c45e82ca8c2b3dec7b18f4d1ea5183e2ac86030aa516867a88f608b273cbc7a145919e0e3c6a22acf071e4110fe22a843e8b1f39a473e44d59cd23a0a256c40d1ca5125671e8e5288af38f472c4285850a38b20f3c1e71c0d10d66f78e06852b079c70042879bde3802137c43504de0a1c14a8ece886b10d4784426f88ae09bc2d08e9288af10dc2c98e7e886f105c2c88e6a882f10342c78e54881b103422b8e3e881b0a1421b8e2e851b036406a840517b20fbc390841702521032142c27b051a386213dc1e7050a380a0f3c27b03ce37c223cc58b155d10ce423820f09290d7650686db02fe219437e835c837f24440df8a97166a2e3c5e243bd97822ac2184cbc115150c1e18483068553135423c413589aa04d210fc649043d078e0f184ac8477078c6bf823b0866365213dc1e304f60aa46c0438987120ef2306cfd51fc9182e7eb8fe28c0f3f547f146059f7a3f2a2fecfbd1f9117ee7c582a48bf33db47bf45f59ed63dfa2f8cf6d1ef917be7b58f7c8bd73d247ae45df9e963d6a2eecf271e75176e7948f3a8bb33ca479e45d785223c4a125ce8904951756745824a8ba7398473a45d19cbe39d22e6ce611ced172e71a8e488b5338dc725426784ce38922d2c2671c45002e711800b1c1912b66bf827a83c712b40f18d56895b354c6b54227a066089a247d031044d0a4e8199036851740c481b4207840e382a141c2071c11099e103800b1c1d08261338df2840f123c1418293051608241038dbc891f099c6fb444184ce37d2113d035044d0cf6813833c877b40541de443da02212b21c4cfef07110a9e7f582a6854b3e6415242a39f2e0a8a1b7cf9506de10f47d0436f86de3eb2148ced705210a3e76a828e85133b44144443f9d9a0a1a21ac295087e110476584351db911062208eea887f10fc77c424b9d36092a13fce9904fd09c674a827088ab3a4413742958b420a5422a8e8f091e3a8222ac4551d5d168673d85939cce1646728858f9c76115e71584379c2a0a366ff828583ce37b213dcd930475079e21981e7051a0a146da8d9104f5079e0f38de0886735f4154cd531acd07be67581ee84ef33a40f742278552089c13b9040844f089c82442a9855210cc13b903e8867089c82343898712400c21b8ffa87130e2480642a7854e400421b8ff8854f0e2480542a5854a10f47d242a586de3ec2151c2a3087a3e8a151c36f1f5d0a4614882a3086a3b92151c4411de50a4621f8f00851f0a3c14884351dc50a462208ef0851f10fc77f428985120a3c21a8ee0851f11047774289887e3bf2143c287051210d476f428988823bb2143c43f1df5092e1258287091e3aa2143c4551d6d09fe153827f091e3a9a13fc4551d6909c61528271091e3a92138c4551d6509be151826f091e3a8a137c4551d61099e13382910412))) (q (ReplayFast.packedGroup 6 0x3ecc7148f811e8239e4746822d045208ac807861f1fce002c1148bdf0b160c54115861f0c3212a424e818b0dde0b7417386c90de21d2c01287410eb1002e6fe873f0e82002c6f5815b04120a0c7028e1f1c3638cc71885a91c8e396c2e6824b0bae17741be827506fe198c088811b17b109d63df8ffd076a1cd42458f031c9a3c5c3418275063226e471c88c503c239047318fbf1cae39c47368e851d0209fc138828f05123c3c7858f1f08623d1c162473388b21cca3acc1d90cb1046e63886fb03ea0452088cac905ad032e5ef84a70c422f740b68f5f1e82032c18a811117be032c18a8bdd02362d4c5aa8b85045208ac2ff861f0dd20fd208dcbdf01960c5425386210e763c0c0b68fb31c523e0473c811b084a3efc3ac8b410c322f7c06586ef095212740c582dd05ce2f6436483c3069a1acc4e947599bfa2d04746822d045208ac807861f0e8237ac0ad8209050638141338e211c6616a437041118ebe2e141168229045617fc80786e90c3e04445a08b7d17021d8c30d89e313ae1acc5ec411187a210b45a087691fce2f7c5ee8b891d1a2e147df8e3920461cd4253848b0e763d347818e4d1e2e3ecc7148f811cf23ff43b58bdd16fa2e043b18bd90dea22ac452810d022222fc3ac83130ec227722b6c10d117e0c4c2b68bea8ed737f43a08deb02b608241418e0504ce38842e58e331c8a396c2e6824b0bae17741be85ef0bf617f47388e8504fe0a3c7878f231e6e3d1c7ab8f671ef23e1c1518fbb1f8a1cf23b4ce63119239923b0c7c3069a1d5a3afc22d0e391ba65978b3102ae1494048874b004e00940e146e18dc22f741e88fe71ffa0ed439a848b1e9a3d7c7268f171e8222343a18e651c721ba2370c6e10eb72f74165817b0e1a27721e8cf6f07a23dc23a1c61917ba1c3c4ee89d305962074372872f131e0f52370c43b0632151608280ff0a0910ee08881090a09047e2f98bdd07aa14144ab8a870a4e090417d411b876a2f7c18a8bdd0e6a129c245873b1e9a3c0c7af8e4d1e2e3ecc7148f811e8239e408d8b410c322f7c37784a9093a062c16e82e717b21b241e1834d0d66274a08dcdfd16821cfc3df8ffd001610ec1bf804d045a22bc13a900f0236231408e811f1c7236cc73182571d1a08a42e582830fca187c2e88e1f1bd63f9c1258e330412175c7228e050bba396c70d837d1ce238c47428e4104fe395c1478e6d1e1e3a0479182711e6e0a247a38f0b1eae3c7c7b38f330bf23d142fd86151f0e0a8c7dd86050e7a3f147df8abf12aa2c9c571443b8c32198c4e986b317b10d3e22c872e858b3d5c7998f671e8a07ae2fc86150bf61b82065cbd90ed22f7c5ec8bdd17322e540f58b81058a2e545cc8bd9019622741a7861908f6130c254849d0a8a171c0c5875e869f2d0435987130e8620b2065cbd9069e186423d84c3095212742a285c701961d121a7cb410d661a0a162cb410d661d8438941eb97be2f64310843b0df61bd444e834f0eb6186423d84c3095212742a287450b8e0b1417386c90de215443a581eb006200b23adcb410d6620ac41687fb0fca07d442380010eb6196221dcbdf17b218843b586190a8a171c21d87448ed72d04359871309961a0c35a82ca8ed31da43b58bdd16fa2e043b18b410c36278c389476b96821acc389840f05951da6116871c8ecf055c29547659156045c4524763967a00223b0c2cb06261e2c37a84ca8ebf0b7417386c90de215443a581eb006200b23aecb2f16291d6e018874a869f2f74165817b0e1a0d3a398cbb316e11ad6083870a8d071efc457811d105915d61cf810b07a910ee23d84c30952127417386c90de215443a581eb0c71109625386210d0615d408584a481970f1c0c282c505ce1b241e186f10aa210ec212874b0f8607ac457802d118a035c069802f019605e22a2c61917b211ec26184a9093a062c16e82e70d920f0c378834d0e96274c35a863889fb0d1c2a442e98f7e09d216bc9490a8d05b65ee8bdf02da2e6c2c58bd90e621c041578a6712b605ec359840e82db14ec0b68aa717b105b63108b9b0eb62e145c08b7d045a17fc0b68bd916fa2e043108b9b08b61cc438087c3055e22ac533895b188e05ec08688bf0eae1d644e68b3d166e2fac0d389e313b62af44ad82e882db05b45a082af0dae002437c815705ae22ac0868109117e143418989570e9213f42928527102e2fac59885448eb72e6c116871c8d971d5c36545458abe15123acc621093a00240c5831305ba13f417b8beb036a1d523abc6030ab21532370c5fd1f0e1cf43708fc48eab12a45f4818b05ce0b723a9c95701e51d461bb837302e91d3611a823702e91d2e114822b02e91d264eb8c9713b11d1e35489d68e8b062c16e474390860c4a3a0cb2f06e11cfe70888471c251ba62e88e450496396c2eb8e710bba3a141be827f0bde0a3c2fd8f0f0bfa3c8c374873d9f9a0d443038fd11fbe1b3239dcf8f0c423e4239acec712ae3b22397c735162d186e5a080d50f7e22b445e811d023e186c5f58b230a890e3608888aa82db2d045cd80090e3a1cbc3df86ff115a05b445e811d106607d4564895d16de0e344ee46c98ab21b2239bc62107091cd65af8b188e671ea4276472f8e5e0b5a398cb9b0e02116c397c11711551c7e5ab8b188e3b2dd46538b728e3703b441946d18bf218542fd8f870bfa) (q (ReplayFast.packedGroup 6 0x8d411b834e80c7002c5ef8bdd095212740318b85044217fc2b182db05be19c4178867316822f64359882b0f86185c36482a90aa216241aa40638016188403182210015018e338856305b60b7c03185630ce62d045ec8aa70d66275c323811513ce1bdc36182c080c70bc43398bd90d662d0441587c3022a185c5a08bdf0c4212a424e8063168212a424e858b13a60d3403d4063862a165401383550326018a04ac1750122149203dc6c90a99018e30b8bdd0d92153404a834d02ea276405482cb131e1594543839e80172f7c005807b00c62f7c114822b069d018e2b182db05be19cc260831517ba2e245c285ff00c6020c26084a70c420b14254849d069602dc2ad85590aba1b24308849d0952020c2508bdd02e6152422384510c4e01940b78055119223140b840b786ea17fc1548b4102b501ee0058bdf00f6000c05b85630ce6032c38e86090369116e464817a858b000c0ab825f058a109604583da86672f744ab8bcf06650aa6598876680c7128c131808500c61d420b9c4a9093a05cc2df83b107420aa42a6855b0aba1b240448087077a05e4041807301ae128a1dec08b0562128a1a7c4c10ea20c52154c7c308b62f620b9c5490f86116c5ec40f19c22213c70940cb80062e6c260834b0c32111c228805707b615345a087c30e3620aa05bcbdf09820c5435f871d17360d2c30c844708a2013402b875107b6019c2a6407b80162f7c310849d01e2158c16d80cb0b8a05cc24e80b70cf622d45cd84c1069601ea05bc73709820d2c13a8bdd088e11442a485530c4e015c032807502de02dc05588b702e105ce0b9834f17be2e6c260834b0c320c542a4862700ca23141548750869f1c7430481b482e705cc5ee8b9b09820d2c30c844708a215242a9862700ae019403a816f016e02ac21d817082e71c740b984c106961824223854906fe1b4a154c085094509d630c86090e3905c60b8817b05522a0423b417397ba0abc1cf894f02f61be421d88aa823f38e4720411b8412381470d8e1d1c22384c14381b10ace09dc0f140f180162f7c260831506ee0dcc3a540cb80161b1c065800b17be130418a837706e61d2a065c5630ce603c41a586190a921f0c06540f18e3a18240da40cb8e1220aa03dc6190c4d002e065800b16822f7c5ee8b89170a129c4f38157000617fc31084a9093a047c03d8bdf17ba2e1425389e702ae17fc31084a9093a158c3a28bd905ee0b9c35489d70b160c5437480f312ae1b24293407b8d561ae4343869d0b160c540788b310dd214ac292825f00f6029c13a40f18d4a000c07989a712ae00fc07885250a4e20bc2d387fb0e320b7432c8559017605ca005c0cb17ba2e242ff8b8516fa2e04310800b0ac60b6c3fd8b410236050c1a78b410b161c4c0048bd913ca0b2c2b6866a869f0c542ca802702ae064c12f808502ea02442928b3102b50b16295852716621d4a13ac08b02f105ce0438be882b71c7c58b41438f7e22b408e883282372d4c5aa857f1625032e5a08bdf0196055c08f871d045a18240da40cb80160b145ef800b0ac60b6c3fd8dfd019610947df8bdd07a23a347fe84a709163c5c72687350c421cec7a68f031f6638a47c08f411cf22e6c5cc8f5f076a18640a183150b2a3f9c3a0872f1bd6056c10482831c0a099c7108e330b5209d45ef84a70e8218845cd81430c322e645ee81730e0e22bc387874302361b941ea898f13b21c2213ace391c8a396c2e6824b0bae17741be85ef0bf617f40da900f0dc21cf408d8fc50ed23eec73882a31d0a3e1c13f8f79051e3d9c7878274858b1c7430481b4823f2f7425389e70d4a188400184a9093a2e6c30c82c50e8a0bdc1738bd9023e1aa44ec42c58d561a74389834d0cc6114402b83db0a9a1f0c416882b01e2213c3fd89a71662072213acf571e463cdc7a341b58bda17920a1c58b0eb62f6437a86b30d6a132a08fc6c9069a18641e140cb819e002c5a0856305b61fec08a86b317b1002e5ef84a70c422f740b68f5f1e82032c2c583150016047c5c2822d045208ac2ff900f0c3e1ba40a18bdd16fa2e045ec8aab1546186a0a1c3d1085a2d043b48fe717be2f745c48e8d170a3efc71c90230e6a129c245873b1e9a3c0c7268f171f6638a47c08e791ffa1dac5ee8b7d170212740c582dd17b20bdc6388aab15461bd445588a5117e2fac18981b513b21d843aa411f8ebe002e5ef80cb0b160c545ee800b16a62d545c28229045617fc30f86e907e9002e5a08bdf02da032c005842517ba0f441da8b990b160c5439a84a70916188439d8f4d1e063d7c78b8e291f023d040a184250c32162c3108bdd095212740c586ef045208ac16e861f05ce2f643648c7107861bc41a6874b0222276401282cb08761bd418c87c30cfe15445f481d70be6047c32c86e90db20d3a0a1cdfd045208ac30f87411bd6056c10482831c0a099c7108e330b52046c21d85451fce08b48078e8d1ffa3efc7268fb31cf2399418c85d10496175c2ee837d0bde17ec2fe873d1f8a3eec1518f871ef23d9c7ab8f471e6e3c8c787828f04fe3a147388e5b1c8a391c71c8e3104a2386c3748e1310221cba08dcbdf094e18845ee82cb02f6253c38682ab073e26ac4ec874f028600fc35986b104b611e41de869e80172d045ef84a717ba18642c583150e6a122c310873b1e9a3c0c7af8e4d1e2e) (ReplayFast.packedGroup 6 0x23f40e2415d82ba065427b481589163cca09fc9ad01e604fa33cc955164e26b433c813f827e05ea407c0df00b203820b6c91f02d9203654c8bdc8f033844709820f042e05e21f6c78107d913265ec84c918f21332404c7c30a99200e35984c89003057427b47fd815605e232fc9250cbd1fc62ad832b0a451fae02e805904b91dde0ab873d806a1cee0cb81c28e37071c6bc45c58e5a1fac35786448b3306140bd429597ba1c6c28442858eea37f45eb85c51aca0a541d48763050909de13b873b0eee3ce47a38f330b311b3613b873c8bf709dc36644418e7617ea1b7c73b06dd10fe3ba844084df1cd421f41ef8eea1cd40f7826f1e410a2639a8288886f1dd40f784371d050a3e39a828e8baf1cd42eb42838eea0a0a104c7750411079e0f7877503cd081e3ba8206895b1dd40f784ac882f1dd40f784168fdf07bc3ba82948fd307bc3ba84371cf91f9e3ba81ef050909ee3ba81ef04f5071e3ba81ef038d10363ba81ef081a39622e5c2670b9516a613385a8871309dc1c442a784ee0a9a302c7770c0917f63bb85fc85471cec15142a58e763e3415247e18eee3ee23eec7771f75136e54e84da8fb72f5c24e80e28fb3255c5ee47d78e4e1ca412347d582d213da3e9c17504aa0d1c22347d191fe1eda3e7c1c3008207220cfc19f034605d22c0c58116620d523e6c7230ff207da3e5cbdd02ee1e9c4a483d48f931c8c3fc86528f8f06ac0d681748f8b130418a47b98332070a3dbc9250fee23da3d4c509192214123d3ca05140e05da318c03d0c6100ce5eb84a70066037a3d2ce6305763992234c46108d22fa23d1cbbb0ac51e861b4836d02e91e7e4358b9b16dd1e760c982da8f372eec320447d88fa2f7a3c4cd8f0f1236323c8c92510690a76045829d04c91e360ab803d0b5a07321e2c3c51e3e3c0c785478b924621a40f14787840a2c4a3c2c97b12fe05da36acb2f0da91dfe54c8bd717be315425f477d92fa2c623bdcbdf06d61de6253831d863a0c3a2d2cb271639099e3ba85a504ce0b146fe42678506099a3bbcfb3159a3ed23bacdb102b236ca13bcb411ff907be0f785c517ae1a6c13b47358e6a2f723b9ca9f17ad19d633a8bdc809f014402780e28ee315242a680bd0d911dbe0cc876d8b72165a3b5cbd70062037a3b1c4bd1bd51d86018859f0ebf055c0e1475b8f7e211c41940fb832e1d4a07cc0fb01f2133a023c047005e00b22e3c5c70b762c5a31ac1f90c691a764f3869c8eab171c2dd8b1c8e2f1c5c5ee4753806200b23a1c4d701d6133a39bcb9b0e391cc65cd861908a11a1637a86848e5f1e143c38bea8e3f2f643c086f509a11c6e63b839e87df2f640bd86a907dd1c665a086b303ea191a38acbd90f021bd426b4045805e0114016470f8b76165a154cb2705511c364d589ad0d362cc40e145698df615a2385cb990ec51c1e2608b410e251bb65888b0b16dd1ba65a086b313a504ee4d3813b13491b8634d81970059056e0bb81f50f76056a369c03500591b465ec87010651045e08b882c8d970f6c182407f813a01fa300c6010bce1792363c78d0f162faa361c16f0e151afe0cc82dc8d732f7c1ba86b589821212331c8390f7e20d2313c07902f116667a28f591ece1b4212bc7c304ad11e638a89ac8137026c03f44398b322fa21b8c103021a132a18ccb970ec507ae41c817a82db20ec417400b801614ec2c5816d0d7a158c339835b16822f64359864713ae0b6c5ec86b302de1014339859516820d544c9898f0a1905be08380ff099505b61108bdf00160d6c1c8800b0d7a14ec21c8b410e260c6478b858b06b63e3c2e28d5113ce05b47af8bdd09163c0c5ec86b31bfa39346bc8e8d1f6638a47c08bdf1cf21cd45c28b891c7217fc1168229045605bc374900f0c3e071c14183711fce11041338deb1c0a172c1438e211c3a38cc7188e451c82396c72b85cd1ce6092c74285d704fe177423c8b411ffa39341a781ea88f30b2c2078b5316aa0fd221ccbdf00160c6429d84c3096a0d6c21c82290456187c3a0443983160b741738439004a17fc0ab874b01222f745c285250a4e16ac36444398cb2075c0e78157038616ac365843908f1186e0b0855d060907ae2458f031e821cd45c28b89051e3efc71c8f0f1c823c8c72b8f371cda3d1c74085eb03d50d3e73188c51cc90c66005853b17b21af42c5835b069e2d0438986b313a62f643598b410b1627944f183190f7e0454341882d0ff61f943f987f90df6211c421811d02ee091c32c88ad00020094190823d0e610c661658183081e1bd41af84cb021a1e3c30c834d063203843e1854d006e0f6a1d2c1d70cb10d3e005853b17b21af42c5822d0e3a18645a0834f03160b7211dc2cb08520e920f1c6fb1149071e0f181c704750e461b683690e950d3e35981f303da0d3c4e9438f871e0e440e145c584ee00fc0f741eb83d609c47a282891e660ed67858f1e83d70ed47ac8f6703d512860c5807a88f319640ab81cf03ae070c2a885ab0d9111de487825888a72c445858b70869f0d342a442c59c22080470941719ede11b47b8407b82f218ac01b865880c7279c35c400b97be002c031807b098205c418a41738c2e0d2c2238c5908a505c630b86710952127416f82f10d9202dc0b482250ea105be6d981591b61056e12386ec819717cc25040b78a9a310c2a8407b97be)))) (q (q (ReplayFast.packedGroup 6 0x2d42944a09959a1c3a4ffc2a11c9927ee353884f12d127e67378e39092927de35981010c8d0ace1598be893e31acc5a0882e8d431a8433e44d589aa09c24f7c7c3105527ae01e89ea93db2cc458a49eb829a27a62d681c293bf2c9c55f8b148c7f248c42b863e80ef01e403b81ca93ab220c78b49d3a042186481145a9938638cc2d4448d9cba12324e6c7c30c3202da4e2c2bb056e05e24e1ce27045e38a24e0cbdf094e0d6a4decf2b13ee3cb24dcc52d183a14a24c9ca991325193e4128fd0833b0674327458f8b1e09ba4dac44f182611423cccd8f1b1a1e643cb8bea9353354438d49419c86395c4a0499f90be3c8a3b3c59f0ecd260e4c1898502ed26760ba80a9088d26565ee830f062a2a6c472839e93271a3c4d5498d812614223a1c2af1482292c3a144b797be12dc4c5c49d061d25e611683f28e7700c439d459988ce2a042cc497784ea0c7a4bac03f007a26aa4b9c611050100ee01d817892e309c47368e808bbf13542c7827104de230c78685db0862177a4b7c6ab109e140a479c1590385177e7a385df1eae17bc7b384411ef223cc366490984420b822fdc7bf108e20b213fcbdd0dce0f520b4c169028909c6746827084973a342e68e5d049639c42eb8e850bba09fc1be885f0bde3c8c2208f370c0e3d1c48485fa84df3a34137496d9d1a09fa2eace8d0ba925ae746824a87ab2f745c483d48b3316640bc49698fee2494417433986720c8a3ddcb4103ea2c7a036c06f00da072208cc7bb09da046441b4967806e085c0e24877968221da4b2c45100ae111a4b1c6090c322dda4b0c25502ea187c31b46cf9e163c9421885d91e8e177c7ab85ef1ece11047bc860705461b3c2fd495f81920314359881c8f672b0c3d9495b82aa1574295495789323d7a08fce71091a126c08f495182e20f4400183da929721ac5dc8b9916e91a5e165842d0d2e1a22085c10b1442287409f49478bda18241f2822d0bc925165988acf159a1492454c6ab1151250e3598925022925061508e6c927f24a45ec489981a2036433a483d8d5620f4417429f853e2f72411c00502f51ec6430865e8de7226444d407580ea154a160c6fd099d0a7e41182c08183030406287df0f621f043794299853e0a645f4493d8ff60b6a3dac86310ca05da278c7b5116a20e4278493b8f8213b239ac94f14f21432103c735040e24e47024207840e387a49cce111c2630b46fe47d59e82239479f47298e52194a379c61d0de51e563c7879502f5088e11184f50fa900ae01f81ca805300ac01481ca926f08fc16e8922926b12a424e8be886770cec19149318e561cb40bb492d83fe07ec5f4491f8dba134a48acb1d190a2c4a488c1a505c5080e10185c30696243662e854a92133d5c7ef8f671fa224167bc88f385462092475cdeb086a386c70e82c51bfa0a1a1c3c38705b9239e3a582da903b07d4415463d9776248c392863c87772eec10289230e4a23da1c9c39307750c6e5a0831a8273048c5ee881d170a04e441183d491cb0fa45ef43f981860fe2471c69b1349151e3d385468da32f6455386d087f311641fc48df8bfe236a46ece63056e39922e9cb8511b517362e985cd1cc6399472d8c371c990d0e008801704aa0d0c260844691b72dc46468b788fbb1cac3968246865b053c19646059af235440e3456d97be0f8c3e242a5918e15b2020c5290392070c02083da85130a94302427184e20a22141c2831c3d1cd61038e208c0b1f7430242918fba3f1a147c28f0e6a0a4478a48c3851e3c4242fc28f1e1d21265ee83d1109a2124244463b8c76097a3e8c3f11185151e06385468eeb1d2c16f46498e4a1f4208dcd510eea046a0aec1a50c91002659f8008828f051c0ae482997be13041b184928223260c088471389821c4a339c7f70ce5188e42f86df0c451f264c287c88ad71a44414440b9fb23f6c205856a8f531ea45ee48d9846e0f9c2b74319954a0c62213c4e307c60d1c2134435887e10d246bc955164e269246acb8916e9234e27984f502e923464308b70919f1a544d5465d924221ac32e42a39f0e0a8a169cacb05a52336359882a9197014c01648c382ee07d43e088590f6523061238b6e917b248432348bb94022e2442e87368f671ecc27647c98d5a1f223e6c6ad0f9922c6374895d0e3122a641e88308bfb08fc16f4441888217f244fc03f01c909ee13d87e707520b146fe489b97ae022c22e47e19eea0dbe3f08f8506dd226602c805d04c107ae41e81ea9123248c47b488f8042007c3818bd70f122f62445cf2b13d23cb22a3c3f1129a151a441cf2b189e3cb2440c6b313ad21fe0e58c0103911be637c88c910fb22ac64088a890f715740b180b690f3064c0cb817490ef07d4589412b8d92049409583da80b7097c02d826290eb393424d88679cae39b242dc8a918f222b2367c7dd0d9d215601b81fd03990026499800887a70a6c1e9485390721efc419483f96722cfc23844979cc6399424b88cb17d510e62cd8438891b39cc2468e4d1cad03be4d3813b01de05ea41dc4f30c6d1f8e01681748d1b1ac43f1868d03ed20d61a7876902f515ae2b58be890531f8c259482788d60bea10ac211042a2fa2412c7dd1f89208e371817a843b16ec2a8409381260872410c00308ce05e240fc14f04bd20765ee894d170a0e7a40dcb2f163d00e601c8178902f) (q (ReplayFast.packedGroup 6 0xc72234c46908912aee0cb81931339166623685989573386c20c4ab7962e328c5894ab181e220d2058c5ad02ae14a429c85370a4a17dc1e68777084e1d2c55082e10f9e21fc55880bd0ffa021c25a80b0956b1e8431b4ab3832605a24cec25513392ac62138aaf84aa2ab63a580f4954b2b3429888db0bfe148a550c53d0a6a26e22e9cabf0ba52a7e2198e12953b12d424e853a95273ccc2f14a8f811609723bcc3630ef12a360c287949517390c12546b58d6a2f7a542c03f007a269253bcf6f1ee2289423584630429214e54c88528aef15dc7ed4a758752390a539c4af14e3251458b4a6b8b4a2c74598852494cf24944664a6584421612531c3a9092929864fc8e6d07521e943c04a5f9ede3dc40b8859894bb2a640c58b2712aa055c52a81cb0d360d1252dcf0d1e3d1666543859894b32a64165817b129e1c32059cf330bc63d4a057c0af016607221cec5ad073a070a1e5cf2b07963cb252bc6a71059048e0ab8659039221fc5988b1915321a6c0fa8123134929560c5887e94a72584002883494a3384470987810306088a527cf5f1cb6047c742896d10be395c73685db1e463a0479b827106463c2c2f58f1f04ed27e67218e4d10ea395c4fc4a499d0209c2523c01f004623743c08e6d148b0ea47218e568ffb11444b287fc9487358c5eb8bd91af21e24256457996622c722bbc5770af205e2429c2cb10a501060ab8040884b03845eb8037084a038a18ec31d17bd28fe4aa8b850ae928f647c8901102e2fac0db892c8cdf24c40bb86af03ed15ce3f6881a893f1cac2b9410b894e2c9c5c8866f093e1b7c4c1810a90cb05dc37ec6fd0c450b065ec88650d662a9c1604a3b9262040251cc4a90a8128de2548be88b2716442c9498b896a262a468cb8911a128b612383f68e432f643598c7d154e28b439088b0945b1bdc26547b197761ec21adc35b18aa28b251ac14f09ed28ce5be871c903725f440d463d90d618f220dc17d0835247e3e084ec90d321a448f47159bfa1c52518c58b17b207d4359892906be0ffc37a83df0e3128be117886b05b51a1e204868686b72a7c1ad47b38fe61f043d9491f8dfe247a38ac7e90e2928b654f830e94571b4c016869b14532a644aa89a4944f162c2b24a2582e205e4510cf6f08ce3dc250ecb2712fa2c7a38ac3a90ec609ea26ccaa909b10fbe38a83ee90433dbc7b8817110420f422b4c6dd0ad1088e423884f02f5052e0a5822292c3398c4e28e6490cb0f7c50e40f5829613da075c0eb01ea20ba077cbdf01de2f62429c6890d2a10b23adc75b10a60722371c1570a6503be077822f10ca160c2bd8589168a055c11582290a6624dc3718a210b1224dc2c388e5140e281418a858b12fa289a371c45312c228a40be86dd0dc631dc12385bb11b627c45878afd0d6628941ff811502ee10b434a82f894532194077822f0af6160c0ab8533045208ac5a2845312c215a40be85bb0d660ffc54c87ca944f16ec38c86f506bd28960ab8777006a288e42081cc9443160c2bd85870b121db2077c0ef0b120b6a08ecaa313ad045e08e8116943f095418a4a1d8d662a9c08088b08f8b23943e2443b855610ec0bd4a1b8f921f2a50cca990f95219650c8bde90c7218c43287ca9433160c4a349dd829a1ee24bac9750385274e0ac81c89387276463889dc90e31ac441547d58d5e194a21ec2e705b90d8621e83608bcf179c2f48be881df03bc3928bd88a6717fc5c2852481df03bc47f8861143103be5dd87d501de240c29940ef977603bc5028a07040a1f540ab8bdf0af616240e1869b0392280464f88e50b06161c5a289d30bda21c4299890711f6270c1ce835a938724843ad89c3157e2c2457b80410d12060c16549d38a4a2afc593897d163d270e5dd85830af616241fb8b951732258c4be8367062614a402087070a6e2592438c5830af6161c2c4870e8fab03bc502832f10e2281c10283df0d62194a2efc9d30faa3f9c22b84951cda177a38dcd510e351b3e3ea89d30d9d09ee4e18d5104f5092e3ea89d304951b364e986cc84ef1f544e98276850b35444e182848fdf274c36645938faa164a0f7c9c31aa23a340f744379aa2270c21b45eb8faa17aa1bec7d506f9079e6a881e6895b35444e184ac882f35444e184168fd335443f747e79aa2270c3f447d39aa2270c3f341c79aa2071a1d4c9c3075110364e18d510819172e4e185ca84cf270c1338e351c950cf64e9833c86c3274c1b045e38faa3d12297c9c31c6510664e18e3086471f547a340ef97be055c2bd85891436240c0e188fb120e2eec2c18a990d3621ac07783230bfe17b42298b7516e218945848af70a5214d42598737172a252c123831302fe1064383868904520dfc01a87d28647160c2bd85870a4a0c8c4aa8b27006a0d12077c1570af6162448181c30d362a643e781c91776160c2c38b45143a282455f8b0915ee2c2c50585290a4a010429c85ff030605145ba84b3048e05fc20c89611242227401a875b01dd0c8e292852f0c4a178c119823102ea14dc1914081813a02042774a1d942e14bc02d83da943721ac50ccbbb0a65285e2ff85ed16e128560fd81c886cf1fdc5938bbb157e25f41b345338f6e2f6226bca990d3614ca1d1c3a309ad283e16587488d8b22d43624a0d829a13da505c1570bda149205acaa70dd102c629480b10a4a) (ReplayFast.packedGroup 6 0x2f620f9c7f7000d075e0ab85ab0bee1492095c5f30ab2149a091cb45159a1fdc257411b97ae055c0e48a15025624b2076c7d717b225f43ea8a6a815b27e41508e6c805f2eec5a28abf0fee12ba016c62b125a12d44b240079ebe37ac10482070a5e16a45a28e79000e1fec0cb8193031600b47df8157015a2f7c12a8947201e03b45a280070ff600b40568bdf128e403c0ab8fbf12fa16042948aa11f9a3d342ad8537168a1fec0c58193032e09544be835516462cac7c083511bfa39e47af8deb0412081c29785a91fce2f646bc8605158e2ad4494811b050e11f44b28447095e1064781878106fe2edc72383a91c8600bc78b848b0d66045419489511546125c12540ed97ae1c6c47584191c8e17344b5897d0916160429483cd1e9a156c3818f8117ae39e45ec8d7912521acc142800b10560454721885d112622244a8848d1c7239347328e8512da0a3c2ef40b197ae055c2df84c115a600dc0e0821500861092057c7c112bd02b65a280070ff6065c0c5802d06a23efc6fe8e790c861384115900f17be3e0416f823f17b21814056853f0a7a2d1400387fb032e00b4321822b05be08fc270900f09c60d447df8e791e9a00bc2458f170326065c5ef82551f02062c6fe87fb17b2181456086b3157611f408a8e4d1e0617e2056cbd7044a39340178f1709161acc08a8f4d0bf23c0c01e84a70c6500be5ef8193032e095426083b3062900b655f8412800f39e401682db070e0b74117822d045608a4726823f017a07cc8078bdf000e3efc058835102ae3c0c0768f1712fa122c01780ed09163c5c01682db045a001c7e68bdf045602c478183511f7e37ac10482dd03e6381480783871c9a39e4103852f0b523f9c7c080ad058a386c3028419050e3d3472383a90bf21734721834f03ad02b673c8007070e2f7c16d822d201e055c05782dd005a08ac0588f031f0203b42458f17017a39345a285c90b9e0c1c1288b31015a2ad45ec40ad92fa0b6c1c3822f05ba0d543fc8bd9060615a4056808702460442128c15706a23efc0f987cf1e9a291c302402f97ae1c6c7c0800b04aa3d34018873b0cb216ac01741d792d6175c527413d9ede3dc4231846b17d103b601682db17be08ac11487510c6e03b45ef802d05b608ac11487510c6e001c058822d05ba08bc4be85c3047e2d141dc86e1027a2ad45ec413d82ae237c3678afb166201040e4875b03060b2c52c80eb12dd03b64fe8bd6800f2f7c16d822d05ba02f411f8229045e0e1c0168b450c4a2afc5c28bb71766055c5b980af172a09440038955170a055c128822f04ea08a41158b450696170c2608751063a18dc18a877f132a28fc0eb822d170a130411582290ea20c742528955132a0c543bf8b27157e055c11786250dba0b345938b0d130624ec08987ad105620cc35b80ed0dc204f2166cae1134a28ac3df869b0d6e0e6c41641d797ae12dc07d84a90e7600c435b851d0a261964404882d059a10cc15c8826800f25f40eb897d12aa055c05780bd168a2a6452e870d0b920c4c2e78007060e0c0a0ebcbd700160954018865903ae021c2e485cf060e0c0a1cdc8470cb109461c8831d073618da122c03d13d102b618f856903e900b673c85311fb22f7c56f900f11c63efc0ab84e309ca0b6c1c382dd11ce08ac72680bd03e62b3c7818f8115162b7c47181571cf214c47ec900f1f7e138c1c388e705ba07cc05e8e4d015e2d140168bdf15be238c0ab8e790a623f648078fbf09c613941c388e705ba07cc5678f0312fa15e47c08bb3176e02f472682db045628bc0578fcd159a3d7c6f58209040e14bc2d48b451fce1d440238605063a23ac1438f4d0832391c2e68e5b12d6047c2eb8e8512da217c1e583b90dc21b3c5988b230a4607242ff85f70be60914128808716e62fa47318e39172a069c0568e4117d63dbc42589bd0bbd00b678b848b005a009432c81d7010e17242e7830706052a2e5eb871b0e7600c47a685ab0cb227f478b848b005d27f63a883b901f51b363df882c805f3f347af8deb0412081c29785a91fce23ac1438a470bf2106400d873f069e391c53b86cc805b3e040ab8acf1e063d340148a470c0900a60178029005926f670983a88d9f2a6458c82f903ea15a45ec43cb9ebe3cac79689bd079627f452883a913f23a041388a5f0d9d291e6f58209040e14bc47584191c8e0a1c7e68f5f0b523f9c2fc81850e7e0d3c51286cd87522a2a2fccfcd1ebe37ac10482070a5e16a47f388eb050e106472385cd1cb625ac08f85d71d0a17744b6837d10be3c8c79b827706463c7c7ab8f0b1ece09c42fc8e810882291c36688211209238e4be815705b608ac572822b164e25540ab8a9909fe190c39e88e303852b965eb84ff0e76190a0f9c1f31bf929760eb8a5c95c308a41158b8512aa1d4418e856d0e9628fc4ca813f07370e6c39e4adf845a0b6a56dc6c9025704ac212c49d08492b661d4827b0ace384255ac7c914d72b2418f8569048d237e46f8a6a8af32d145668579154902c655a80b095af091c56ac1f5095d2b4e29b85350aba1ff2568c1570a521f3c55083cd0a6e1ff2567c5ad0e792ad60cb819304aa2ad443c4ac789822b065ec86b30b1624a45608ac586be1bd43234ac39d0a25b231bc2290e96095431b4895912a228c38e4ac1930e2624359831f07fe15a41ef4abd8722))) (q (q (ReplayFast.packedGroup 6 0x2afc5c2873710de21b420887fb145d092e36b84e11bd60824103826701d622ec71c8e450b9a393472d900f0dae14c45ef84e71fce3e0424c8dfd1c0a251c0ab84e309ca3d345528523177617fc73c8737045e28bc0cb8879049603ac231424b97ae02144d4846d050e3c0c20c833d1116390408f8e57158602b442f8a490bb63c2c1be843104aa01f422186370496121214fc875053d251e5668b45170a1cdc437886d08221fec51746d78dae06d4505484d8fee2eec3cd88ff0fae1b8236bc0eb0dc61cdc435884d17ae2f7c117886f10da055c39d8983168a0b7c3ce8673047e2f643598aa7022a250436b82550b69213607584628823260c20844e789ce317c2c4857b0dc61cdc117886b05b511c6157884d08e121d64a782948fdf110443a46379f7e3c2c78f8a9310c617c422087ef104a0a8c7bc8f691ea63d322decb1d06aa1fe412342eb83321d8447340eb800e317c07580ef0b0e2f7c0cc8bd705b61d8431b410f8e960b6a075c00701de2f5c3bd8bd9000e139c5dd87f710d6317c2bd86e311b62bdc38e897d0b0e24842de86b30fba250c175831d113a2a6c07584d1085a043c08387a8869f37ac1048e0513520a1c20c8e4d040e391c72d811f04ce17343e986a3104e0a3c2ee837d1f9a217c7918f3704ee14bc78f8f671e1617d422087ef104a0a8c7bc8171144220843c0834f095a135204ec09d09dd24ee01b81c08f1f20d4001896084ff2a6413f45118f1e1442482c5f714710a4e37a88ae82472f646bc8122844f0a4c113458389ce1fdc2c18b31168a25f41aa45838b0613845054875920a1fba3a4c92110ae1d22273c58309ce167c505458390ea16ec0dac8750b0606d245ec6fb099d19563588728836b21d42de85b917be1cd41f28b850c1222f432a81b4917b2f7c1f2893b124212142c58bd90d6622f44a0c40502de1ea249dc921130212142c58bd90d66242437d872b099d2426359897b121121c63e18870827f15d409f839e88cf29bc36c87a8822f045c456421588ce085245ec7f7117924263c2865107fd23ce17689088bd324942f448b583320e1a422c8c31e451d263df88b510891b5e16586d70d561d2239ac1990e69065654281c281eb065407a448f91e613b20a5c19502950a2e145848e86130c245444875805e24ea422c8af18f619ea421c87514911e566c787951b191096421884517d503ae5ec80eb084924ee1168b4512fa2c9c16d87fb06a924ce0e3828692273c8c40ecf370a5d02b60568a611cda0ea40028ab08da3261c1ef89c9103911b601e84a701bd118e5ec86b312521b4210ac46d08c60852475cf030e4d238e71c8e4108ae02b246fc95d022122667b48f7880e700dc03948699c22084c709472788aa122c549426f9c72105c2c789ff04dd0af639388688567398c73282bd0565224e54f8e10903b1f0440e47d59c22088c7094547818603242a3463d920618f2391c97f0e461f5239ac22d05b517565ee8a910e690306064886d01810cb6272822906590a3e2ea828e8bd725ac14745d78baa175a19ec96b0bad0a4e19e829285170cf41454323864617aa431c3231eb114be1918f5685070a0c2974207840e14ba413ce8712d9106670e8418827304a409c47b59916218a0adc7b502b50c0e1818bdc902b262c5ef47e7947e2f7226bc4d717ad04b65eb8037025a03923d9c0db11311eb6270894687f302fc1fc477989be063c2cf870e82bb08840ae471b90b21eca2e2c97f0b89051e27a81468223281408846a3928227e233ec20513062c5a1d3c6a30cf90e861d083a7090904766c78d8d023a1c0a372c18d031205d2137c7e704dd15de2bb8fd88dc3248442b88f68dbb39b426a443797b224941604271886e09c2367c9ab1936268a26cc93309b117e61d484568bd31ab441545e392fa081433789970b8d177e01f86888b9f23ac20c45c99e6a178a2dac3b30d6916a612381f28b4b064c4f54581893639b22bcca6b11b514fe3bc8bde892f25f40058355047e125a29ec0af1435136e5d98b2b1226136a29cc18b078e01ea296c7a10da514760fa83df06a912de37d8a3086bf0dfc1af44978ff60b72057c929015d112e5ec892906bd109635384d087972afc2d241238752048c70943a59b1e36345468702862f12d45f443078a5a30642934215842a05e2181c6e5150e1ea2166c5ab0bd212a42a042918df6188a142c94f13c226aa125c3b31e2d07ce5dd88d083cb062c1d2412b8d8a22b2091cdeb15b104760028794823721e416d404b8096037a076c2911fa102c640a85e280833c7c5494007800e2eec0178157024604ac0eb81f317be01042da85c112fa171c5988529154214dc0588007168a07cc5dd84af01d902c65eb811b031206340f28c2504aa070401b8ad307b612d42258be905620c5a020c00703e62f7c125804101620f9c1f1887881632eec4358b45095e2b24565802f02ae048c0eb812b12fa0d54539858116562c8c2ff85ed0a52252c38e80b1023a24c45ec411d968a2eec435892111ee04745ec4041800e2eec0f98bdf049600bc091804117ae2d141428b3112fa2c5a142c3e302ae14a439d8539155d0106490802f02ae2d145ec897d06aa2cc402081c915a21d6c0c189fb0e2627840bd411d972a27c4359812106420c4c08e42518e960b8a125c007168a2eec0f984af156a) (ReplayFast.packedGroup 6 0x206e5a0881a8c932eec32447bd8aa6308c2a74645840a05dc4c189310c89140e4f3850284f33dc413c46278f9e189a3b7c4df06ea1dba399cb41141d1ca63de8732852f2614102872880af018402b8296920b0d342a548e382ae1d7c61281c091ab2b3403a475d8fda1d72467cb2707e901d603a8548867f26cc4d7432b867e05e2177c17906560bba138c27114910c6e1238b2f063519f63d287808c6b05e41ed867c86df3ddc1b7446b80b618aa10ac46b0429087e0c786348437087c10d479f8b3e2772124c79f13e60922465c05f00a2113217ac17505ea232a42cc859123d232e0cf88ca823f390472e811e8c6b167c31a488b96622cbc0e4487587be19ba351c4c1069625922c0c98113bd10362f986a284e326a421f8e051572390c206858104e1219e04987a890cb08940a5861e90532a6c09f482393ce233a3f7c0850e691f6e26184b512590efe5eb8a99077d1dce26f83db0ecd110e7818442895712ac3b9468f90d62dba26ac22b0ac5120632183c2875312043474271935210fc7028ab9050e0ea44718e39082e09c44ff84d48edf167c3b747b991ba04723cfc6eb13ea092219fc3db067e154a0aac1550aba149a30ecb850c39166e2cd89048e6b055c12f461d8c3a2dc21c5c97d07150cbe1978b708e0f11b45eb46c186fa17ba28fc2e70d810e165c4838484c7147c28d8262899b133463f84ca81af035c12e470395321a641a2421d82d6087236bc1a50b2d1afe43088d48d470ad412e468f8a862faa156c2ad10c90bee17d82b585720ad40bc467d82c20872118c867149106860d0823102ce28d2335c1610aba02da31bc699165e260c4d245b991ca1ad2270ce6d104d0af6462882313890ac65668b1283cb217c489402d805a1eb45ef41d791e223d45894191807a129c07040ad8e0222aa017c49d096a14ea016cb4503ca02b42dc8bbb0322281c5028205005a2cc44be85c6805b02b45a281e50b7206444728a01140e28145ef802d17ae08145dd897d095e1954123402d82ae17041028bbb168a25f4257802f09c22b345658aa10be617dc29483c70a6e00b40e0803f0cde2f620c8cb4503ca2eec43580ad000e174c2e088bb0e6e1e7c2ff8acd15922b2c0ab8307128a075c5ef855d0ab625f4539867d03220af45eb807b0fd6022c12e82b10fb61b222dcc5bb015916d63a5891083cb02b42dd81e5031625f41aa8b3103be0fc22c9c01b0032007403d45839e6e0c8a29acd6317ae2f646bc8a430f1209ba1e5c97d079507960f28a05140e07d2137c58f093609ba0f2c0ad0ac625f405685bb000e07942318bd683cb08ac1178bdf03162f641968745126e079401885318c860954005451d84de12b424d858e89cf167c1f844e194e22c4a24bc9551349110e78b848b0b250fc60ab81c8869f1da4175c7a511250b1e4aa8a99164e2c644d2868f07e1092e54280e481fb013422340ad968a02b45038a0504962db45b48ad50b7203f41a782c684970bac05680fd140e28143288b4504962f6435980af12621e9c1ef851d134207da175c0ad11ca16d407e80ad140e281432882eb168a2b3462f877d19361e6a218c49d0d910d3e503890917b10bae78b848b1e0602b450380fd140a19445008f5f1f02403c4908b451bfa2eec1b3897d1f7e0d441638fe70b7a2b5c59886b10e520f3408a8bd71aca2f646bc8f4d023a0d3a163cb450b0e28144728a0712420c545ec858b0d6602bc51d8718854b167c0ab87b884ef2a64347834482470a1c4d440fd815a048c07e822f140a21b45b58b670f0a21dc0cc82da84971dec0778bd6824702b40918b450e6a0b1a0dac4a71051048e1258bd7015a2f7c50288e5140e2d140918f03007a129c3bd85a512fa07d41aa89990e0e124c31987a0824737ac1048dfd1c0a092c6b289a9050e106472682071c8e396c08f82670b9a39e4561828f0916217c2ed81b506a23efc0568a011ebe3e04472900f0b6a3c5c7918f3706460a9462f8fcd1fce09dc78f8f0b14921a8c09142a5815a092c5eb88e5140216d478b81b506a23efc2458f5f1f022814503900f1bfa35945a281f512fa0a947f3835516620f344dc8f4d0ab61c0c1a78d78854b02b41258bd711ca161c41d82ea836b02b45ef8a0511ca281c5a281f512fa2c9c55f81b5163e161c35f8b61176e2ecc242831d047e050c2c5871317b218844f282cb054a19aa163ca07140a2db45b48ad4836b281c50281f50369092e0568b45140e28145ec87c9015e05da0dacabf082502b60568583015a06d42708bdf045a17b418382db0a6a065c0c982c681d725f442940ad849603ac2738443159a37ac104820704ce22ec71c8e450b9a393472d900f17362cc47f38f81168a12646fe8e05128e055c27185ad09f63c0c056886f10da260c1aa87fb145d02b61fb8bbb1cf2118c19e8bd713523d341438419015a047c5248ac31e16217c2188f250a5e176419186d71ea61fbc3a5848b15263c7c78b83b3077203ea221c0eb04962cc42738b450c6e110c3fb8bbb12fa2c5a221c24b01d62f7c27384430a62075c5cd8b310e3a17fc1838b45092e2f5c0cb803105ba196405e808715b5125e24b82290f39125e5eb8255092d1fbe12f82db010a21e2056ce391c9a106435d80ac8daf3efc2f88f690fdd18de117886f10da260c1aa86728a6303ac2314443968a)) (q (ReplayFast.packedGroup 6 0xb6611f892505b1219e3b78bde82e705cc4334a7d94ea1d8c43a49ed848e1e6a21ac9810eb9106616589ed08590f2621a8ab9083224e414342ef87920bba53bc7ef02e929ce2c7878114c529c62fc8971135229be150839694db28fc6bc4a6197b235e43c487e894bb0b1455c47f581521d42384c2c514c511960c588f288bf18ac22f8465125911c6536842508e117a63fa85e886171c2418543979c9a298a14ccbe905320e5a52cc52b187a149a118ca750461286650c8bdc838f071c55c8419127224ca4fdca3f1c0a10644fe8deb1265172e2e589fa8bd7115c4ad85cd041a17aa0f3ca3f03cd14be79c852e90c73ce443143239e720c8a461cf3710c5176646185d89493230c792485f90be17624e4c85f1e49209e7378826935339bc5244283850639124bfc2831c8d099e1418266840f081c722495b840e391a22bc20704cd09ee13d8456892b09ec24a487584f6390a21ac9a9086910fe4d4843e838f071c21a42cd831e0b320b4c87902d11c3e26f870e8fbf0db44ad4737802621d21dbc931076d0b563ef82d485af08b439b41898b762722063c0c705ad031606480c4828b06240a243a387462f622b4ca070ad1178656685e086172d14185465592fe195230ecbbb0fba18724fdc5cd13f5293e4be879a8f631f743d845eb958617aa4fdc9fb0bd5291e5a0841294872b3455f846e87f326241fc4a3f838e10fa1fcc6af07f1263e0b58202841b393424d89c6827b29dc105820d0279105e3d68bde828b059c0a2426f882e09ba310c62101c506d60da8bde880b263c2024917890e01f207fc0ff021222aa309c627014e1492140c61305010f4e010801907a6022c11084a290af215c47c89168677137c1bc832506751cde117873694770de41bd859517761d2c16d45c98c3218245b94591952617244ea85908e0f0c9c292460597ae0214383456990de15a22e7c6050b9d22a60b1855d0a9905a63a6816902e920f641e8c8111510b563e082d494733dbc53e8f70946b280435f441b9592106a519c1830ee5106e1238acb083528c63a5807c9457089443c40ad973602b2504c18f0b3e282250dc17502fe02141238a170e69283e0168596941b2e545194a0b814a001c5ee49ff83320e1a4fecdfd097a277a4fdc11f158527e627f875e93eb2f7c25586bc8b5f16bc2db8be8879b137c1e647158e2a12524f6c68b134d258647d890717d5176e3fe85528bb317642ed89d51e45200e4018bd88483258401b8240850f26a414349eb8a1e145c0e449e9840220da316cbdf0c3e1212120ce630f4a090431645078a0e1cea4efce05157122f65ec8931117a05da0a4c4e5029114265ee839f15361422107c62f0382083c4f842e585ca0bc45f44431895210c210ec21d0f7a15343e189c89277085c49d49dd84420b7a4e9c3470a9927265a288cc912f20bc44b88308edb2eec347436586ca1db24e3ce5b1ce113c63df84f080833c5c2458040889b0154030844c937b3844709884b10a22faa4d9cb411199245e48b88f6934721ac5bb49a190d6258a4cec3e507d22f745dd85d290032b342be89ec8fff055c3e7424582ae09123b6c59d0ed905260a488008e1f167438747058ffe1c8a1f0c1f90cb10ce61928338838b0f8438281c49333163c24d497b878e05e2202c40502de100a452c92517b10b2630482c8820722b408188a492df2f64359840491e31b2429548ed89be16243de48918e960b6a395ca0117b919fe5ec86b3154e24a438084ca8cd308b42b1461d90d62242300c197070d150e5c888b914fe2b9c2a145e7968220f22f2c23f12420b7216bca050c390b361bd837912f6187a11ecbdd0ef223b447a823d17be2f64392872d17ae0fa464f87dd0f4e258c0c0861f09be0f1c2cf819902ae08ac42a807f0c6908f65ef859f03321de426f85bb11da23c447a837906f62f64392872b0fba2f5c334899903e60f9411e82cd0c02179401782e305ce0bdc2f386c9125a19fc2a987c3069a25bc16b89309333167c0cc87ad02ae1d2c50b85d310aa016c3b9497b82ce25ea4c5c36b0dad26165ef836b138125ee0ba84bb141925be27682d513a51d1e4f387468d97137c36545098a120a5404980de8f0b21e416d42d78f0a0b5a2f0c22f0bc125b63a582e08bc317845b7496b8f8605ac452495b8d6e1b4a14bcac9048e1abc14b494b8c2e267243ac643146902ae05280ab0a4520a6261828082a7054c0fc81c88fa7063c387429d84420a72336c34b129505564ad8c3d02a9035606c80d50f2a2f621dbc1770d5a19b2185c58b076e0c2a141c2831c22081c1048deb1856384a12dcbd7007e096a394c4a71051042e0858bdc863725f418d429f97ba2a6414f43bb90d60eea386c4790e191b461028874818b031439442718fa609c2324c9c70da116064308648852f02fc14b44f986ea16020c8c19117ad00be0178bde834313e40d046558fea1952236c46d17ad119e2338bdc84ff09fc5ee48c996ee32845b844cd899a2f6236dc3770db50af646482bc89b72e0c26d46fd94061bf21ecc4ab07b109e613c8f6e803b007400c878092bf008c00f87809297185c224494793323c0a20ec7e508392516407862a922700fc06f49118c2e0f1a313c52b0c4e0722484c37306ee1d341b9875110f205a2467cb2f0fca0d52127cabf119d009e04c8027049d) (ReplayFast.packedGroup 6 0x28147a681e501ee0a8c14482cd1fce2d040fa8413098d025e00580970e9b239c01887588b1b1d342c687408e9b015c5ef84d5065a13343a044c79f9a131a30ac0570cd22f7a263cfbf06a21852140c4c705011cde78b8f03133e0c4c11c470b92fa2cbc50387a708b21a4424889bf0d111b861bb82548c173f9c305407f8e9605d412a807e8d4b15a420d46698722158a004cb97001108e6785823903fe18a2113c361044d155602b866881c324742aa403981c2226c01c425384a605ea153cfe7054d1a8648e892f17d50bbe2d682ee8ccf0b144ef41e7858a079a305c60d0c1519861b0828a8c7f3c5c24585dc80833c0c020462988820a8c30ac6070c9e182e1c48fdf05160a9c1b045f5904a182a2f1cf691ef5177e7b385f48ba33d9c7bd445788ae1742133c2670ba1173622b85cc8bb7099c2e64389a01e0e221b0d00f06c1134e04984d28b8f12ac29d459d801e2ab2296c00d0a5911c65348470884b16dc212456794062f7217ec59f05f914be3f2881a86cb137c1b24527801e1cda13dc52f17b1031e25c827a8187030c06343c5878a04aa25cc3c910e9015e02b84b911762f72211c4df0b76108a276c07f02e9135e4be84d702f50cae2e1832a89af0b2c35244cd8b3e187c3e944c590a63592038c071030d12e63d68bde83cf079c55c448f86fa17c2189cf030625110e0de894480833c2c0208f52886b00c403b44258c2212e211ec7d90a4d015e5ee842517b2015c5dd823d0c7d109602b8bdf084a0b363bc837b06f216ec0d285930b3e1d2c12883f1065a0b340e7825500fe1b2a212c057047a167c5eb88ff0dce055c26b862e884716744c541e59e063c5c24581e487f705e41a085da86b3279c4d743139e16010213ec9e112b22762139c953080507fe7af861503fe3d9a11ccf5f0bea3d9c7a68a8a83ff230c5448862833f0fec51c819e83a71fdc5a08ab6836f1fdc1ac41a39332110a0a9c59302e228845128a5f0c56054c4f386591662177a0cfc425109104ae78b88451581015e02b898f025505161f283e90c49028e0d1819f0c8613f204dc9231179015e02b87ed11fa2eec5ec86290c39015e5ec858117ae2f645ee812b0c2e218456c81ff036e015c05480a304e609f40c3814501362b3429c409b940a08145dd856708462284598823903a5015e5ec8bbb17ae2f7456c81ff140a0814472812b0c2e02842238565068e25f402b8acd048e062c0be8ac700f605a43a6809a80af21845ec8bbb17ae2f7456c81ff140a0814095861702d6159c21188a1166208e4176818b0e9a171c02b807a83a7074c0ba41b797762f5c56c81ff140a08144918bdf02562b5c2c584c3096a1c2c21a8acd15961f7430e891107be1b440c588571202131401f8ac700f60c4c32c880f036e12a4496443592461c2c4308bbb15b2081430b816b0ace108c5ca88a31142133c266893109da1eac4be8661095e2cac5a286c7059613144ed8c5d120908e60be818d0062123c3d341ff83fe2b644918b8902562b5c4308bbb15962b243ee83df040a23dc42b82391202225435f84cf15460c8459b8b23162d07fe0958bbb11a208e20e9c97d00022d043c3412b8256074c5ee8b890fda23f45dd8bd90c3a2f7c21a8adb09821212095c12b11fe2eec52787d702cb1fdc370412b97ae074c5ef86db17b2248c0c5834b0b862b5c4308bdd17122b644be841702ca2b3456487dd048e199c307861b040a1a8401f865903fe07ec2f188010c3218440958935101d04ae30d818b0b260f6c2508305000a1f0c09545e387d2095413a8167040505964be8bd915b22e240e984c112460d2c56b886117762b6c4b1866111a2080c22386a3140a1f0c0b0837f040a22bc2508423162622cc0028b2b139e059436287930999074e0e9897d1099074e5ee8bd91776074c47e87ed0c3a18a20efce5710ea2aec53a41d397b22b645ef8bd715ae2eec0c5897d0bc61fdc3208b410b7a27b430e8acd0fba0bf459184b3007e265c32c880f1386275c0ef81d3095212741a68aab154615243088a3c8bc72b5c5ec897d17ae062c2c98ad91712248c4308bbb07b62b7c5668acb15921f7412382050d42171c2508539000a186413a86c511ca22b445587c306fe0c145a2802d0bc6275c0528a2695bf25f45dd864095b70f941f488da95b3281c14840b19e1a3c7c0584ad78d662f62569c3410ab6152a400c6a30a7111de44684768b8f054c59888010b8e186a568ce65118a398a563c1530c362d1417e4ac18916207207ec0fd0ea10a4e45b82929577257c08e4a038dbe280c3d44ab5820605ea2fcc5f9154116462c88f5294bb381452e4a959526218a335ca9513c6269a1c2cbdd14020e12195c66b06550f1642283c495173c2c5454ab194ea17e24c7c617131d2abe3a886b49517292454543a98abe0ea217ecb3105f906760ba819d0ec12a96598859f07e9159e20b83f68a5f37f46bc8bd71ac61e243f48566878b20741e2852e95430a844b8449789323d7c7b14385870a2f7222ecbd708ba0394310803f092d27261068e39023d215678589c8831f063c42a4a9f8c3e1de23cfc03f0f3d11567868454852b0a54258817a911f1254531888f112529f62cf87ce8acf29d47098e1117b235e42b38a7c951b160c544832293fb0f244fe8dea93f737f44fd4a8b903a14bc544c9d51e3d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c21f7c84f14ad0f0649389190911054e5eb815308c50e664c188ce872b358c5308bd686b308ac3a586430e0d0bae1ac8bdc858f38e40b88a2106b229ca07ece39012e39046fe8deb050e03f214ac569145907be4b88a8a82bf16b4212415397ba02c45eb8bd90ad224a4324839501620b1c5ec892917ae15a432487891c72358c04b8e411c9a395c5ef87ad06a23e044418fe71f7e10fc103811f0b9a37f46f582870a9e0a3c0a9865513d9054e73c81530bb235e438a82eb1e1a29245468fcd052a3d7c71c8dfd0bbe057c3148a9301ee3dbc7b8817106b22a1c44981ee86b32b4446e8820858f1d045eb8bd90d662f7c058834b09822d040ab8569015e24a432482c715321f2414d8177139626dc4ac894910461c343fd83fc858f109c567816982d2004c4a5429b8f9204440bb429785360f0214acac11e99050e0a18ab484471384537882683ff212c1c0415f9ebe07fc2ef86288273109c0ba40b197ae02c45ee813917b215a414b413997ae02c4435892117761fdc5a08bdd17be2f64359872512d215a405787b70e3e0f7c47d89070f5a191c58f83f71546057c19040b197ba2f5c0588399052a2d0455f813917b215a405783df148e2bec1ac413981620a545a08bdd170a2f5c5ec89290ad202bc1ef839504460a545ec892917ba2f5c2b48b41015e0f7c1ca86b301620b1c3fd81f50a8e055c43f85fb17ae2a6409c42c7852a02c455f8a4684470b1c54c87c914321fec0fa88d703c2055c39c85470d3626c411181ca86b32a644aa869506b10ca65ec817b0dee17f4194429587320a540cc8b41162220f45ec892913e2213c273429597ba02c41cc829503322f5c5878afd07de2f74058839917be0a542d1842507e50fbe514869b02ae167c0e142eb87de0baa212c2290456109c3bb8174852b2f5c58880c117b21acc49485690cc6192c3598b8516822afc5db8bb3161e0fe40b687a702ee25343268294873302c41cc8b4107950e660588abf17ba02c45ef8b8515b62f5c0cc83f312f228bc11582290186187c195831481df130c21240c7835a0b72058ce791c72358c04b8e411bfa2f5c5ec87890162031c5eb87891cf238e46b180971c8237f425e8a710fd235e2063cdeb050e031c6bc40b181de3f9c21f8e39040e025c73c85cb023e2b0c31f8f4d06fa2f741898f4d1ac610fc71c8207012e047c73c8ac30256172c31f837d17ae2f740778bd91fce35e45ef8f811bfa1e243f4874108c63d7c2ef85690f5a2d0405783df1bd60d440ab8fbf1e2e16b439e83991c9a12dc7e6862901ee17447b78f711ec62a1c7a982eb01610e6649486b317be17e41f3838708fa1fec2c58ac4872b2d043f289f106b7201c1aa43139f9a04ac78b88451f022f7c7df8f03062616347a984990be2226422082a30f5a131a077cbd717b2137c5a08bdf17ba24a4057856907be06641f9859f02ae28bc11582290c3e165c18e835b01de0e643ec87e50c6e27c41ca8a2287331ffc0e1869b0f9a1e9c3ec869b02ae167c5a08a9912fa0e644d2828510462bfc57e8af70eb6285c519817a853f0abc14f45f9884e05a22e4ca6b0ad202bc239458d9f022f7c1a88fbf0f5a08e2175cdfd05d5155659787028a9f13843d284e1104e1da44498a628a732e642b044b794c61d8c24a42eb8a6a0bac2c743ef8ed2163a111cbd90d6624a438f8b410dd2220409b83ef04461b32214c37f0895031e07e81530bf21d8c063432b97b22d0425b844a859b27dc5ec420381e2294a0a9caa101fb393472b8971069e29c204bc43f13f9015e02b8097031623ca04bc0970aaa2f7445d82cd040605840b3834b17be1b6c260876f04aa259407e8acd0e8214e207ec0970aaa2f7445d82cd0406059c5ef86db04aa015c1a584c1088e062c07e8643009a0b6a07ecbdd0aaa2e2407e88db140a0b3445d809717be13041a5820302ce1b6c12a8965036a1dbc0b087c310ba062c195853905a2054a166c32d059a025c5ee8b8910ba09d447280fd17be13044b18acb0f4e05f403f837306290b3604b8bdd0696170c07e885d1712258c5668bdf04ea239402b818b15922b2c3b781b502a60f6c2a782cd039e1d12166cbdd012e170c07e885d1712258c566861917be2f645658275140e23940da89830ede2b241a5818b07b6153c3e1870b0cb200fc0ab888b0d1210a442d41538e16164a07ec0570aaa329c5ee88bb012e2f7c0c582db0db62e2442e80fd0b921f141b988e681fb2f7c260834b0406059c12a80fd0909025e2aa8bdd11763d7c1668deb0412025c02b818b1cf22f7c7c08f4d1af2071c18e895b0bd6129c4be820d158618fc0f2837d0bbe054c5ee8057012e0b345ef831d03161d144be84ab12aa2c9c54281d90cb1054e7df877902a611047f380f70546131a0eac1d503990b3604b87410ef1025e5ef858d059a15545ee88bb1ebe185424580571cf235e451f858d1bd6071c2f5895b041a2b0c31f8f171e06267c2c1818b1302054c2f78f81012e3f9c7a6881d01ee0a8c144824f098d185602b86688b1b015c0c5874106f60de4473409780ae163404b80990e8a062c3a640979302163402b8745047e21740c580970aaa260430a858d17ba22ec7af848b0936393402b8d79147e115c73c8f03067a3c5c2ee8deb038e256c1068ac3133e160c0c581530bde2f7c7c08ca7140e) (q (ReplayFast.packedGroup 6 0x3d8a184c48b15290be624580b2806b2f7c3d6803485eb13841a7822281030f9c1158080850316fc178828085b3005c0c9859c85ab10fc333809685a327ec51f8a5c854f3f7c15342c99e1a292214dcfe707110a5e19185de85270df42ef423d8b0617c211ac3230be1080625c848c82cf29d4246416592262f5a0b1c5ff15ba08f20acc163052d05163848714818708d4559400995520022060c28f0c7d018e2e5863e80a738447098869080100d65ef8053006a2f5c031858117b102c6420889680c72f5c5ec8bdd02ce014c01a80b1194e030403185ad084e1ddc14d81e681831acc5a08569125221745c487e507f20b543d383df0e3a0d54403880b08ee20da058cbd717b22f742b48053006a059c35980b101822b24565824703ea0f7c20a865281832f5c3598b410ad224a442e8b8900c6236c502887703ea26241ef83ff0f82247c41b815904022952058cbd910ba1a941fc816480a72f7c5ec816700a62f745c28abf17761fdc031879b1312261c1978a0712522afc5a086b3018211cc3e080af02ae20dc1008a5480a7030c5ec8bdd17ae15a40b3806300a602c406084270b5a1ddc14d40c196820302029c06306c6014c1498a2e80a72f640b38b4100c60d8c5ee8bd70ad224a455f81450526014c324841d02be0b6a060c7e501820f7c2104053884e014c3d1429b8316239a0a2c4c1028a0c52061cbdd02ce2f645eb856910ba1c6c1ef80c3157e2d0420e806302be1e8c5ec81e717ad030e55f80c310ed0a4e0cb8193043d096614983ef02f507c61a584c11295059e5ef816717ba066403185a306d600d455f8bd917ae24a40f8819906c907c605886b3168203d43e984f3145e07c45dd87250f6e267431e87f70a720fdc4838315172a162c22584c9113a1cbc41b885102ae29520f8c2dd11ce07c4296416797be018c5eb8bd90846079a07ac4f502ce08a407a40538696170c2608391045608a43a58053063a0e4c17a40ef85ee03ba11cc599061105964878b8907ee2dc43d387af05a20964446411997760592031c063044204645ec41ed833e122448d8832823307b45ee8bd70ad21f241238929023107b601a8367006a08e40588bd7164e2afc4be8b410536018c01a8bdf047202c4114822b0c3e16ec0d284df0dae0b7428981ed06090a6e3a0877d17ba1fec54c88d702ae1a6c26381d905b908e65eb880d006a2f6455f82390ede2f7a11cca470fe62f740f08569047109ee13d8b6e80c7018c14d8bd70b022f6214dc03506ce018a13dcca516e9018e1f98063006a2afc523893c847326dc14d421f97be130450f40c98c2210e2031cbd900c62f5c3e482470ad22f7205ac4b91cad018e10f80c912fa2f5c5ec80b500c5087e1f9821e83cf2d045ee86e71712079a10fcbd9043e11945eb8bdd17121b9c5a081e6843f0d445eb87890192122c78b8e791e06358c21f84170e8237ac1e4895b0b9a0cf42ee8fe705923efc7c0820d1586267c2c18fcd0e6e210c25c8d78823321743598bd70f922d045ee86e7171215a40f38a1903161fcc3e0885902320a4c0ac85028193105c11c8bd917ae1f241ae8bdd0dce2a645c48a010f6a23243e587b316e61ea45db80c91482292c0ad838507da087c35382d9099508e611c8ab306962f7c2608387032e252c1b9856c84733f345ef84170ede3f9c1a88e791e0610fc17c809712b6173419e820d1586217c6fe8f5f05923efc7c0827b0472210c00e895f1e1628945248a8d0bde18a407b8a8b1e990be60c582da84733f9c781843f12b6173419e820d1586217c726839514ea210c7858a49151a08e447585350e8237aa164c3f3127a291a14fc7c90fa1087e0c587fb17ae136c5ee821f0dce2a6434a86a70f520c4416f890b047e20fc21240b586ba25f43e480b512ba056a031cbd9154e1acc399806301b20ca210fcbdd15320e120f3cbdd153215a429e409b81362f620eac8c508b5068614f8bdc82a7055c567842702be09540408174813b053c11484f6806b2f640ea8153013a00d45ee81e70342055c0c5839d071e0c720d0cbd70d32240c1df81a083cf2f7c1b5877883ab2f5c0a9809d17b200d45ee8bdf0ad2062c2d68427046606843bb88e683432a6434c841b034100d60a98bbb031602742d6815717be109c16e88e706da00d40ea86d283432cbc4be89150daa04444a4833e813b079c5ec8bdd17ae054c2b4897d0e0a27b45eb872517be2eec31e870510d6062c0ab8a9909be167c10f8a7d0c5e1a6c0d082950c322e545cc897b05922cac591872f07d60cb4266809304560f9c04e42c992fa15a454c866b134e0be44f289610775079e6b1843f1c7211c47818e79067a2f645eb8bdf0f120d440a98fbf040e2f74232818b1c9a35e47c081e71c82047c72b8ac310be08cc7f3831312e23c2c5248a8d05922f5c23142c98f5a0f942b4855512920b247a643e59bd612542c787271f9a08e2189c15715a21da428142c99fce25f4597854708b20d544df83128467062c3bc83790a9d068626f85ed03420f9416482330999140e54c897d01d60b2c445870d0402253c4cd817b0f06140a2a7c37b11cd140e3548502814f169c292852b014e15c40bc45478d321a4a263c18b039512de7b1848b01650ffe5a086b307fe1e9c5a085c888e3081c2e6442588e220ba1fec54b18ba15220a9c15310ce) (ReplayFast.packedGroup 6 0x1b8418e40b5816a003c00b819311cd02d65ec8bdf02ce012c2608bdd171204bc46d8acd0ba63efc1a8876f00ae37f424d8e4d04ce14fc7818e79067a0d2c7e6885d0e3a18647a68f811ebe24a400583e704aa1d440be84bf0af2091c6bc8d650dbe0dac1ea82ab041a1f643ca8ac3016a217c4b88a8b065207ac410800711a905ce2d985570609059e45d8bdc825f012c5ef812f02ce1f141bb8373018607c20b3c167025e2f745c4861717762f7c02584c111a2219c5668281018621ec05483e307ce095443c890902fa00c418785a917b212a431186df08420dfc3d48659042a19b20b3cbdf070e064c300804b043e08943a8412f97ba1cac0b98bbb11a21afc1698ac917ba2e245ef8bd9124a1bf43ee812f076e1d0c0b3417397be0e1c300819304aa2f7c0258bdd17121cac0544167870a00fc3d484ab05e504be56487f70fba0e9c15640a989821ad44848237015205cc2b7411986a20ca2089cbd90fee2d0420286e9126204bc0eb410b8d62265c0fb404b882e012c02b836717ba0d447e68dfd012e0e244bf8f4d03463d7c7df897d09162eec3fb892110ba126c5a08f1717b235e414680af0d66250c4b4858114ce044c29c8f811e0635942c58aa302ce2e244be8bbb0fee2f7c08c83e915b60a443ee810b0b51046602b84df03322a8c2c587f71682299c3e186b312d2250c0578bbb05fa25f442e8bdf062a0f642c383050aba06fc5038a050f4e1914368893112ce00fc08c885707b6205c480818310a210641908af707ed06fe02b8b410d6625a43fb8943171221740f9836f052209d457b89670b520fec0c1841882cf0cdc52781b7056237ac564861d16462cac143816711f204a437585d708ea0c842ee88e5140e0ca436881e5132e13844e181df069a39344da8617079e0ea440441a3809610920cac9550a1613fc0ca412983da3204094416d9682091c4388304825307b40cf87bf105e1aac1e8410b82fa1ac40fb856b0f3e0952025c05717be2f6408587e50ce6079c09484a700960c72094cbdd11763d7c2458f171af228fc73c805713f6042c3fd83870bd617747a68dfd06d60834561849b0fca37ac726893317b2079c6b283e512e204ac149885d17121fe45a080af0f4e1c745cc8f811f9a114c1a88f03076a02cc7b185e305460a2420e86070c4a0a6c5d9828b06c20a9c07681a30fc23dbc7b88a3914422a0419f839c809700f42d2804b0f41042e02b8dfd1af227ec1c4836b17b21acc5a080af125225f42458e7910ba3c5c4f881151f9a0d441468f03067a17740948f5f17ba3d340f38b891aca3e0421f831d02da2f7c255805716821acc08a8abf0846287408581e116c208ea0b6cfbf08722f7c02b8bd912522f7421f831d09560a345a086b3022a02bc4be885d033222d42cf84df0b2e0e2c6538af702da1e9c5b18685083105b602b853917be12ac5c48b4112521acc08a89f112fa217450687290fb200b40df816c8717015c5ef8bd912522f745c4831d16821acc08a897d10ba0e2c47283150b161c4c198823b16c22c7a1c5c4ab168224a4359811513e225f438e8a0d11b62e645d98afd0e521f64016816d82da20141c5443f80ae2f7c0948bd912522f745c48f8103ce35947a68f5f09163c5c6fe8d7913f60e2473c828d1e060cf42ee83511f9a2d04359811513e20dac4be83a51f7e10e45ef819906f20dec4484439919e0d546f58b2b066224cc0b38aab158621240b743a596822afc5238a3b143904a645d8bdc81f304a407c81f4851b015c5ec89290ef61acc5a080af17be129c01e8bdd05e62e244be835513e2201c2d2831d06da095423e858b0e261ba4323828d026e0e940c8442597b22494212440597b2249416643318d66220419884050c8d05be0f2832882272f745c48a670d66218432382cd12821cb447087a7022605ba212c05717ba2eec4308b891402232416987dd0581108e1b384230ff60e1a211cabf16820d9c4ff841286531b0419443af8f7e20e449483af13a2198a210c7b117761d7220ecfcd1f7e0d44327860a86e30d841a882a686df21845dd865f0fba07ca181cbdd1712217445b83030a8a1cc443e41a38346255c3f0416f86e205bc44341a386de16840d142538d8e094a20dc6c11516100622080f705460ffe7e68351044d0596049874f02c90e963598b4112521a1c32386c50dea25bc28841eb8fca3dbc7b883a5150e2a045a0880903d60eba1f7cf5f1e9a12dc2e843ed8f861b2a015c88b00561a22100c59f02ae184c3b340e18f2e038205ac0971bfa1fa405a416782ce08044af873f023902d605a876314890fae6fe89330e2a035444743e583be1cfc52243bf845e23bc2bf41e39252078a1ddcf17076908c6143823086af246c1ab43a58abe13c44a8439d874a12b21cbc899092e178a1cac971038e1aea0a2c7e902890e4e28f82dc83bf35e40e381df17b105166bc8bd914c62aec0a2438f8506176a1c4c97f0bb50df616a897e86d70b444bf436595620c46550839713510b1e15180f70ba20b1c188427397ba2e44139436381ee0d8a184cf1714b60c22194c44106510d8e22082a3044d0d7622a8590869f08d44ab8296844f193c2fa8226867f26f454187d4844f0a6c1538226865303dc30382a30536193c194432f93d220aa194c2a70cc10c8e5a0894286271f84188c4550b22))) (q (ReplayFast.packedGroup 6 0x4fc00585870efd01e65ee806d006a0614593895512fa2f7c5c28abf0fca14bc1d28b610e520c7203ac7c302c22d043f285e50a5e0d5c4198bb3100a04ba036c61900da051c2bf8367006a2f7c00f801b03321dcc3b084e70b3617cc12a806f041600bc2d786ca80db00d40a8819900f201b4037857d0af6072c03a803103d501e601a822b02a2066403c8199006a15f42bd84fd0aa210d43a540798e760724469874b00f2274a0f5c3470e9501de03b81cb00de152a0f3cd7917b238e41b289710fd2077e56887b882570ed454a8297088204ac1ff41d790aa04b41498441058e0ffa0d4c37b03520112097c97d165e04ba0e0c3c90d76012471c41bf88ae173424d8e39040d05ce53c8a7b0fa9059e2cf875e81b7033c06d825b04721a7a0adc4df0d9618d412b41538a7e3c0a0a6c7ad17bd05065a08713062904be1c08688825b0f144ea881c82570a8c05a40b78d820d8a05ac3b507dd02a65988a070b7902263e48578809f0d540278807190220c201dc5ad02ae054c237820f007501ce515824480cf3c5c4cf8f4d076a04ac1a7844107fe0fbc15140578d822074200404f8fca0d6c417404d96622cbc39d404b87062f72024c41717b201340258057009e01241a5874910ba248433d861917be0ba41bf8bdd0982111c47281f315920d0c1f3887917760b4c3fb87bf075e1bec0ad89830d5a0edc3c8803f073501365ec804917ba013c45d885d17be012c2608057125219ec174834b0ede18641bf86fb0686111c22488e507ce21e43c282dd0a7e01340c084e5029a019c0b98b410a9202dc1cc8088809b2e24067825500e605f40264089830a001c505850f13d60ccc3e78847010e086c19a407387ce130412a8751008e16644ca404f97b22f7c02586170696030c039804f098223942dc87f5088d013e5ef804b17ba012402780570fee030c0d18925171202a41f183e708fe095443c87530d6e2d0408a407397be012c5ee8049009e2eec061886117121cac51a88c9149a2b242b3815b02fa0954054404f97be012c30083870326095402786b506e607c2027cbdf00961cac3008387032609545ee8b89015101364a4815a809325f45ec804d1776013c472804b0d722f7c5ee8a05140e1ad41b9842100922f7c025804f009a015c47286b908421fdc5dd8bdd140a281c5c486bd093a12a41a5861113422b345658247076e1ab401f8b410bd20d544b487c31662075c109806a809301cc0b38bdf0096013c026858111ca1ae45dd8bdd140e2174490834b0982111c351837f009202d41fb8487159a091c3ee88090d5a134409683da80e71d4443c8181029a0edc01f81c316622d042de406b82ae0702026c04f11ca2f7c02586b506ee0dcc026819311cd01360278bdf0096239435a875117b2015c5ef812f009e012c0b3853f11ca1ae44fa806b1f7e2f7473c8dfd037e083456186bd093a12a47818f4d1f023f340268bb3176e2d840a080731c22384c43486110c0608645f4407390ba24a434283510696281450381f509363934133833d11ca13047af84470d460dfc24388931af221f43e0836b116622e45a087a7041a233c1aa87c9158637ac5918d6510be12243cc832904e22a2a026cfcd00ae2f7c097804f0096059c29f88e50d7227d40358fbf10ba2f745028a0703ea0d444948dfd093639341338e791e060cf45c486bd093a12a47a68f811ebe0134308860312c6014c123809706fa0834561885f01c22d0419488cf151637ac118404d97be013c025816711ca1ae45ee885d069624a435e849d09521ad426084470d46013416f80b507ee121c56687c310121dc42a483db0112021c1d083b100e5075e3ab817317d106fe1b58d78828324a45db8bb3140a281c0fa83511bfa126c72682671e060cf47af885f03ae1f043d386ad012e2d04467882f1bd621241438329148a07ba070cf7107a2284c079868b15e6102436740b5940a281c5b18b4115a901ae4948bdd140a281c0fa8b8910ba2c9c55f8955049e0a7c38d8677082226b45d98bb716c22ce41248685115a05ec33c881904e6150c4f9814101262fac571845d110a0382027cbdf009604bc42e8bdd17121c740278bbb11a20b4c3b7806b032605345ec8ac917762f742108291076e00fc0e18b31168216f2035c04b06962f7c26081a309562f6456487f717ba2e244988291048e05f41d3825506061c44398404f8096059c5ef84c117ba2e241a5885d0e3a18643b780b503261e74035814d05ba019c0b98b410a9a1524467855b0b7e001c3ec85190a2a143c4f5827f0c4e021c2188541009e11a205acbd9025e2f7c0258167034612ac05a8bdd17121dbc1a5885d0e3a186429f80571252077c1f183e704aa11fc43c80310ea61adc0df8c5d03ce1f946438afb0cb21ca438b82590fb21f0c003854a83cf2f7c0b3804b17ba2e2462e80570ede0d2c42e871d0c32075c3e18b410a96233c1aa80071662141a0dfc16717be012c29f8057025e0b740188929093a12ac25480b517ba2e243b7834b10ba1c7430c81e70fca321c57d86590e2e021c0df825883cf18640f38b45119e0d5441580071662273428b873a83cf0d2c2a487c31365077e02b892917be012c0b384c117ba2e241a5885d0e3a186435a800b088e1d4462e804d0ce626cc3e183b30a95075e49489b2837f1f0c3b841a38d7a) (q (ReplayFast.packedGroup 6 0x109c5a08c8d048a169439d87fb00461ac444b8bd9125200ea015c7d70cb900a61fc8a6a80072f7c0018bd8804701243a58a1a800700d400d87411bd625f42458f03009238e46fe8283071e05345cd8f5f00462a8c7c08bdd1e9a000c1278fbf0056006c3a0803512fa000c127815706a23efc49486b3168218641a58047069619cc3fb8229045600a4557404785fa0ac4415873b0f860b642a483b3043d00ae78b80470ff61fdc1c38e791c9a0cf42ee83c9050e03f408f86bb0055011e00d8741006a25f40ab89290d662d0464684af05fa0ac41aa889710562d8c39d8b2316561f0c19082d90242095430e800a80570bd40eb40038046000c4dd834b17762f741a88157005619cc114822b03462abc255802903c23efa015c01b006a055c1a88023000626ec1a58ca716c22eec49486b312fa2d046468619082620ac7df87c30052050400583b31219000e7818035009238e46fe838f177639e419e828300361d046f582091732008c5518b95176626f44ef811f1586217c5cd8f4d17ba3e045a0814d1ebe3f340f28003164e2c8c57d8fbf02520462001c01b12fa2d041aa80350ce608ac1148b61177624a400d874112fa32340ab8047006a012433982291776006c3a087fb05ba3c0c71c8dfd071e39e419e82831bd608245cc802315462e545d989bd13be047c561885f16c22e6c5ee8f8112521acc4be8b41029a3d7c64686190b56000c7df84ff0a261484005800704aa15442a980310f860d3432c882d03fe270a001c15706a23d340f28bdd12521acc4be8b41006a3f34194804b02e22884001869d13ce0f6c0bc834d005601bc09e80bd0a95011e39d8530804724a4359803500361d044be848b1e06012471c8dfd05060e3c5a0814d17363d7c7e68b9900463efc1a88157008e3c5c37488810e8e04dc41a806d12fa2d04057801b022501b673c806d067a0f9c1f185dd10f2239c5ee8f4d070e1cec7268b31138e2b0c0f2807517663e040254075968224a4359897d003605345cd8f5f1f9a32342de8f810df60ca434183d080db25f44948035191a01b45668b63001501b64be80470dd2006c3a0803502ae24a43598b41191a01b47c0848b008e3c5c01a80491c7237f41c78f031cf20cf42ee897d168222044f1874700361d0401183511f7e2e6c49486b31bd60824141814d1ebe3f345cc8b95176626f44ef811f1586012a036cb13154a19cc39d822b0c8603e4005404b97ba3d340f2832907a2067c3664047973625f40368b4112521acc01a801b00922e645ca8c8d0c321304023801b0e8200d4011815706a23efc4be806d12521acc5a080290f362eec3fb8acd05fa20ac39d87c305b20952023c451088e0dfc023897d12521acc00d879b0fba133a023c0470d6a27d41bb837302d21d2c34187850fde19cc26585ff0efa12bc5918b2b16c2012c129404792fa2b345b1800a80532e6c7a683e700361d041f18879006a37ac78180491c7237f4141838f029a3d7c7e686191cf20e1c473833d1c9a00c41bb8d7901f600a42e789331f020ee408f86bb05ea01dc42f8a2506522a2c4b882030621008e49486b3006a006c3a0897d16822e6c5ca824f157e2c9c5d98b6116a6104c3fc87fb0ce608a4115802304aa2f7401889550cb2142403a87510346011c3bf8941094a1ca40f088d713c61d3c06d407592fa24a43598b4111020e04425882d0f7e0b2c4b74023806a2d0400d8abf082619cc11583670e821fec4be824f16c22c9c4948c8d0016008c18e8bdd09560652036c34d06961ba2011c0dd006227e200fc35313e1006e5ef80230c32006c01a815703320dec1bc858704aa224400f8bd9124601e43fb8b410b3e00d446689f10f861b2c01b82170399006e01a80490b36055c2cf84df0332165c00d800d002a08ac042825104be09942f98083102a16ba00dc01b00da1de42cf80350332179426f8597168a055c3fb875b173625f40118619010e00d4011806d0ef61de42cf81990bca137c2cb8b4502ae1fdc3ad8bbb17ba25f40a68c8d0ae62cbc5b18b5500ea0c7418a814109561ca42c5830b13220b2c1a486c2810f06743e7834707c60cec0bc818312ca0b2c38940798b3e137c01a818f078e18d2036c03503320b6c11587790bca167c26f8597168a25f4011814d191a01b45b18b5500ea002a036c03503320b6c11582dd00da167c26f85970b36055c0118b9b0c3201e42ff8b530ece14bc2ac8537033a072410083e3010e259425a85ae80f300d40cc82db04561de42f2859f09be165c5a28bdd0ede25f4011814d191a01d40058b61140e281418a81f50f762f642c5833080eb055c2cf819907d20f8c12a8453033a00c407d81cd0d6e02c2036c03512fa06640a68c8d17be2f745c28955164e055c036819906f60de41b3889080db0c7403683e9133a114c241872905ba167c3bc823f0eb501b65ee8abf164e06645ec893706ce137c01a897d00162d845038a050f75008e0cc80f509ea0b643e182291682179433988cd17b1007e3a584ec803701e42cf83cd0fb201b43f28035003e006c3b985ff17ba008c0c2819917322e5430c8bdf0ef617944be8b2f00ea2d8c09f872915222a5c18e83530b0e056a03ac06d006a1dec597897d00f206642f2859f079a1f643f28b41003e006c3b985ff09be2f740c28c8d163e01d45dd8b610d96) (ReplayFast.packedGroup 6 0x2a441868a01024203c47098e110866016c5ee88511096324454d8a010e7e0abc5648acb17b200242158b7d05ae1ea4284846702ca06c44c183b705b504865bc8b7d08562cfc26c8bd88217042c4c68b7d085624ac18c410b894609742ff82d680b72f7450080f10e7e0abc074815700f2016c282839f0fb2253c4a4817b14a21b640fa810b00f22d04257410b8ab62b342948b3105fd016e2ff84bd01d2055c024810b159e16b41ac87f100b61e02085c5ff01d2055c090812b02ae02f45ee85ff01e21cfc1578049003a1f6420380930e6a0974117822102162d5415e887d0e022f62095c52518ba148a090c5ff01e22f7439f82af02ae02f4024801d1c2206f459881210fb2101c049873504ba08bc110810b15962d5415e86f910fa224c37f87eb048e260c21780e482432f742ff8a0101d201e4024897d166238440de81570e7e03c400e83f5159a0c1c1ed855b0306022c3f58a510cea03943a7813a81d301e45a083ca817b1eb45ef407981d2066451784bd025602f4090819900920b6c0ab8199010e03d456685ff00f104ae05e862517b902f600184bd033204845ee8bdf05c62804472802f130a1cfc4af801d07ee2b3405e8bdd157e0fda05ec2a50b3625f409582cb030608042f98053098602ec05e83fa825700fc57b86888243219c25e81990e7e2f741178221045208ac001812111ca18b42c585e516822f64359840f059625f44404121845a000c0858acd045e06640908b750bfe09140ab82a50b3e0804299803f030625f43ec8af7075504a60b9833e824308b4117800304f504665ef831d102a043c254851f098617044b9410f97be0c7440a8a36821708bc1fb800281f328045ee40f590d6000c5ba40ed801a005408740e98f5a2f7a06ecd7905a21aec51f8207023e2f64270882711ba04746bc814481b71a041db40bf968225f458c40b980921fbc43c40b596820b32058c4a90a8102be54c8620813700fc3a780e4812b1d3c367408780061a3a03cc05b040101de0d5822906ce0b6a03ac003134501b6024803480d32b0c2ec841a80cb1d2c40f8174804b238c0ab80250c860252025c15f0fde011e43c8244808b3d347af82931f9a3efc1a884410652107417582a312e202d201dcbbb1122019403482d88047081c08f89c70cfa277a00dc0ed0c1a0a6c1b8828a8007006c3a08003031600d4024861917be008c022803b02ae0f1c1f88bdd0e76012c11287ef0a0200b456981cf05c500ee02280230006186401d818b006a012419683c70cb2138c27d803114ed00ee30c8c8d000600ec01180451662062c1e38acd12fa1d5456981cf05c501160118bdf191a2e6c001803b031600d4024861900da0034007803100ee01d41f48045008e055c32c8a1708d501d65ef80310092062c03a865880ef00d4036803111c6000a03ac1fd0c5606ec045826504be0ad422680b90fb501b60118bdf1736000c30c806c80df00dc0fe84c680db062c01a8049065a164c0ab825500da190c0ba86f1068e15741ed87fd00b60ef425a84c30bee1b22036c03500922f740c58081044a1fbc31584a1038a13ec28d802d0c35008e7c08bdf17363d7c0a6801b000637ac1048035009238e410385cd03163f3430c82290456088472680230956129c4be8f0317ba3d341a8806d0b2600fc01888d7050a1d2c12a804b0c863efc3c786f10382271c270855d07b6175c42f8a250d4605ba036cc8d000600ec5ef8023006a25f4254822b0452062c30c80450cb201bc010834111c6012c1e38b31159a1d5456981cf03a218e423d882900d901be5cd8003006a01240c58bdf0046129c32c81fd03f228940fd86191ebe053400d8229045601142458f4d1e06127425482211c9a3e046f582091c72081c2e68fcd0482271c2eb862b00de00d45ef8023000605f430c8c8d1736006c01d8229045601145ee897d0c56022c5ec807508f62594465834d01ca04442b4824710ed01d601a81dd0c7101be351874b1e2e0d1c2ee8965098635e420581c70d7613840f283291f7e238c289848080db117c3984045806a1274254818b009231541f1825508fe1bbc3f1804502ae19640fc892d03b607442f98ad309420ad4547404b8c860f1a021c209040e173419e89c71586217c7c08bdf09823c5c6bc83950085008e1148bdf191a006c001803b12fa008c0258acb1592011c29d8bd90b161f745a086b30e261fdc0db810b0135012e011801b149d011e0018acd0c320f1c01a8157031609545ee817d00621cec1238659088615a45ec40439f7e267c7af812a804725f4646801b000600ec0118b6317ba281c50288768047000c3a2823f12fa3234011403b83162eec5b08bd90f4624dc4be802280572f7c2538abc804700d45ef8745045213540ab8531006207642634003803600d45a080030e82091401187fb095e00d40018bdf094e2eec18e83690722046c04283e709de1814214853a804700d40ab80030b5a00f45ef8427094e2d046468acd16be2d8c55f8a4300761f940218b6316be2b340018bdf084e00d45a0801b191a1f94015804702fe02fc43c878d1082225c3ef802312da0b6411f8256808f1f945658b4107be091c02780e90d19010e302846d0322203c43c878d1082010c44b82ef02f21ac43ef824d0292008a01dcabf16c62d7c566803502ae000c2d6803d17be)))) (q (q (ReplayFast.packedGroup 6 0x9e2848b6711ca280403f8347004e224c04581710faa00147c08bdf003a3efc1a8840d014a14ec4b284a9093a1844029402d80121f5401e8bdd129e3d347818939006a012471c838f17be1eb40038bbb1cf20cf46538bb7176612f4449808b0f4a05c47098e111096214439f828300be0e1c1178e4d0006271c561885f004e3efc0ab8351005a2f7c6538f8111ca28045028a0703ea25f45a080a51632171c1658b3112e900b638e8a0d0bfe26f421587eb13e6175404d86ce804f2c9c5c280a916e500260c1878117be12f401a8bdd001206643b0859f004e0884114822b0e96187c25d8325141d009e004819900be001a004c07717ba17fc5ef87ad1c2638444258851000e2ecc5db84b10012255459380790fce142421581b1017a017a004ce131c22212c5ef8007176601dc5ee8851176e12c45dd85ff03061e0406c803501e2012402882db0f3a065c0d880271c222f7c0038bbb006a0b6c0d882df1c26212c5d9807717ba21445db84b10bee17cc2ff818310d2086439f80f10092257c00e80f903421ea404981070212128c06f80e5093a0b9415f8008804f009c12a87d9064a14240ba8b6116ce021403e88d909460dfc0ea887c804f2f7c0038bbb006a014416d81970f3a0b7c03b85f702ae21a47098e110432012412a802705e22a7414c402797be1eb40038bbb097a00d402882db032e1e7412a82df047e38440d98fbf007a3c0c49c80491c720e3c73c833d01e21cfc03b8bdd07a23d342fb85f3003a060c2bb81570f02257c3b48f8110d2384c10c82831c9a00b44e38ac310be0d0405283150a7612745f480bb0ffa26e401380eb0f86152a028cfbf007a3c0c49c8035009238e41c78bdf0f5a001c5dd8e79067a03c439f807717ba0f447a6801d030615dc0ab85ff0f021da47c08283045e08847268003138e1c7456188e5140201e442f8b31009a02943a58315064a026402889b880ef060c03b80a1097a00d402481990ec2080427484bb0e961fba050c01d030601dc0ab8007177602c40508e131c22212c5ef87ad000e2ecc5ee8851176e12c45dd815703061e0401a80490fb20c9405f80ab16b62d4c5be81970c0210ac16e850d047e03fa058c0b11c26001c6538bbb02ae00d40068011032e1804026811b05ba08bc11f80030206204440c897d163102c61ee80ab806a239c3a580b8814b3d7c05240a1807a3c0c49c8035009238e41c78bdf0f5a001c5dd8e79067a384c708884b17662f744288bb7096203c439f83d11e9a00740c180770aee3efc3c087691f020a0c5b08b6711ca28047af8079166202c40508e4d138e2b0c42f8341014a12f403b815703061e040558bdf006a03c4024801d0b8e14ec242844f06fe21f415e81090b0a035c203822b0ebe1f640138524814b13047e6816e8143055c01a8bdf10d2384c7088219009208844ee82f114ca0a64135826d096a028203cc007194e02a203bce131c22212c428800700f22f740748bdd12aa01e406c8e131c22212c428800703320efc03b80a5000e00d45ef83bf03322f7407880491c22187c1bd837904560214076825104be09844748bb5177206e40ea81290a122d84472807d06fe09ac45540a5814a27fc5ec88e911ea2ed45dc84b1132a162c359810081d32ecc5db84b117be1eb40038ca7164e2f744aa8e11000602a438e8509036228ba05fcbdd0aea2634215825f017b08bc50640a9940a281c0fa80be814b2f7400185e501fe0c7454d8403020a0e3203ccb8517b901a653f89bc80a300741ed403d807a001c028805f97760b6a028c035005500f601a802b032e00d40038bbb17be129c16f831d047e0da408d803d0c660f9c23e835f1461002609981350585001e01a801d00a203a405e807902160f6c56682c5097a2f7c7c08e131c2210cc3b4878100123d7c0ab8939009238e4141838f01e21cfc5ee83d100d225f45a08341044a1ef430b80c30a9a001c110897d02ae0124192887902ea013439d81b700be098a003c9b90152001a034ce4d0006271c034897d16820d045648acd000a055c7098e111096214407888e5140e2dac2de81f516622cac15485290be617dc05281210c22014c0d384b50aca0dfc5ec887d0ac20eb2090c809127e050a034c1211662290c7818f4d0bae3efc15485ff01ea39e407e8068824325f45a085bd05fe21bc40888130205042e5ee80bd0216000c1fb8a2e821701e43fd8b41095d03ae024808511b213bc132837f057a000c453405f84d20b8202dc4a300b6097202ec05d0fd6128c02dc5ff045e2dd2028c01d0092055c010808b081a2f7403c80bd0012016c528894f0006384439f8bdf024203ac02e805100be1fac25185ff0bee08bc5ba805311ca130c2b240eb9c221cfc25e8bdd00f200240108a51129e016c0ab808b030602bc08580eb03060b2a075c6cf007e070c0728b3101d504865ef808b0306055c24e84b508c2049440a80e309ba02bc085898107ae1c32085cbdf0102022c0c181570ff6064c0cb81b1036621e412a80e50002138c1a3897d16820b2c25781410e26264c565809112ca1e9c299897680b7022c01e805b17be129c073405b8092022c02e84a30055002602d8bdd140203c439f82af02ae01247098e1110962144648810b00b62f7454c8a9b0012022c02e80e28013016c5ee8a971c263844428884b017a) (q (ReplayFast.packedGroup 6 0x1ec54f81b6803700d40ab832d03162f7400d80ed17b200fc11780070e8a24dc4be80650062076432c401b80361eb45ef401b80362f6201fc18b00bd006e5ef856300da119400180350c6225f47a6848b1c9a08cc5ee8157000e3c0c71c8deb0412081c2e68e79067a01bc117822b0bc22dd42ff8f81008a01b45ee80350c62055c0038465000608bc5ba8b810bfe28342f0897d1e9a122c7268233065a39e47818deb1c721e9404587eb04ba02bc03082bb00aa010c036803502ae2f740038465000608bc5ba85ff0116097415d806f004210343f587a502e218c47c08b81141a062c73c8fbf1c722cc42d385ab003612741c9401b9e0637ac10482070b9a0cf472689c71586217c4be80e701c600fc3358689003627944b886a1083602b47af404391c6149401f87d9135627944f186a1015a010c2b2873b04a9011602283db02c6013c13b80a4809f0f240e0811f1586217c06b824301920234029806d02ae00d403783db0a5616ac18380a707c601e404780910942013c206807101a6170418b849280a71d2c3b58053153625c40798a5280a700d43188f031e9a2a2c42a8fbf0db600c405e8f1700ce014c1da8279016601da06bc03500da18c47818e391bd6082410385cd1cf20cf442f815700de0f6c11582331f7e398c0c389710942014c42a8a8b144201e403b874b01661b6c1dd40c9815e092a05fc7f705fd011601a8b31055201141ed40bd831a0f8205dcab109c102d636e800514c5012e213804a8163137c2bd860f0192154a00ac015146102ae3fb832280cf019c5ee40658a622f7a02ec04900c9014e029803480b3016402e403980722f5a054c2d503cd0296001829481432abc5ef409f80061db204dc04907a502660248e39040e29b204bc7c90ad205da04ac5ad0dc50206001808081271f1c16d40818fba1db2024c049006901f6439849e80cb05fc37d84d300c901ee01a804904561fba03cc32507b901de11e844111320a8c30483fe80572f6437a802b115501d63d68bde80d3248c37d88aa80a70f0c183808f013e1b9403d404f8c56131a022c03711c500f601a87fb0fca0912016c7bf022d00ae08683a280470f8c19c401b9bd60702003c007140200d40248e3917be3e0420b8a07140a2394002802d1bfa07d414180231cf2006c78b897d16820d5401582251c9a2f646bc86b305a2047c03186bb158600f45a0804e807b37ac4998365108a00f45ef847d0656181201ecf0309162c9c1da8a95008900ae00388e5140200d400d897d140a281c01681f516820d5478b80231cf2012471c8dfd05063e0420b8005005625f45028a0703ea2d045978354805737ac10489df023e018c561802b1e062c9c7a681e5008a2ac44998d7880572f7c4e0802b06d21e1200dc0070e8200d45ef85b906ee001c016802306e61dd411f874b1e9a14fc73c8dfd009237ac08d808504ca3c0c5008035009238e41c7833d0506001410489df023e2b0c42f8f5f17be0ddc1b9874b1af224cc1b28a8b052608940018bd911ca01f41bf8e4d140a281c0fa8f81082e3f3401e8b67090e1d9443e87c1056e1e9c410811d0f9203dc6b282a3051209bc189801a807b3c0c27c8fbf03ad008e01e803517be14fc2dc88e513ea3d3435e84a9093a28045ef834b1776281450381f509f23efc1bb837313023c0c6258035009238e46fe838f1f023d7c20b800507662d0432089ed0602229415886b11bd60454415816d02d2082407087c30aae156c04b82871c9a15240118ab10446298c30885d710be106c15986dc80a337f4091403d9776280401a80491c7237f4141838f140a281c0fa8f811ebe105c472800512fa2d0432081b713da074c7e68acb0d623efc1a8803d08fa162c089403d86022c8c5958deb012e0a1c7a6811f1562088c06081e506523dc41e08a11022a0382016c007140a281c0168bbb006a25f43208acb036e2cc4102830111c600fc3378bd8805b001c5038a0512fa07d45a0874106aa2cc43a2818b03b20fc2003c00717be00b40048232805b239435c8009090a162c5038a0512fa2f6435981990afe27fc49b822f0e32000c207400991ca12142c586b9193e281c5028009082e000c4358bbb14120fda004c65117b224945dd897d168202d419887dd163d001e2ca800916d62d8c5ef837b06f21d2c01a82e3047e22444c088e5140e2814003802717b100265ef837b06f21d2c01a82e3047e22444728417193e281c5028651000621ac03a88f5000e1e9c2b580090965001e0c087c1000d009e06d83b7001300fc0b34007922e187a002cbdf0012224c013808102ae001430f84eb005900160048893006a2f7c00388e5009238443ea8157011600144348e130432007424284c3081a043a003c157097a00244498bdf010200d40138199011621a47098e110432012400385ff0c76097415c87610b3e12ec08785b70b2d001e5ef87ad0006001c01383bf0e3900b60138199006a001c024800911260a742f28003077e022c11482d904ca1f0c15d88ac804f00f47818939006a012471c838f17be1eb40038bbb1cf20cf46538bb717660024449808b0f4a1f541418e1117ba3d344a7802d032e064c0d881af053a393400189c71586217c0138bdd129e2edc5d98e131c22212c42885ff16b22df43f589bd085603944f980950ba9009e013817300d1) (ReplayFast.packedGroup 6 0x38e4103800313f624a45a0856103ea1d044e485bd105e02dc5618b2b033e17647a6807a801f00841f180170002003c0068f5f10d639e4437822f00162f740248e391af228fc1038bd916ca158c5d98bb705be07d46fe89fb1f02028411f89b313e227241a880631112067c56187411cca02dc00d4021801e21ac117811a801f00d47268d79147e06fc005800f009238e4103886b045e158c4fd89c91cf22b0c01086bb1f0237f43398bb717662d945ec892906a200347af8bdd136627c4444819f1cca25c400dcfcd10d639e46bc80491c72001472687410916291c6f58fbf12663d3453180770b1e0b2440e400f806a002c024800d1ebe21ac73c822f17ba38e46bc8a3f040e2f640038e4d00ce3efc3a08deb00361fbc0e38dfd1e9a17fc4e485cb126601e405b8ac30c0a3e042ec8f03010d003600683e707c621ac117811a801b00d45ec886b045e012400680270ac6017c16f86b50d7a2a743fd823f06ee0dcc254834b001e00d4435822f088a005408d400f801e028404284a3010600ac3e189b2805700d405c80cb07f9009e01a8f81001a06d47e6886f10da002c4c18bdd1106237c18f8027165e1164348809f0d11009e5ee800700ce0d447df8e4d1af228fc0df886b1cf23c0c19e8bd9009238e40028deb003602bc0288dfd016e3d3442f885514c6118c0088d65011e1152006cf81001900465ee8a95008602cc220805300e1003601a886d10de002c1ef8bd9154e3c5c5ee849910d639e411780491c7235e451f8207000a393416f8563047e37f44fd82c10e4222c43398b410d7627240318d650ed203541aa888101522b0c38a858f128e21141848a5b1e9a02b402a82a305122c9c03a400b8332016c2cf800b06f213a42cb400b806a002c053819909ce004402d800d17b224a43a580270d662d040528081065e20bc3e184330a4e01fa005cbd90d66002a013c035001a16d417b82e7034a004402d8bd91252000c2cd84df065a09540ba802f002a1b241bf896b0609002e3f280691682002c117886b07e5002e01a877b12fa000c00387bf0f8600345ec892917ba137c04e800b0076009c01584d6804f00d43e087c30ef6009c0068bd913c209f44eb89c301b604c40bf847911a602741ec406997b224a403480350ef62f64494800300020f8c1bc883b063a2cbc3ec84ab068a1a4418f81e312fa0c6c5dd809480d326cc006874b17b2000c2b1878b0b8a01965dd831a80b7016c5ec892900d22f64001800700ca0622034c7c3006a16ec62f85b717b21acc02d8b45001a24a4003800301622f6435987e517ba16ec02d8bd91252001c001806100da2e0400f80688163066416c8255005e2f74052882f0162166c2cf84e702ae018410985ff11e102c60038003170a0182052c0070006019204ec657013a0952034c5bb004e2d1402d8bd91252000c207897d0c8d016e2c48010804f00341ba80270356087a013c03517ba0dd40068bd9000e000c00880cf0bfe0294034805b007615b45648b0900ba009a052c375001a004c10f4011845e21ac16d400d806a0dec00686b701f5003601a800d002202945ee80c9018a00d40d4837b063a12a440a800d002202940d68bd91252001c00185bb01de137c030803b12fa1b5c2d885ff018e10f4005851f0d9202c43018341083e0bea064c37b063a12ac3bd80c9006a2f644948003035a2d040168761000e033420786f501fe2aac551887d087622fc4638b8117d6019432540cf800e000c03040c5806a0dec0be81ad001a00440528bdd063a12a4255877b102a2f644948007000600ac06787610b7603bc59784df12fa1b5c34b87650df6091c03480c5087a05dc36480b1069a0442067c03506f6003400880a517ba1dec5ec8929000600ac18e84ab0192033601a81ad17b224a40018761165e2d04016897d085903265ee8035001a004405281ad17b224a4003800300ca1d841bd80c90e1e179a064c0d1019a033c26b4095806a001c1f184e3001501c61518070808f00d40238327012902f601a8bdf07c60da44e040b7809203f205ac3790c3e1f1c04e40af809238e46fe8283000a08244ef89c91c9a1aec1118286815b08f411a89d50769029e01a803705490296117886b0125004e00980170452024a04fc9bf09221ae2003cbdd02ae001a048c59f00d5023e01a858f03be147202dcbbb1596016a046c199040100e601c80348103000c0c183ed020500e6093803880ab0be4164812d00a500ee02a8080801f003c01d408b80aa2302044c055016d015e02a8056810f01540eb407b80aa106a03cc055011101de02a832880eb015420e407180aa089a037c055014901b602a8a0c80d3015404f406780aa174a032c0550dd9018602a871c80b701541fb405996de01563d68bde803b38e435d80b506ca398c732801d01e20af2029c39717b9013e3b484c4808b1d040124021851e217c0a980c0803301d44358bd912fa00d45dd8bdd008a000c1fb8acb1592008400c80490116055c003805b00b2271403488c1040a19bc391889e808b026c01a4043952a0d3a00fcaa31556007a01fc157006a2cc4154893b07b500c61498957091d00965ef87ad17ba055c003801b177603d42ff8087159a00c403d818b065a00d40ab8b310552009450a85590aae0462018c01b12fa0cb45dd8bdd02ae1eb400380f50bfe))) (q (q (ReplayFast.packedGroup 5 0x6b4001861f17b219c411f82f1063a00d45ef8001044a185c1a3801c801b002c008800d002e3d345ee80991cf2007c6538d7913f6018c08f8ac3078a00c400d87410031007e005800d0022005c5a08dfd1e9a2f7404c80051cf21d046f5820913be018c08f8ac3078a00c41e58018803b00d45ef8001097610c410e401b800208843398a4680333e04005803500022f7c7df844100ea0a8c0298041084e01ca00bc4650001005615080008023012471c400d9e2e002e00080c3006a2f7c000800b044a1d44300821e8017219c00c801107b62eec00687f717b224941a586b31682002c4be82b0802300d45dd800d0fee2f644928011006e2d044f882fd042e01aa008c8670e81002e000861700161532007c02317bd00364c7800080172d044f74007806a000411281388007000401a8221044a024a000cbdf1e9a00d40058bdd0006001c0008061170a3efc0248e391af228fc1038e4d037e2f64002800d1bfa27ec49486bb13923f341a8800f1e06175c00a805915922b2c04b8d650d662d0424587411f0200b46f580dd07d6217c008800b001a1d045a08bd90d66000c0038001002a016456680610bfe006405f803f12d1004673c80a9011e215422a8010802b00d4005800f17ba000c003800100c22e1402481570bfe2eec00b8015009a3c0c7268d79147e06fc71c8207001a27ec4e485d71cf22b0c42f8f8117b224a46fe8fbf000a1acc5a0874112fa00b46f5893314c600745458031088201d4151805306ba163c027808e802f2eec0008bd9125225f404a4015806a22443a580b8801f00d40018007000201842ff84a7001e2eec05e831d06da0e4405c8890801f00d4253800f06da0c72007c00b17ba000c003800100c20164566800f07ce0c04023400f806a012471c8d79147e081c00689fb1392001c5ec800b001e00ec73c8ac30b96001472686bb1bfa000c000805915922b2c20a8d65015217645ee8061170a17fc5668f81007a129c4948fbf1702109c0da874b1e2e1bcc4f88561108a122c0cf80571ebe19fc32d82ee801f00d40248bdd0006001c0008061007a2f644948b810bfe01b4213804b002a000c003800100b22f745ec817d048e01bc37d800e802b017404586ad002a00d40248003000e000403085ff17ba2e1401e804b00b22b340aa84a717b224a45c0806d029e29642ad801f005200e4401401584aa05d400a801f0cc9003e2698032801b2f740018007000201845c2802500161d02000c0210002003c0058bdd000e019c0068f5f084e3c0c00b83010049005e7268d79147e06fc4358e79067a2f644368bdd1f02001c0338fbf063e1abc43783df0092) (ReplayFast.packedGroup 3 0x299c3e18017001a137c05a897d165e1714004831d00ca2a6c03e8696802f000c5dd83368027005c02280030026293a00bcbdd006a0004001809b140205742cf819917b2004c49b87f7154e1acc4f884df002e000c5dd852e802f0fc404684330bfe2502009c00b00062b2c5ec87dd086d003e000803517be219430b82250296137c2cf81570b360674007834707c622a40178179006e1f3c04888ed042218b426186c8801b1dec01a4003800222d45ef80350002089430b800305da05ac16781e90145000e3a080111bfa000c0028e791bd608244ef8365126635e2001cbdf000200d41108225001a004c16d82df0336)) (q (ReplayFast.packedGroup 2 0x2eec00482fd1bfa02ac359896902b220840018001006a2f7c008800b1f023d346f5820902ae0d447e6838f05062eec0098f5f1f7e001404d80c30e76277c0078007023e07940608088801b005400880091bd608246fe8283000a277c6bc811f126602ea004cbd900022f7c01a800317ba1fdc5a082250156) (ReplayFast.packedGroup 0 0x306ce0014022800102ba00165ec800300022f7400687f71682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a0000080800000000000040000a0009000001820200044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a0000080800000000000040000a0009000001820200044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a0000080800000000000040000a0009000001820200044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 45, 53, 59, 60, 84, 87, 101, 103, 122, 175, 183, 205, 207, 218, 230, 235, 243] 0x808400400a0000080800000000000040000a0009000001820200044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
