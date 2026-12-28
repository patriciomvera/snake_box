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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13a4292428d8ab6157407c40c597b21ddc062877285170a7407c42898122037a143ca81150e03ea142c15303c10a0e2ae81530a510a062ae81530a5509fe1a0855b04fb154c610854c84f704142ae8153041e061a13cd0210c32408a13bc8c717d509ce0d889a684e3385c716426f9cc60a84732426d8dea22aa103cb95040d04268028109200d09ae61882da84d33dbc22e8f7084cf2e545cc81e884b72f7c2478c53091509663818bd884af3d247ad424d8fca2d044be822284933e9c0838fa8848f2d0458f4245a04a0912109c213205d0916109902c84872ab4359820884831c8436b423b891a2f7a11cc417187e1062113cb41162d088e58c8ca7162d087e41d883f17d508767ec855f1fb5086e80c85fd203508664d28c991345084e814810b205508261048bd8841b21cc43880f683eb28340fa420b976e2f2a104c77318fa1dd2103cb9917d50816437886d01ed079e0f38bd68407315424641dd83ba2f7a0fbc7e5163d07d650580f683e322bc64688a683df08b416d41eb89162f7a0f4c9e313ca2faa0f3c75718fa1d520f1c48f17bd07862948c3f0a55077654f83d30925076e2a78c450aa1075659787e503a32d040dfc97d162d06f64bd8949134906ee1b3836101e9015e292852d00ae156c07c41b9973622920dbc10110c61ebc3d341b588b6115c07c41b397ae024407141b193ce278407d41af89c217920d6c75b17ad06a653581a883570fac1f680f4835329bc07d41a78ebe2f5a0c2c3df07b603d20c1c08701bd04de5ef836b026d0606825905a826704cc762417f82663b0a0bec1331d8105ee0998ebe82f304cc75e41118222376a0bbc1111bb105d60888dd682e704446ea41718222374a08ec11d1b9905be08e8dca82db04746e44163823a371a0afc11d1b89047e08f8dae82bb047c6d6415b823e36aa0a4c11f1b51051e08f8da68287002c6cf412f825e35320a0c12f1a9504fe0978d48827b04bc6a340b3816634b2090c1211a3904ee0908d1a8247048c687411782463432089ccff0226045c6784139822633b209bc49f091904d61f380f482673ae40008eba82632b2456580f6825334946938096823f368c0808da4823b37046e187c2823336c460d8db2822b37740cd8dde8223373c0828dd0821f363c6c68d63182a3592005c00b1b1235e2005c131026604bc6a7811b1a8204a469881211a46047c088811502320474087800b20b2415c659400b80163302087c10f199d047608e8cd8823304646734115822a33da088c1111a0d047e08f8d14826735446b04131825e046c0598d751aee358c6b28d511aba353469f8d2d1a4a302469341138226336c07e8cdc8227044c66f412f9a86040c6a2411b816604a469740b3825e04c408d8117022634046818cfb19de33c46758cdf01663372098c1231a2104be0908d1e825304a4091811f1a2504a60908d20824734240018d0a8243345c07f8d18823f044408d8d04822304540888cf4822b046408a8ce48233047408c8cd6823b047408f905720aa32c208fc00b197d04760878ccc8237044408b8cf2822304540888ce2822b046408a8cd48233046408d905520a632ba08dc00b197904660878cca822f04440898ce0822304540888cd2822b045408b905320a232b208bc00b197504560878cc8822704446688113022a413c8268ca8822b002c65b4113821e3312088c111022641448278caa8227002c65c4111998e043e5e98cc280172f3c65a40098012319c005410d80123194005410b8012318c00541098012318400541078012316c0054007801230e40054005800a2fec0034105800a2fe40034103800a2fdc0034003800a2fd4003400180022fcc001410180022fc400140ff80022fbc00140fd80022fb400140fb97aa2f445f340f997a62f3c5f240f797a22f545f140f5979e2f4c5f040f380162f3400440f1969a002a077cb4b001503b64b7800681d725ac00340e992d2001a06ec9410005036e49f800281b324f400140d7926e002a06ac7d7000d034e3e7800681a31f3400340cf8e36001a066c719000d032e389800681931c4400340c78e1e001a062c70d000d030e385800681831b5400140bf8da6000a05ec6d1000502ee364800681731b1400340b78d7e001a05ac6bb000d02ce34080028163001c33f8004815f001c33e8004815b001c33d80048157001c33c8004814f001c33b8004814b001c33a80048143000c3398000813f000c33880008137000c33780008133000c3368000812b000c33580008127000c33480008107196c004407b8cb2002203cc64f001101de313800880eb188c00440738baa0022038c5d3001101be2e8800880db1364004406b86ba0012034c3550009019e190800080cb0c7c000406386360002030c3130011017e186800880bb0614002405b8306001202cc1810009015e0bf800480ab05ec002405181920012027c0c7000901360628004809703040024049817e0012023c0bd0009011605d8004808702e4002404180da0012017c06b000900ae03480048053019c002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf467938f3a879f3ca479d43cd9e523cf21e5c1751e2504ce744813287933a2c09943c79cc239d21e2ce5f1ce90f0e7308e76878338d472443bf9c6e392a005c00b1c490ef60058e22876f35fc0a34113876e044c6ab43b79aa635aa097d033025d05de818812e82df40cc81b415da06240da090c1211c1504e60908e08801704840058e0e824704e46f94121876e05740bb816f024604846de43b7827237da1dac1391be904be81a812e8427409c109421ba02e086a1d8d01504350c76809831c8623404418e41099fe20422177cfef02110ba67f682ee85ab3fac17742cd9fd20b320bfcf9902fd05f67cb817c84933e5412482d51f4109261248fac82eb3b5c0ba41739daa05ca0b6ced102d90b5e766816285a305e416b82e91d960b4476e42e985d23baa16bc2d71df104ce74d813282933a640a4413d9d2a04f2175ce91027505e61d7817905d63a3c1888ea085d70bac75743af9cf60eb673383ab9ca20ea671d83a79c560e8e70a81719bfe057e08a8dec828f364c094411585a604540b8815f1b6a36440a34115822a3782169cd7d0303354c6b3411799d6045a0a0cce9022d04be0c0812f02824102097c12f209106060c082d3028240fa169c12f208d0426084900305a63fea084c10920190bbe177900105a63fe2177c10920150b361668fff05a63fda166c109201105fe0bf82d51f4905fe1248fb082fb05f416a8fa282fb09247d7417b82f60b547cf417b84923eaa0bac17502f60b44772417b85d23bca0bac2d71e0105ce0b9817505a23b8a0bac2e91de105ce16b8efe82db05b40b982d11dc105ce1748eee82db0b5c77e416382c605b41688ede82db0ba4776416385ae3bea099c13302c60c44754416385d63ada0a4c17f02920c44753414985d63ad209ec17d027a0c44752413d85d63aca09dc17b02760c44751413b85d63ac209cc13902ea048c6dc816c827304546f24129825205cc0b181491b6d04a608a8de2822f04f416681290276045c09c82ee87432ab45ec42b585e60a4407b86af05690e7e0ab8262872f066416d439581fe021403e439197be127c17e4145820213940a68144856703fc159438d81fa0ad21c3c0ff015201f2142c55d0509041e0838a7b1579082e080819f02ce0512004c00904150e1607f82408487090c5ec4303847e0c0a1c1c847041e363c6c6878f0f120c4c0938bd687031134622844e8087010c027844a86ff0b6c61382de830f04142ae816103f2054c0c3437d926600245a18aab17950dc60008944821b043432840e381c62f5a1b7c49517bd0d9e2498bde86cb12445ef43618eae2f5a1afc75917ad0d76081871e86470004191435b80061b2a1acc10102890d5e08384dc86ab03fc03e40e581ca2f5a06fc0df17ad03860708bd6805b03f40164353800a0d7a1a8c1010f4d0c5e0038316869f04345e243498ef22f621a1c0ff0dad0cfe3be8bd8867b1dcc5ec433b8eea2f620adc77717b104fe004865c8247056c09f8d971b32043c6bc8d7f1ad23544091413f827e0cec19e813f1aa2048c6b58d53027a0b34094813b022e0bbc09c8ce917fe33aa19ec13f1aca35a46a881228677358c6b48d5102450cde70888411c250cd61e981b508390cce27580f4864303f44bf86b10d0d0c7e58d8c9b16250bbe1778cfc8437086c80f431d8436407209fc13f1b0904a60948d28859b0b3469b431b84560b22132c261183a0992164c0ff07be0b2218cce631176399218acf6f14e23dc2189c84f042e03ec00280f886233a7c11f8e9c861f39c47318e65186d0c3679589e91e590c2e12c80a911490c162458bde835706ac2f242c783620b1c07d430197062dfc5f542fd87a6124217dcb4105222c4a17cc32f0bf6149217acbd701ca2ff407141b98e0206e2179c7e90fde03da11fc93117b108f611f823d01e90bc638087728533066416d41438ffa1ffc07b411f8b860a6208ec0fd0d0d046e3fc87f301ed04662ac81e0822325f459389ac8167116422a8be8801704641788111023a04846df811f001635440598d590286043c6b6400b8286043c08d8d711b0e002c6d042f1822a37a208ccdfb1bf20bc408c8dea85e304846dd816f02ee057608a8de682430574178813f1b0e048408d8d7285e3367409f8d831af104fe0908d6f1aa2048e0898d548243044c0598d5a822704fc17882f30242048c177811285e704a469542f1859a34e2177ccf90d6e33ea175ceab000e3ab2174cee7000a3ba216bcef513023bda16acbd91f362ab47ce42d39fe62cc47fa4141a076043481e412fa0860024822411b8166357c09782cd023634f2059c14105a604a405942d3859a34ea168cedb069a3b62167c4df00ad0b3669982591a690b2e6c68d8f0f3e1e7407d42c9811201f2163c94f13590b1645b88b503610b0e0008369064e0c8a160cb1b193a2c5215fc6e1110d0af655f82b996522c6215ac7230d1a1a1a159ca070dba1b5a157c7210e4603da156c97d05572c9c58c42a997b21bd43ba80cd1155033e41780d1017603ea064cbd90192033c3ba42a7854e233c0f440d19056034441742a791a223540d842a592521f0441542a397b224a441582090f7e1bd407d42a196de327c5bb413587c604d214fcb15190e2c7214cc34b0a910a5e5608ac301ed0a563c180fa85271d745eb4291930e262407b428f8b3e)) (q (ReplayFast.packedGroup 6 0x38a47c08bdf1cf213645c28b891c7217fc11682290456153c25b900f0812043c09c824d1fce0ed40058deb1c0a0f040b18e211c3a38cc7188e451c82396c72b83c31ce604cc74283cb02920f442578b411ffa39340f88278895f06c41548b5316aa0a7a082c5630bfa118c25781050f7e034407c882d0ff61f944238554895f06c437a824306761e3c0d9443997be150c0668365098612d411d8439045208ac20484f08873062c16e82e7087200942ff81570a02018c2108b850a4a149c2d584ac887311940eb81cf02ae070c2d584af087215aa286cfcf1fb913560b0855d03b509e61868f031e8213645c28b8902e63efc71c8f0f1c823c8c72b8f371cda3d1c74083d704f107c673188c51cc903362a1836517b212541d0823b0ace2d0426786b313a62f643598b41074227944f180cd0f7e034426a882d0ff61f943f987f90df6211c42180d501ee04c423288ad00020094103823d0a1903360d8810305521bd4121833b019a1e3c30c834d03e203843e1854d006e0a322c2c1d708c915fe2fa810c8acf150c1b28bd9092a0e8411684d30c322d042b3818b05b915e67a9826d9ec63dd2094c1b1058a09b2089c6fb1149043e089810f025115de0578bd90dea0a8c19d878f01c115d61b683690a01159e35981f303da159c4e94573828200fc08b427984f204f47a2816d1e660fbe7858f1e84f309e47ac8f6707dd15c60c5855e8ad711940ab81cf03ae070c2a885ab095915a65888b0b16e1159e1a685488acb038c01480de8ac7023422d82388ac338441008e1288db3dbc2368f708abf03e42118555806e1192248c9e70921153e6d981591b61132609884c88a8f03d403185248a8b12b42a6454397be128a2a0c08b051914fe59885148a7738444278e128a67186430484d28a4338e4720451f8f7e22b406a8832872f2d4c5aa8397162514760ab825e89af0bcc26b451b83b2119228ccac9098d041e06688bf03d2041c5f545179cc6232473244b7965e2cc40ab852500c61404013802503850a1e7b782871ee10fbe1f7840307e212da28ac1570a55144645580d31149002659e80088a1f1bd419d450d97662dc226ac7bf115e035441644c792920dc20d4cb9b17be131c2408b9b07422f6426a87010352299c4ad80fb0d660aa2263c481094610ac11684d30bfa024420b44af895e180c2ac854c896f0fcc7c384b7098e3f12283c37706e603d2281c235046e03d2280c229045603d227ec9d7192e276227dc6a913ad13de0c582dc89e32cbc12644eb9c22211c70944b79f9a08741fc8fd11fbe12da26ecec706623b2226dcf8f09663e4226ccec712ae3b22256c5590959135e3d4835089ab2e6c38081b901a622aa269cb75194e2dca25cc3ef08060fc47c383f302fa12e2067c8b3019d134663689aa899f0e844eb86b317b104464aa8110899b00dc07c412d9b1e3634093c127025a03e2265c35101ed132607b87ab06a1033e45c8bea81773d9c7bc40b7817602dc41a407f80fe0d52055c0ab014a02dc06744c782fa3eea038c07117d113160d880fb12b6277225fc4a3047512f64a889a889770bcc58a44b987f23eec25b8fc51fa23f7a25bc2ef05aa084c188815d048a05da257c54f095b155c5f444a5916e03ea24dc2f717d112565ef8365189608ea249ce411cad12462458c970d562d044ec448f965e12364d38c911351122e3558b4113ad122645b88aa890f1a4407b44858aae16d42a84483916e1be4455448197be128c1b2447f8d16047223ec6991666269223dc6fd068511e63fd82da85cb0b9416f446b920611aa23bc0f708b2047223ac8ad11561efc37a81b088e7182430c8b6e88df096419e446b8fc223da234cbd7006e04b40704465838a30640e54463865a115c20d44058362230c2024461846608c4204445f8d1e047222cc7f50fe203da22ac19501e903ae4e989d701d6033a226c6910239111627284e301e9110e018828888831fdc5a08b12887f23f421ec7ed11ed10ee0fe803b03890cce274833285130a245eb42f982ae16b419782f918ba148a21bc347064510d60a981c888670ca4191443183f207f40da416582ca0d62217c5ad02ae10b60e08c250385108e0fc81fd01f110862ff841f8122104a160c7ed165e0b0220ec5eb0bc91046176818b05c5103e5c28abf16e1102e395834288130de41bd80f4880f2b1456380f6880b07a445e81b088073de413443ff97ae039460380e082f73edc7c9817a876f3dcc7c143af9ea23d821d6cf2f1e850eae7838f1a85d73c1c79042d785d60b5a1d4ce691cf90e9e7348e82874705c472943139c7a394a184ce3d1cb1057e0af8e2c822b045470342d19bde381a0bcc1151c01058e6f78e0082770b4409d816302f23b3a168c2d11e1104ee184813b075e3a4a184c307075a39fa183c2d3075639aa169c171075239520b8c171074e38fa0b8c15f074638ba0afc14702e238620a3c11502be380a08ac147022a37c203ec0ff010e08dc03e4241908e083c189421b941a1b6c07f88650dfa09020c0c309060d044e08983b68253044c6bf812905a636520a3c113028e06046c041098212086a1d8c10907610bbe17783b087fb3f547f243fb9fae3f8a1fccfd51fc50fd67de8fca87e73ef47e443f19f1605fa1f7cf6d1efd0fb67b58f7e87d73db47be43df9ed63df21ebcf491eb9) (ReplayFast.packedGroup 6 0x5b60bf83f2827b04f40b641398272387a26ec1211c410fd62fe83f482eb17f47e3417382e613740ba8f148c8705cc78845dd82e63c3a0becf8902f90a5e14b864286e3027c1b843db8e4a17721a2c37307b60d12326ca990c99107e2fd841e8bb72f7c260836306cd14664c18518899f130426744798fee11e2219c85f0dbe102a1a3c4e3068e10ca0d9cbd7094606ca1c3c9850bb508563488214846f08dc1f3838681df2a9407742c389c60f8c1a382c285a30b5c1684657929a28f2076cb2f01d919564aa8b271349194e5cd8b748ca321845b8464d8dce1932327c695135519364aa8b911479192e0ab825c8c932484435846a8c8f3e1c0be46458d6620aa016c0530059190e07b811b0f82216431d464182622dba31fca01171218f642e85428c771ecc1a845db8d5a176a31cc83d106113be11f82de89db13b427780f4876b0ed41f940e5807e039231bc14702be09c42b08dfc85eb2f5c04582f48c033dd4124c6011f0a0922130c049009a0982066c83d019918d649188f68c67008400f812d17ae16dc5ec4371852e25341b843b79e56313c796417b876e05ea318c6b313ad18be0e58c010391098e0c9819701e904ae08d8b12824b12b4092812b0519012e12f804b04c518b672683191cae39b2315c03703fa0732145c29b051517be1ee85ef0bc9110e5eb84a308862f5a314c8390f7e20ca167c5fb065a0b3a187ce73061e393472b40b7934e03b405b80fa89e713cc21b46278d621f8c346811c83e307c428b80fa842b1f8c1904211842208545f446258bfa3f12311cc3b082d15462dd85508c3f0cb430f462190d62e6c5bd461f8836301c20a461d865a03e230dc9231149000e2b5800301f1184e001846701f1183e0a7825e8c1b2cbc58f4039807203e20e3c0410052071a305c8fd0389181e1868f328c0b037c02480e0892f0f4c2608496841f3844709820f042e03e214ac7810529056e359815a8b3b01ac07c4573809a012412e44db82ae113601a8255832e070a129c25504a614921f8c10f1af106165ef8185097d06a639687eb0d5e11320a0c14109b6167479c8f471e6606a21dac4db07e105ee2ce84db02f50b360a082cc8493136c12442d78ae60ed209dc4dd05ad045e2b984dd022e04ec790416d89ba05b2183c573022e0c1c741417389ba05ca1e5c4dd079504e62b98138824715cc0914115822e15cc08a41218ae604821d1c573022e0e8a169c573022e0b4a0bcc1170ae605e2301c1170ae60c1c73e415f8ae6045c0af41478ae6045c0a3410f8ae6045c08741718ae6045c0b88e588783002c1e043bf80160efa177c14105dd04260a08108876305041d842e982820ba216ac14105a90fd62ce83f487e716741f9417d89b605f20bfc4db1f1a05fa300c59d1f7117f62ce8fba869f2a741a745f597ae127407145f18e4e1ca409845df81ea04d41a384468bbb23fc2ea41a3838600ac0e4419f833e068c07a45818b022cc411145db8e461fe422f45d9898207aa2ebc1990385175649287f711ed174e5028a0701ed08e61e981b5047100ce5eb84a70066037a2e8ce63057639922e6cbbb06fd172e1b4836d01e9171e4358b9b16dd0bf65ef84a305f917160c982da8b7b2eec22045b9894608e22dbcd8f0f1236322bccf4f04d215e22d9cfd90ad63f6a126c5fb049916c64918869022516be4bd897f01ed12ee59784ba8b5325f458c45a597be0dac25382038406078a2d1cb2716390ef61d0825a801715cc1de800b0ac237f2005c139001516767d98acd1f6915ce6d881591b6505065a08ffc822f045c2b98bd70d36050226dcf911f1e136c2ccca9f17ad164e0cc85918b72165a2c7c3371bd5162e018859f0aef055c0e145458f7e211c41940bf832e151205ec0bf017a0cf22b5caed15d603ea2b3c5c70b762c5a21ac1f9086915565eb84430a01153e2b1846301f1125e25184968a8b00c401644bf897e2f7a2a1cb9b09a514fe5cd861908a1122637a84888a3b1e143c38bea89b32f643c086f5067d13465a086b3023603aa1a4cbd90f021bd41a444c98b76165a25ecb270a7d12e64d589ad0d362cc40e140798a4e149403c84ac870b1bec1c241e797ae243c34c81e680132e6400444b789822d0426744af96222c2c5b7434586520d1221ccb410d66274a076c9a701da2692213c69b032e00b2212c0f702361eec2644345868a0c8a210cbd90e020822069c0d31059107614681da80ff027403f43978c02179c2f243018f1a1e2c5f542e583320b72153c4c1060909f641c87bf106909e60d884bd01f5016e02d80f883533d147ac8f670971041626889ac81df2e5c00440cd907203ea03ec427084a09f2031c21d1fbd009e5ef854306ca0e8406682df092a0dfc23c823b168204145ec86b301d612d44eb89d301060b6c0c9837f17b21acc06180c908f216545a0822301de20ac1728b31004e2cac4f181a9072e17f4004824d17120c04153878b06ba096403e80f500c610820d4c57f0352134c307841c849b024428e41a98f86186c1a685448187032c061833a820b2d041d084cf17b202ac35989d301d620ac08182a90aee1f0c1a686190a9a00dc14640cd84422f7c2a1823b0aea150c24a836517b210e43598b41099e033478b83a104763e3c2b98d5113ce06a47af8105061a3c0c5ec86b31bfa39346bc8e8d1f66))) (q (q (ReplayFast.packedGroup 6 0x5e41c2448d87420e02233cf6f08ce3dc21c2c2710b1e0efa143cf6f1ee211b4309828686931b741c2433f815e02b414a833f18e20d220a5ce63056e399205cc14b06b102d605a80b9105d00d601a8bd8858f123434a82c68a8b151431481c8873b055c1ce4035806a16442c4866d0b0e196c5038a0503d60e844be86e8806b1a8c01a822f0af6160c0ab839d0b1219b42c38b450ad2134c2dd86b31056227412d82428dd316ec26886f5048516462c1857b0b0e16242c84035806a162416d41379546275a06ac3d3026d034e06a80d28d9f04d40f546a397be160c346415982b2072233dc9d918e2277222fc6af08bd18de42d83848c0727b407d45e785ce0b72188c3110489178e2f385e917d100d601a872517b10e762ff8b850a4900d601a88ff10c21bca01acbbb0bc600d448186ee806b2eec01a8a05140e050c2f1815717be15ec2c481c30d3607245008c9f0cb6160c2c38b450cf617b430186ef120e23ec31b839d047518de49085450c6e2afc5848af70056123408181b08cf7149455f8b2712fa2c7a31bcbbb0b0615ec2c482a1172a2e64352897d048e07a4294802b096e14dc02346038b0615ec2c385890991178e01a8a05041a21c4503814305221ac422f43bf8d9e354431b41418cf60efc0a043ad8cf60eb208bc6cf1aa23a3408b43079aa21b3c18343d78cf60f5a12bc67b04ad04566a881148747354436783a285a7354436782d282f335440bc45df9aa21b3c301415f9aa21b3c0af410f9aa2043a138c6cf04e105c63678d5102e10f0636783c080171b3c0058e351c95084e1df8212848b0efc122452f8cf63d12191c6cf1c650ace3678e30816f19ec7a3403597be055c2bd85890df2240c0e188fb120e2eec2c18a990d3621ac05b83230bfe17b42b48b7516e2103c5848af70a5214d41908543172a1a4c09881e901fe0acc25b848d0452096401a85de8647160c2bd85870a4a0c8c4aa8b27006a086205bc1570af6162448181c30d362a640d181c91776160c2c38b450dfa1ba455f8b0915ee2c2c37585290a4a00ac29c85ff020605145ba8321026203fc15986a31242227401a8545016d0c8e292852f081e178c119823101ea14dc1914081813a02041aa46fd8de214bc025828c8df321ac379cbbb0ddd1bc62ff85ed16e107ee0fd81c8848f1fdc5938bbb157e25f412346ef8baa2f621b0ca990d360d8227ec1b109f9129645a84a48ddb05341ac46eb82ae17b42924075954e10e2038c52900e2149403a85288dd32b3426444118a061042372c26f1c9915ae2b681030ad51a9e353884f0d691b8e7378e3906251b7e35980c501d51a863598b41105d11fe350847e874f0e9c09e46d996622c5236bc5ad038515be0a7856e80d72c9c55f8b1480bb01ac02e80f88dab248c42b843e8da7055c2b746d1876e3c5a1dfd0210c32408a187c6cf1c660efa0d6ce5d061d069e0d68c6b034d0ade15d82b701f105960a681648d9f389c1178e288d9b2f7c253823a8d9714b460e852888ab18947e8419d833a1152364c3ab07530ea409d46c7875e05ea227c44f182611420a3cd5117b235e42db814687e335441f846c58bba3c8a28ac59f0a291b0e4c1898501ed111e07a80a9088d078e24e81e28c3b08b414c4255806209521a9c61d036a0d4c07c46c18c2204fa1a9c28d06a51afe09e8e6d1d011aae355884f06b515e61ea80f48893111c6288448849315e412446bd84420b820b4c169028904f6746813c82773a3409d41499d1a05221e4ce8d079104ce74681328a4717ec0ab852318ba149235dc3d3088e112c26180b28d6f03d40a686b68d73185c051844a8d6f111414681e08d6b1fdc492882e86730ce4191412b968204aa023c451008e111a352c6090c322dda351c13501ea102421b469f82ae1404044825e8d3b028404d86b30cc118ee561863a8d2f05542ae852a862b0c547af45219ce20c3c18c85208d2721ac5dc8b9916e91a3e0d882c70d2e1232346c5ed0c120f9411685e48adf17ec12f456d8ada15bc07c468b96622b3c56685248c731aac31c46898d66249406846879e5627c479640038ade000a342c6ab107a20ba341c00501f5000e2b6800284c3098417a44cb812a026c3ef87b10f82132a340c7fb05b519fe431886501ed17ae32d8b6e89bb17fc2f58b7682431374090867d1c0904860908e1e8cfb38447098c2d1bf919ee7a0865b1e7d19e6394845e8997101c265467787ba12fa33ac78f0f2a03ea339cbd70e4a2f62338cc2f04b919be01f81ca8cdb08fc16e892283072f5c0c180f48cd71cac39680f683ff07fc0fd8be88cd31b741a14667834a0b8a08fc11f0b860d2c62e854a86df2f7c1e984c106dd19966f582d11c3638742b08dfd02c509ae13582dc86df2f7c1b1836e8cc7140416d4661823620aa21ecbbb12461c9421e465f9776050c49183bb8e4a23da1c9c393077507de5a081f68cbb31545ef465b87d22f7a179c09905e50dbe24f836e8cb31a6c4d2447d929611f2210cbd9154e10821c6c1b5078d0bce179838c883717fc2fe44199cc60adc73243c78832302c20d43c3970a17f21afc3c70786398c7328e5b186e3932065c35f01960d822fecb71191a2de22ecc72b0e5a04c2105c14f04150fd66bc8d51021d0fce5ef83e30bb1041e4638106805714a40e481c300560a320bfc17f07e9) (ReplayFast.packedGroup 6 0xd162718344835325fc0d443d5940a14621a3c3d5068d0176028805c818b03140d8412d82861b0c58b41259b1e3634092812c831b1c0430d4189831a062407a413b8bbe04ea276c921086f215c47b43079cda0e9a09ec307027910ce27686ea884f09c4184426d92fa050c37789970acd05f6136817c8837199415943b39e6a14ba153c3b3054d0ee618c8e6c869f2f7c1e9849f06cd0a0e4be8027044608fc141433f97662cac489834e862f062c13f855e861f1bec15242838ff60b7203cc92900f108465ec8929048507f655f85a283e714b460c852683cb16ac2f484a9021905960c4816483031bec21941419776194209bc18b0b090496002867481b3098c16d40d782ea3f4205acf2b1e5a1a1c301406f8c0e14ba021cf1f0e1100ae0378bbb00e2055c0a0818103ae07cc5ef802b0b6a17044be8567166214a429e8537008601bc5a281f317760c7c06c404397ae04940c4818d03ca309409a81c1006e07f414684b500862fa41588316805701bc0f98bdf042200ac05a83e707c6098a05acbbb10d62d1418f8ac9159601c40ab814103ae06044be82230e0616045958b230bfe17b4294869309a602d406b866b17b1035e5a28bbb10d6248447b80d717b100ae0378bbb03e62f7c1088071028200ac5eb8b45026e2cc44be8b16826f0f8c0ab852904aa14e4386402b924201c40ab8b4517b225f41118b3100560724141854502061a9c26789e101f5035e5ca86a10d66035c10381e9026d0c0e28082e2842301bc5a28bbb03e60c7c37e8bd883e71fdc03741d782ae16ac2fb8524830317cc2ac852682832d1456687f7063d04965eb8157039207ec09281fe81b317c45ec897d08be172a05fc60b04de39b2038cbbb168a2afc3fb831e808f108c0ff84b5008d01be5a2806f0ff601c44be85810a4502d65eb81570b7e13040fe803703820844020854080f31f0434e4071957e0ab2037c1f305b60b74117823f17be25f405f81f305b608b40eb81571f9a01bc5ef822b00e23c0c10e8fbf05ba403c03d826b1cf23e040a080b50bce01e205ac1d702ae01bc16e80b500f62d142e485cf0302148c59880d90dfa2f6206cc97d05b609ac11782dd04461fe45ec830306920c3c02f80d90a3102fe5eb802707a501e61e985fb06ca126403c40b583e60b6c5ef822b0452141c21b80bf17be07cc16d822b0452141c21b81d700e208b416e822f12fa170c11f8b450772109c05a86fd17b102d60ab841b0e3a2bec598802b0392151408181b10de602d435540bf817e2f5a0ebcbdf05b608b416e807b047e08a4117826b03e62d142078abf170a2edc5d9815716e601bc5ca853103ae08a411584c10a0e096a0ebc97d03ae25f44aa815700de01ec5a28a99067e12e42e481e90b9e001c0c0830283af2f5c0138135006211940eb805f0b92173c0c083028a6315d4101871b086d00f601e86d6861f08141a4811a83e739e42988fd91f9a2f7c38c900f0cb23efc0ab84e300de09ac16e86630e263c0c7c0814102ae138c135866305ba01ec0378b4503e62f7c27282db0456141c12d41f384b6009423281d700be17242e78181060502fe28383b9017d05060f9807b1c9a3d7c6f5812302420c8c1878b451fce13041fa8f170cca058c18682b31c8e0d7c72d81330a420f2c74283d1029217747918f37016e0f5c0a08f1f1e1604f4740860b04e238442b0805f0dc6172238fc7bf10591c7654c8b19037a046c1a48bd88cb325f40ab82db04561c741158b2712aa055c54c84ff088a113432c81c28e3b2f5c27f8255088907ce0f98dfc867f075c19f471b8736113238cc22d05b51c5e2568125824a150624e85408dfb0e1c2e5cac9040a0d24098441b88361bf2038c5cb00e11c56098811b063d07f629b85350aba07f2141c1570a52068c29e82830a6e07f2389c5ad0899172e0cb8193026a172c131470f9d0a052221bc2290a0204d421b462f8aea080a2b6cfd90ada3f6a170ce1b056501c62d681570a5214e429b85250bee0a0c26d82c30a0214f417081a30c5e1c3c03d81fd00be12d403845cb8b9610da388c19302d1111e09a84468e1f0b0c386c1350d97140405c453d8a7a14d436543c3957e0f0a385c2411c251c26799852e854f0a9c5ef4707807e00f44d242c795320b1a382c2711c851c0e18f86ff8d162c5a37ec5a3163a2cc4292439f84420e7a364c27106250cfe54c818b164e25540ab81f103961a6c10c431d8dea0cfa122c31d04890eb636483ac8df30f4c1b346f3953206c407d894f097101ce799852f1ea501be0378073039103660ab8465039218bc5988b1915321a6c08d80d9134907c60c5862e8297052c00281f08c17390c30546e3860606042e7460b9c9a18b472b86e28b3b3a0409e41fd88a2011c2ce41c59ac62f5c5ec8d790b6e0e8a017c1fd005e0712163c1b1058d00ae0ab802a8a8303845eb80370a82038a101c20317bd15ae7ec856b1fb5042e47c89010c162fac08581fe8ddf19ac07b86af02391ba633580c48dbb12a408646a389522fa2334c3ab0759078e25a81e28ca32e24328463b82620a821acc14f06b118a65be84d28c1b25f4306443d90d610f215ac0fd056916464348590870b37f41c242a587422f6408d86b31252090c15286f505221342245c22f10d60b6a055c0ab0915184e3f987c10c75164637f8668870b)) (q (ReplayFast.packedGroup 6 0x21c20944d78f7a135a2f9c08f04b9176e63589a88baf26140a186788383055c2bb8c25038112c6047845b082d0cae593829e80af03e41958056817f02fc2ce41f782622cbc0fb42f181f20a341784453831e114a147c08701c506ee0ab828e833f12c4138402d81ea06ec0cf802c8b93188c20a45219c82397429044538b3e10d21dcc61708a505c65988b2f039102fe1f882d71c0a0b847218171077202fa2c1c9e70c9d021604285828b8b137c14685148b3322fc20242a79e060a9a255c4ab0b3116ae47f85fb011e192a2cdc157038515fe4358b6e87bb2f7c25183d304750e9e115837e84e316ac2bf413d87ba17aa05fc3f105ae3814170816304e202fc71c82d3027a1b941d345938b3e164a1b8c6c306e203da2c2c419024905560aa855d0a4d101e5c2840682df166c0b7458382ae097a203c40716e110de49184368af7248c43583ba8aa308345b8454384ae0f7a24dc2e7093514f654c869904310eee48183ba8a5321ac329450d834a165a259cfcd043a1432178c1610aa108c649182f083430684118816706b10e6e55f8620871f39b40a442b1918a1a0c15b41d7959a2c4a0c8c38f073608ea096c5dd0b9100ae015852f17bd01c647888f51625011e38088aa806b127425a836480572d1425980350af62eec0158a07140a050c0238b3112fa159a023c035168a12cc2bd802b0cb628045038a0517be011c5eb8143177625f418f85310261011e0ab85c102862eec5a2897d063e01c416f8acd159614f42f985f70a5209fc29b8047038200fc3778bd880572d142598bbb10d600d401583c30b8218fc2a185c70bfe2b345648acb02ae07cc34581d717be15742ad897d0e0604b40c8858517ae157c2b9808b04ba0ac42fa84ac8af716ec01a451f8a02199a259c0350b7612cc0c5897d04462cc40ef828289cf006c00c801d0abd134679b80b6838b358c5eb8bd91af207142db813a83fb25f40fe44b389662814503811a82770ea418c813a896700d41bf897d006a16ec01584b3059a2f5a259c22b045e2f7c0c58bd9041613dc3368137006211862228135004d0e8e09d83a306320ea2182c6f506b90b962cf828285bf1bfc58942a79e2e0c34334428382ae072204ac51700f717442a04035806a196c1538035140e01ec502845917be196c5a28bbb12fa0a0c30d8715012a1ac433c8bd717b21bbc4cb84b709010a0e5a28587140a196c503892103d62f641d086b300f21ba426840c18b3e055c2eb407b806a01ec060822f140a21b45b58b670b5e04ac0cc82da820f129c2ed407b806a01ec5028a07168a046c4be810704462cc42914107806a0a0c5eb865b0b0e13cc309407b85062f5c01a8bdf140a196c5038b45023625f45938abf00f62c7c2c382e516c22edc5d98305040608fc28f83a1099e2f6425989e50362041c23a42ab847e0b7a03dca07140a046c03d4283806a2d145038a0517b20e1c0d5c07901ed01ee55f82ac806b00d42c1803508c213845ef822d0bda07cc16d8535032e064c0d5405f92fa0b1a01ac57b006a2f7c273805f17362cc45a284e500f621bc43686c304461fec245407b89a60b34328405f806a15ec59884e7168a196402f87f7177625f458b405f8af600d45ef84e7055618dc0eb8b9b1662134c2ff81f3168a0a0c5eb819700620b74232807b00be1c5a141c28304521712141cbd7026a0a0a32cc22f10de21b4361822308f119465eb84a30886289c5158185051226043834637806a0b32155cb45157e2e142a1886f10da0aac3fd848a8af715ec27080350af6139c2918acd168a2e142a1886f10da0aac3fd848a8af715ec23086ea8c5b1fdc5dd85bd11fe17c4276457b806a0e742a18b4509ce08bc437886d0a462afc23c82ab8d860aaa273c4e718be16242bd839d0a8608bc43582da8c372c7411187f90261184e0cc858b0cc5182e28082da86ab212c4164035805600d42c38bd717be128c101409d813a0d522f7c0370381177e3c7835c82df17dc36e412f82de04ba2c1c4e70fee160c5988b4512fa088a2c1c46109c21baa273c46109ce167c37544618bbe160c230433d8df60cf2298c6b10cf111461a68a4908a111863058bdf0bbe18242f784610a61034e06988ac8c17177c01a8bd685db0bb435e41958c863c8a0bbcc7b115d02e60ca80b882bb05740bb45df80e2177a303c62d0b39180e6c786751b1917a6421884517d5177e1168b4512fa2c9c16d87fb0445173e08781628b933c8c265cf37064509167e18fcf1fc20b54084815d048a05da210c9870522272426542cd97b21acc4948420848b0914166821d1fb916fe7818590817f38e47208309017d16d64ae83d48b473da47bc459185d60c34384413b9c720b4c1d486e50275161639385908a831c2c70844cb8f821982001cfd900063f6a18ec31d17b1117e00a800d0d3d10f6481843c87af25fc391845e8793028443684ca84171394114820a82e70f240b94133826605ca1e5c3c90795084e09983ca82df084c0b7415d8426057205bc0b707ad14e605b8f58864702dc7ab413982720c8a090c1210645052674381488567387415944258cfe1092298c67717bd078e0f18bde81ab03545ef436186c22f5a297c4e10d190bce04982f286e302641b842cf80420074167452d89be063c2cf84c88a4b216430945198db618da0d3c1a717ad) (ReplayFast.packedGroup 6 0xf661ec85788b8f0c4c36486330a8112662cf81a287071c147098e1117b235e41c1864a88e3282c2e3441789a2196405b41ff83fe12642388416880b0acc2028dea869f0d3c5ef45c99bfa1722191c4cb064619663688f1e8ca7289c7a7465183320b8a16cc23f124a0b62327c59317bd192e382858f05ad0b4609885bc85670b4417082b30cfa058a02bc28100ad190e21386bf07e209bc231441f8946107a31ccbd91af216dc0bc45dd8ac20b821a7c4c106c60d3a295c5610d910bb60c582ec88c73934364423987a608e4231804901f1149e2958c3d0a4d033606682e1056619f42e745c98c3e381415984051bd6173a1e7c2d70e0a0cdc6f543c187820f3a099c00b077e0d7c3048132822b187c08a43239e720c8a29ccf390a7102de79c80b68b3b3cdc29c42778c8609da24bc6431e4911de2ee8276882b177479241499cde05221f8ce6f0b3904e609c8e468243048472243bf8242391a005c12100150c261df830886270efc18942d7877e390a168c3f105a1043e1f882d6819b043c16840ad815a03321bac5c9082905360c7814c82d3098c0b4435980260d620dbc66b08ed02861ba8496813f027c0db409b8142026a1a4ca070691102e37d88690815178656685e08a6325fc29840cd819a1ed440746359776176411e4413882603d21e7c35f079d18a64be85bc82671c3c09943cf879e04ca311cb4105590bce4c482f28c3f043c16b42f38d5e0bca08fc16b023d182672683190909180e0e781da8bf314bc5ef42d385a604ea1cac59f033a165a083c10717bd0c2e185839488af115c30f428b80420064145808b04420992147c28f17ad032e5eb86990195106e7088e130c42213c2b543b38c3218245b943ab8e120ecc36883aa837324a43e081b8869321bc1a443f587ea106a2faca990b0517be5998278882b105c20a84ab066226aa086c5f9094204321a3c379068d05a6281816901e917963428c810c710ad656482b48bc70cc44d242b582622b2c15a45c58a020e52023cb9b008d15f65ca8628880b37f419b8510879f1484387439986620e620dac1b50c4603e21c2c38506250f3647d890717d509de1e683cf0da23c8a0adc15b17b1058e1f8816281e727944f180f304ee1012262c97d0989154e10088368a9f092c0e145119c0a0b8219ecbd90cd60cf407b450f842e17ba263cbbb0afd03b634c80ec890b396c73840439e2e0c34021448396821912164c3d3059111ee4358b7687372eec1cd447392461c04288406b977601aa218cacd0afa1b620a8c023003e054421181f0880f1ee440743bb8fda0eea01ec157007900ee2d68435086206d401d846487871b840d343978ffe0f5a1a8cacb026207d423d433b8da617ec0ab808f0346050219cc3d308c50c961928338866709fc07c423197b22a9c11841af8c1206ba063c8ad018e2292064cbd90d660322144c50105b50a165ec86b3154e24a4380833a847b21ac31a41f9894608e20f2c23f12420b72071c33317b2260404688e711e21c945ef8bd709460dd41bc837b05fa0e840f28409010e038c5a086b30d1218c44f081b10cea143a0f2c8e711e20234359872517ae0bf41d081e50026091c2cf8b410d6e040c07541e583ca2f5c01b8bdf09460a220f2c72517b106de502840682b3120c262414d86f60de40db840882830a142ed408d811a2f5c3928bd8811b23d4296814109be16ec26a808d0b3e06644768bdf06f20dec1e984a3029a07e430c827f02b10236046845b17be0f4c2dc414d8b3e2f7c1bc837b094607e42b18bd90bb21374231854f029a18aa0acc14d0c560bc20a0c52d11da23d40a08bdf17b21c943968bd707d2327c2ec85d30d4a040420484df04fe167c0cc8157045618ac03f82f082832f7c2cf81990a5a137c2dd88ed11e223d41bc837b17b21c9439585d917ae11cc1a8814107ca08f40f283970bca00d417182e705ee178c25681ff090a154c3e1834d02b2131c33543518b3e066429781570a021bc41e1862b009617120dbc167036d0cce5ef8203094619ca0dbc0f506661bb20acc351036e056227dc9e709f5107626f841c898f16bc26345e1845e17845b744e189c2176e07c828d0be9175e3e1816b11490e6634d83991355024e56481310d5e024a223c617088d0d6622283588b37167c14245998bb626b20fcc72517b104fe261813e82a7054c0fc81c88993063c26444d78d2e30f40aa44b9815e02b43018bd888ef03dc3568476884323fc16d41398272384409081231bd630ac70941f792fa07da0afc86b0cbd041608284b88137026c26b40bf82be02fa112c9c70841060e112818284bf218412f40938126175a079c0f30b3113e6481859a846308c45ec4035806a2f7a0d0c4f9034114c63fa85308c6f2ddc6508b7082ef05dc45642b191920ac219fcb83067d188e04785c88c43007400c820e899b008c00f820e85731f9415c40df807e037a227c61704fd0b260da844e830702a4164414d97ae05340a984cd0305016e295805b03910cae55f832a8c27098c0d1460d9682183212fcbbb07b506ee2fd8329037503be49380ee81130224112825e86b7279c1ad4499894212640ff45f78942126425645f5865a07ca14dc29b030d17ce0ab85fb0ce21b4a14ec29d0be5016e0d1805a83c3137c25681e08b27137c1ba859289fb2d0427e44138946)))) (q (q (q (ReplayFast.packedGroup 6 0xe641ba8bd90ea2196c205424b9bfa13c46f581630bf6117c4be8b411fce3d3c1868f171e06043c71c812102ca04dc29083cb07a2095c7208e790e1e08d409680431ea608747e68fbf033e3e04125404b844225f45a085fb09e2055c22f804b04a21fdc5dd81d7021a0b7c194832d049d0946110897d168209ac06c87fb0b020ca4291424f84c6016a125c26905c108d67268e570d7e0254321419f845a07bc06c87fb032e16041948432826f043c202407d860603e2002c0050681019e10d8387026101967af826904690016002834300ca019c27b818b049d01964c08343000a13dc11f885d031601944c082ff068600145ef84f700fa0bdc0c585e705b60bf40cf8a19142e12d42568251049612f410c8707026e19ba032c02700ca093e33180310a3504de09b860280fb00145ef84f705ee062c2f382db05fa093c03e4343868616342784343800a2f7c1d3820b044e13c2136cfcd04d901f625a83d3033e16e4256807c85ff001417f8bde84db3efc10e826c868312fc1e98bde867b3c5c78186c500860bd218fcfc11fbe12cc09f831785d204f40ae431186ee04d2184cfe7047901fe28080f5026a01fa181c34106a50bfe2ba837e85eb3c2c0e98181050508d61ef8234825f04f4097424587420bf2070c3fd048900e607082f500710bbe7f382d4846b0ed411a40578b5a015a170c3eb0b460a0a16bc5610a210b1e2b08114847b0ff411e4235817608d2160cf17061a0f4211ac3f90c8e056422a812f1fbe08d2141c3b50c8e09b61fc8455047b05647ef815d046b0b5409e417582ea0fea0e7c1751fa506fe31283fa831b18947e941879ece0fb2005c00b07890596005835e82b3403c177413fa01e0ec209ed00f062102c604b8342801f003c36540ad816202b208fc615027d04362cf81be81df1f94306409f801e0d6204cc66717b102363328bd8810f00ac184406b8b420432034c099013d00ae15982d6800b00ac08f897d17be00145ec8aa70056073c5dd886100d201ac2ec8acb0fee1acc2ea80ef168223e448082230c62265c0f4811d17262dfc334406b92fa16f2034c08d09be01a400a8226805700145ef81cf17b22e6c4308701124622ac0158b9b177621841f0813d00d614a42ec87ff10f608f2015c4a300561252035cb9b177621841f0813d0a5217644408350805700140e78bd9154e2e6c4308701124622ac5ef863f09462eec4be815900562c0458286370bd611c425f836510f605940808409010e10ac2dc402b800a073c5ec8b9b10c206344be8aa7124605645a28701115622ec3e18bdf0c7e128c5dd806b046a061c0c584e707a6158c015828d159a076a11acbbb11fa1fb431a82c0846301fc07a42278b3e102426441f9858e35920acc4fb02b1073e2978bde822b0454170414d84ae0faa035cb87029a0014035839b0ffa1ffc0fa41658cd610da021cf03008505360718005046219d2046c23509ca0592002c247000901a6296837b08210016034808d000901a6034886117b2248c21f406997be00142cf814d034a0f4c03486610946158c27381f9010e0d1c0e7852c80d300140468bd711fe2eec03441cf86f61ada0a6c14d17b200145dd808d0da905360028bdf044e14b41bd83790b760694273859f0a020c0c141820b029a073c09a807f0839089e002808d0b3e2f5c47f86e702ae0d84216413f85fe04fa096cf031e2e0c3409640439e16010a0efca9f093e25ec23e41819ebe100c0c08f6683a73d7c1ef82688303167432c853882d71fdc11340a39e2e065433b40058146047c002415387ca0fa420740a3977607545ec825f12fa2f640028bdf07a6054c051845b0d720e041a683a10871054e5dd80050fee25f40b58bd70316054a0b5c61702d610c42278b45159a0c7a0a9c1530abd042e491833c800b001447f8bbb0c5217c4034c7f709d900ae26e818b09ce13842b885eb08ad00165eb800517be0f4c2608480800b00144be862c800b2eec5ec800511fa1fb431a82c0800b00145eb8bbb0316139c4be8bdf0fee054c04881f8800b2f645dd800511fa1fb431a82c0800b2f640c08bdf17ae13545dd818b12fa00143fb84411682186c1688635159a17640df8b23064200fc4cb84650c0a19ec4eb81df03a612a424e834d15562a8c2a486110215001626a8bd912fa2f5c0c584e703022e24491886117760a342b38acd15962b242ec8131028611fc0a98571062e001430c8533094a196c45688ab0f8609640ed8b45005609b44eb80690919159e4be8bbb08810606503818080df3c3478f806e89ab1acc5ec44318682156c2a5415382a62cc4218856709a902d673288c51cc5029e05280a7016919de18684ca8ceb1acc5ec42eb9e0616fc175853888e73d3c13486c682b311cc0ac4673899a049221fcbbb087d109e213826e87570eac7a945dd9c0a177215fc4a5057d01ae4be806a857f0afc07d46718e1214e2334c1f516e9162e54a89e3134d08e6785823886471c14213411f8c2e047a11cc4970645071e0e38238837f2cc40df419d81ea06742c54657940a2e1432b429f9662167c14f464b9bfa17240bc864a8ccf1724332cdfd1af22f5c6b185b702f20e0a137c26f0d7d0f861f08bde8cc3167c0a9465f8b761072319c6091c72148220acf0b082918ae0c7862a84e7102429640cb819609ca2bccf0d05d5) (ReplayFast.packedGroup 6 0x145c0824189831614b41bc81888277358c0878e39022e3c0c73c82130026082c5ec8bd717be16dc7df81211e9e17ec6bc82c70a421c3c23b825702763d7c297826907be117c1398f811fce0ed40c6812d0176191c136418d8982141c12d413b97ae0b32014c02908c904362fd8157177625f43fb8b41021a0b7c1968329053a04ea059c4df0bda06841f281af0466089a017c5570bf607ec2fb80b303c2071c09e802f06ad05c60968064820b2a644be805f036205c40828201129e266c07d81698f0605a20c4c37b0cc505a6354835a82c71a64247415d8316072a0a5c49f0df104f61e985fb09620ce407c413b8312016a08bc12102c9004e009864f0095004e5eb80130599044643681b881e3358c31c8bd6812717ec17c4087869218ea03dc5ad0275004e0258bdf09823e045a08f5f1fce3efc71c8d63026e390408781210a4205946fe8bd7010e012c5eb8bd9069224a411281110096004c5ec892917ae0d2411285b71c72358c09b8e411c9a395c5ef852f043a3e041db8fe71f7e043c090852102ca37f46f58163049605cc03d853105a101ee73c805d04ee35e41c2807b1e1a125c20b8fcd03223d7c71c8dfd030e024c141870901763dbc7b8846d02d22a1c2a08116810f3d3c13485fb07a60dbc78184f112fa0f2c6f5815702c62f646bc85b708be06ac73c870f010e11dc785823904ae061c05d83b50c8e0d2c10e852f037e05640ae813d05aa3f7c0c68fc10c023d8c7a985bf05a61884266853b0592052c72680f1075106ae2fd8bdf0fee2eec16f81eb092a0ca41bb8507080214042b74169816a1064143401389e22f5c5ec86b317be012c1a584c11682055c1a48079125208940098a99070e067c07b89cb136e25644a48583020a1fec151401385861c4c0b48013088d067e1c383d501ed06461b782ea81e31b242c781d681273d7c0c081870505012e5eb80e3009603c45ec8349012503c65eb80e310d624845dd87f71682012c5ef8bd90d661c9435a834900f2175426c829111f6241c29780eb163e0a8455180f1040d05de5dd8ac9161217c4313820c827f2f6407d86f709de082204ac6471ebe1b1c04a407b827e01ea09dc22904560b0c26d80f4812b3f0c0e781d302fe0252088cb410fca1a84403822281c7038c09d804b17ae04445eb8bdf0276038c55f804b16820ae41278981093e080a088cbd917be2afc5c28b41055a07f41c387fb0fe6055c5db8bb305b607bc33685d3045e0d242be84d301ee0dc41e980010cc604440c8844c822325f454c8bd90d662d04088865503d226c434d820908ca22741aa40e39f9a3e04071813b09e1038e09d85fb05f225f422f821d1f7e2d047f38e790096067c0bb839f04d617cc07187fb0b021034271825282ef043c71c8121026e14843878f171e061b141e082c1061a13446fe8deb02c62d040258e4117ae08d419e85b517b20e1c1a481aa827704ec06a407b9bfa01ea09dcbd7009604ec12781991532167c0ab897d03861a6c32a413b97be0d1c09d804b17ae167c291840d0da608bc0bb42519f7e087418f424f92aa2ccc29e4063965e14f2025c063048e012a0ebcd6317ae075c364420d841a11aa125c38f0ba20e3c0a485170a821b220ebc4eb0626171c05782ca83072e641be407b838a01ec1d4417b9c72106c2d986c9027f145c1d4413b84420362031c06302762f7c24f820281b3060c06c413b97be0da42ba8bd717be03641c8831b04b20842043c23500ba109c2c7808682132f645a0830f0421038636f8bd8812b3f340704063809604fc5a08b2712fa088c3fd826b027e3e045ef8dfd1ac613c46f581631fce08740878e39024204dc2908e790e1e3c5c78186c51e9e0f0416082571c822f5c726823500863c2c7a98bd91af20b342db83131ebe074c0c082691ec6191c300817f02ea018c0bd83af054e0ea404a813a80c73f0c0e7806305aa04240ae852f027904fe4be824f0c3a075c6fe8deb02c638e409b8e791c82393411a8f4f00863d4c7818f0b02ae066424c8deb1f0208746b1810f1c72048409b85211cf21c3c78b86c507820b0412b8dfd17ae3f345ec8d79059a16dc7af81d303020c4c1348f630c8e18040bf80d702ea3f7c09f815d027a0ba42598fc302f60ebc15383a9049604ea127c19904d5092e29d814a83af1f945eb8b410096075a0d3c781034d075e2f2869916662f640eb86b3125209f413c41df827e3f7418b41d7815e2f643598bdf079224a4151831d07420f4c15781df06c9012e5eb804b03ae21cc43885310b5e0b44647822f17ae14c40fb84df0b3e066419d41d78bf6117c4be8b41009608bc06c82db06521fec2c0852280bb09bc11a404b809617ec17c404b80ba012c5eb81bb01c6137c2cf82210332194419d8bd9047e2eec1dd40e38bf6088422f80d880bb012c5eb81d71776038c324805c83af012c5eb81778376167c0cc85230662017434c8b2f04322f7c255866306f6080a02ec5fb09be14542cf82cf08be06ec0ab819903860cec02d85010206023c012825d0576011402884df03ca0e5429a853700ba25f45a08491077a05dc3df84c480bb112432e844a8097012c4be8b410bf62f5c278815708be092c3fb853112422eec2de81d7162e043416f82d10be212f4140832917be23dc309826309f2176c2a2869b0206023c2d581b100ba)) (q (ReplayFast.packedGroup 6 0xed4278833717b235e42db81151f9a0efc319870f025a02ec323845501e6092402186070312023204ac17503bd023e1a483870262149405983d280530104014405d82820a3459885e303e501165ef802b045208ac0c640139ebe09a405d40038026091c1868d63021e38e408b8f031cf2084c009802b045a023c78b83d100960884726809902422f5c5938abf12fa2d04001802b00262f7c047804b045208ac20485bb034a137c28682dd0a2607b40ed40039fce13c42d48deb1af201140a381d7035a395c125805d0d8a134400187fb153219540ab869b02ba076416e40039f9a000a047c02b17be08a4115850709822f7c1e981ea80073c0c78b86c51e16010c0c081d31f023d7c7a7824904d2025403a82a7011e0064001409b9ebe11ca040c08116dd02665eb82cc811f15ac2b680a70ba20eb2015c02b011e2f5c12f8bd8811f004c123802a81130c6c2044003800602940bd4081994a2dd2033c6470492019a015c2990056004c55f86230d0101d6323806782fe035c11e406597be1304367402b80ea2f5c015806717b100ae04080750e2225f45648acb17be2f5c0158deb121e1a643f28b2f09e202b45ec82af056a032c04480ff153e12dc1e9840906cd00ae0158e79010217e403a871112fa2d0455f8fbf15922b2c6538f8117be2f5c5ec8387055e1acc09880ff05da01947f38b0b0332102412d842105b20e8404c80ea80cb0c3478b8f031ac6043c15983bf02ca084c1e88bd7028e0e0c0d6870f0d8a13445ec8065069102065eb807500562f6442e897d1682329c19f8387030624a409880810a321bec3df8b63115604a433d86311546033c591859901d2129434a884d02d100ae015807517ae019c5ec402b805603c2032cf4f09960192040c85d070e04c428c86fb16c62292015cbd917be17e403a85931fce39e47818e4d1ac6043c18c800b042621742608abf1f7e329c7c08bd70b6e0e1c494813101fe1b6c1a485190df63d3c5b188a5068a1f0c13181450a0e07740f38deb07ea0efc304870f08ee095c03282390c0e00ac6bc4075813602044be8bd717b201d4047409b85322f647e680811cf2358c08785f909e237ac15983bf17ae16dc5ef809b1af200ac0d6870f043a0e1c5a080ed1f7e02fc0968f4f05da0d2403c80f70002036205fc30d1e2e39e4781810f09e237ac15983bf02ca084c1e8802b035a1c3c36284d11ebe061c7f38f8105060cf405d846d08ce083c1768dfd017d026e10e8bd70b6e02041868f171cf23c0c6b1810f0bf213c46f582b3077e059410983d11fce03b47df8f810c121c3c36284d11f9a0cf4303802b1af1020604087110135020604082ab17b217e45eb885d070e044402381f5110618f2040c08101e31c441a58bdf098209ac0cb844706e60fca040cfcd05b6064c5ef8197026a13040f582db03262f7c2838197026a17e42c9834b043a39e408281371bfa03b47df8f8101e2188426683a501020d4a082c18b05b503c67f38f03021e0efc0b282130c121c3c23b8e4d01e21c143038f0b092e105c17a85bf038a13c46f540659f9a087403240f39f9a08741fc825081372f7c1e984c10696063404d849481df14ec275827881db0a64340862281670e1c5c385d3033e19341d9845d08a102be1a585c30a9502a61c38296813302645eb409d90ba1b843c086f5116e12241ae845d0a7d026e11b80a907ee0ee204cc6e1034d025e250827080eb086c4be838700ea2574212408f97b22a9c35984fd092202bc09f408997ae27840d88295078501ae05782be80c73d7c134817c80b709a42d1405182162f62022cbd717b216dc6bc8d631c820b1c04c402f8bf603d41ec83250369004e049806317b200bc5eb8013069225f41cb82d117ae1c945ef8bbb087a0e5c435818b02ae2a6426f859f08a61264216869b0166021c30c8b9517320ccc0228b2b16461474149820b044e025c11583e7013901164be83491532162c4d381bd13ca0f340af402f808a004c031802f00a225f402d8acd0b79016e0ab85fb01120432022c063005e25f40228acd0b7901160098bd917be018c0c5802f00a2055c2fd805b166212f421a81a30ab604f4250804480b7018c5dd802f12fa05aa028cbbb03a900be031801317b22f5c5ef81570bf6137c2dd818f0b3e01ac28a859b059e026c0fd8045023e078425a802e808b055c08c85fb124621ac02d81c9011e097402282bb00a2011c1e981ff09860e0204dcbbb124a05dc07740639ac6043c71c81171e0639e4109801317b22f5c5ef82ed1c9a0484076818b020a121438784771f020d2404d85b7043a3efc0c48d791fce0b1c7208e570d7e3c2c24b841700c62f5c16640638a5e018c6f58313075216447e682f480c725f403182b5129212ea076c01317b22f5c5ef85fb08be3d3c04d8d63021e38e408b8f031cf2084c10585b71f7e04840c48d79058e1484387847704ae03b45eb82cc81db14bc7f38bdf043a3e040c68fcd02e1026e6b1810f1c72045c7818e7904262f645eb8bdf0b6e08740098fbf024204ec176818b1c9a2edc5d98ca71af23e041638e410a42395c387847703123f9c08286bf1e16125c20b809b17ae0b3204dc52f03220d244be8a9901da018c1798b2f02c6252410280f701e6026c3478295144628b418241919bd60c4c1d485911f9a0bd2082c157016a) (ReplayFast.packedGroup 6 0x248c01787f71682167c00186450d421f0c20e8037042e0732017c59f09be000c315827f05e1003e0cc802f09ea003c3e182291682079423c864517b10266280823080b3016412e40959af22f6471c80690d7e05e4025c0b50b09006e114856e8027000c0028e391ebe106400d81610aba0a6c0578e4d1e2e124c36286bf07de19c402583b500260262005c00b02ca0c6471c8120811f167c2bb407d8a5e2f7a009c647002501c62a184cb013501ae5988b2f04a9011e24a83110405001600280a717bd010e5ec87f7168202a421c866b01ba01c2004c6b1132e0472002c5f9000a1fdc03e4005800a2d044be8bd900fa2f7c3fd826b0d6624a442e824507a600243188439058a27944f180ad08ea2e540218b89004e2b342fe8bb3012a06c42f4871e80870c340028b4112fa2f6403e8bdf0ff609ac1348f171af2187c73c85c902660f446fe806b0c121c3c3f2803d1e061b14494885d048a18c416280471ebe010c3598439015a0f4c7a7812d00263e04013864709be138c272817f014a142c28284ff0a120954209407d97b2001449484830f861a84359897d10ba2d045ef84a3048a13ec318843901d627844f4834d0206030c05582a3011e00dc018828f00fa0a34222827b0a9a186413a8488815b036c05e811a81572f643598929168202ac07582a30186023c1ff40a997b2249407040a789820bf2052cfcd1f7e087422a830881472f643598245018a18c204ec981040502565ec86b31252217445b80c901861bd4244835d1732025204dc3b50176191c04ccfcd043a014a04acb950601023e3598b41125202ac07584a50dea03242ef408d8f86107203acdfd0b9e0e1425c85c680df24a4089401f82f235e45ec86c90ce6007a035c063027101a6191826f08c60fc202ec579075500ee01d83150095014e22a81bf00a6017409740678aa620aa001cbdf0a5e000a007c0170326003a032c10f05ae04da031c5c90c3e177202ecfdf05dd014e7f38158809702dc0c3404584ae061a021c4d107bd00ee05b83ea805b037c5eb402b80ae017200fc52b0709000e5eb82cd003e000c049401f97be2f6400f802b005a2e1455f8bbb0fee000c2de8989130e15445038929157e2d04359804305f61f0403c8157106e08040f8402b80762f640168bd70692007c001802b0096010c16185ad09b6014a021cb4100c500ae00183630056010c245402b97b2007c5a0800306c600b45eb834912522afc02280430056089415c807b05b5018e3f283c905220af2015c2c300561732029c18b0cc50116260815303d500ee016801f17b22f5c1a4885d007614941488045157e2d0415c8929170a000c161807b0b5a136c2e6805317b22f5c1a48b4100062814152839080a7134c33187fb090622741088390808b2afc034812a8087065c0c980648077000c1a7401f8006035200dc01f0036058432f402d80762eec5eb803b17b21c943248043008a012c0168002808b2f5c5ec886b07b5010e1a78002807700ec04980028077010c01d80e3069e000a01dc00317be010c01d836d06d23f3473c836f1f02127c1e98b41008a3f9c55f8053057237ac031850301b1018e1348f5f1e9e358c0878137077e35e45eb8bd90b6e192c0d681650e1e05cc160825707be3c5c6fe80031c9a181c051801300ce092403783a307121884266838c80a72f7c0018bd71302261c084814a808b000c1b5823a8087000c5ef818b00760da41b6866280772f7c1e98003093e08ea017c4f502ce08a405c402d8b5a136c0c5843b085e0544105803b065e17ec1ec83c708be0e2c222802e80570d2c2e184c10aea08ac114850100a6080c1c9802c800700ac5eb800304be2f62015c02b045a010c00180630c7d010e5ec802b0442018c73c806b09e237ac7f38045061a3c5c7818d63021e0acc1df816504260f44319870f0d8a13445eb800306923e041c3802b045e2f7c5c486e71532051c1c186071e16010c0e981810c8e05fc136808f0a4a02a41088c550ba6067c32b82590a660d3422e844a80d700ac110806b17ae00ac117800300c62f645a0897d17be2e24359838700f224a41a483d30ba603dc0cf84d30ad225244ac834d105603442fa80fb113a090c04e406b83122f7a031c06317bd019e10e807480c7018c5eb82cc80c73d3c022830d1e2e39e47818d63021e01ac6f582b3077e059410983d104ae2f5c5ec85b71af2051c1e781ad0e1e04b40338003005608841348f5f07be02ec7df816d1e9e39e430380431f9a3d4c031845501e63e04124406784d23d7c0228f4f1cf2358c087806b1bd60acc1df8bd717b216dc6bc8147079e06b4387812d01760c3478b8f0302ca084c1e8825707be3e04001802b00ce00ac110808c80cf3f9c10e82210c0e010c7e68066811b01ac2cf821d033209a47af80451e9e39e46b1810f1bd60acc1df8bd717b216dc6bc8147079e06b4387812d01760c3478b8f0302ca084c1e8825707be2c9c7c0864702fe25f41e980030056393430380431f9a092406b8fdf012a3f3c7e1809b054e08a411581890a9e10246fe869b011a03bc0e2408d97b224a437a824303d501ae015822104d23d7c7a78045061a3c5c73c8f031c9a358c08780030632002c10983d104ae0f7c7c08bd7005608bc0468699121e2cbc3f280ad12fa1ee45c38407107a01ac2f7408d9f7e))) (q (q (ReplayFast.packedGroup 6 0x1e45ec89290a0200443598b41009e01dc033882f0f86090404f807e8023000c03c851f05ee0b9c0d2808100362f64494800702de137c105813501ea00d400a84ad04b2175c0ed40018fca00043df800301062d044be807917b224a401f84a30022028c10185010076165416d400197b224a403080030b4a2f64494800700020f8c1bc84f304062cbc19884ab04321a44102806f12fa07dc5dd802680c3120c03c850117b2001c1bf85b103522eec0fb401b8b762f64359801b000616ec5ec80830d6602145a280791252001c2518011048a027428082a900c603aa00dc003033202145a2808300f22f64494803f000e128c00882450036027414482a900c223cc075404f807e001c02740858b120202041c00301410206117886b05b501e6001837b07b9009e001803f07c6138c01340538c8e014a00ec003003a0c9c05c404b80062f7c1f183690d9900de0018037018100fe025802902ae00fa025c04b02ae00fa025c0890005005e00183a900960e8a008c00317be004400b83790309011e5dd8acb008d00e601c800280ef001c081808d018d00e60938038807700ec05b407180761902036c03b00e101a601d80a480a700ec02940618076020202cc03b010d014601d857c809f00ec25740498076134a023c03b054101165b7803b8a5e2f7a018ce39092602bc0348e631cca188429d82b08043145c0fc4019814e21ac5ec897d00062eec0148031000e0a845658ac900420064002808b02ae00fc0568049056e023c32081430dde0f5c0724031817e000a017ca2f1436102a012c6710075004e5518aab005d003e0ab8003166212f4287828c801b011418a814c80132f7c297804702ae00fc0048bbb015217fc02c8acd001a02140c5820b0006055c59884bd004a07ec2ac855701550036004897d04162eec02381570a5e00fc05485ff010a09cc0b540098006055c105818b008e00240068bd9001e08bc01f84f70cda25f404a803103b21192004c0090a5e2f7a007c18b01650026003897d00a2055c023803f0006024412685fb002608bc2f08b75001e00245138a2b0ae6039c018870716620262023c01b005101063fb81d0805300a400180c300f22f7a014c0030122030c01881570bf62f7c2518443083e16e4073832d009e01b40028197012e097403b8061008e03e45ec8041005202f40e685a717d2120404182dc808f00142fd81570006024402384f10395030e5ef83d2815f0c1c05a86c880470b0c0114015802a171204ac46117bd010e002804280930124057403980722f5a032c0650129021e0038086811302245ef401b8036000a05fc005051502f65dd87ed0af502ee1c3834901ed02e62d6839c816f001c2ec84c6800b0014001404381fe1bec0588042810b000c002822b0109029e2978bde811f248c37d88aa807b000c3fd87e5007901563df80d2807f00fc001897d140a281c08d8b4104462cc402a897d140a281c08d8b41165e088a02ac255164e026201fc03f0006196c25f403f8b2a00fc5b58b6317be0dec1bc850100060b8c11f82891302196c5038a05014e023c5ec403f97be0dec1bc850100060b8c11f82890cb617e464f8a07140a1164003886b00aa23d405385d3042a00fc19040a782021f0405b408f814e06dc01fc03f011d02de1858408816b02d400184eb17be0bf44be81b1096d02d62fd8103041e2f7c00184cd0c420244251832d066902ce5dd82da815b0994056825c815f01342b98265015b17fc1178b748037024400281bb0bf6006c22f819c81572f7c10181e3015612a424d84c30b821b02055cbdf0406078c35140a990d6001c5ba406383361f8416d400d801a0054305401f9af2018c249861f024214845ec838f029210640928d79003d029e24381b680fb0014042826280f71efc46288ac80b3001c2bf4055800e11ea028c0050005011e02a80588087140430780f4804b07040ab8025088a151a011c07b010a0076131803c8027128c5ef400f8042008c00e85fb0bb5001e00784f1000d002600185fb0316108c2b8846502aa00c40214007800e000c002824c800f2f7c00184a317be32340078007015625f4009804715962b241e9836517b20e842ec8b410d66133c3fb816b00120142023c013001e18a2009c003173602a41868bdf000a08a40238f171e0625f47c08c8d00fa003c00380ab1bd6048c71c812102ca062c30c8e79042635e41e880cd0a421c3c0538b63002625f419540139f7e139c009813d140e281409540a7800e13dc11f897d191a029a055c18b17762d845ec85cd0cda25f405340a997be129c31740a780062f7c27b8229074e055c230803103b2057204dc2f30b95001e5ef800717b102660018523008700140214079800a107c021c24d06521402003c003048a026c003897d168201e40078042800f0f4c4be8929000632340038acd16c6009a003c97d013610e400784f10006055c49486b316823234053809b000600144be8b410c62003c2788157173602644948c8d0c322ecc5b08267004e001c27184a3049a025c17e85550a02084412a82590b4e1aea053cb13053e11e412a822b088a02b4013409b8006130417e4099869a0d2c21c4089800a024425183d305fa16e400d820308520222017c21f0d41003e5ef800f000618641ee800302ae06641bd83790b0e04d4144809917b2) (ReplayFast.packedGroup 4 0x140ab85ff1776007400a806b1e0639346bc861f001638e409080090b9218cc1e58e790e1e11dc7c08bd9125237f47df80b50d662d04278897d00aa37ac2e786c9006208e400683b500d2191c02d805d0752008400b401d9776006c5ec892912fa009a00ac0030512140403e40138006001c01f801b009217fc25380131776012c101836d0aea01f414440138006129c009836d0405004e0008029000e00fc00d8049008a2b3400983e703aa0072009c003000a38e46bc861f024200242e48633007e2f640008013007639e438783c1016a39342498dfd000e006c0228ac915960abc6b2806504ee00a40248b850bfe2b347c084a71f7e0b0c08385011e2e09840ca830d04d201b47af828508d2015a009c003000a00040148007007e006c024803d17b224a45c085ff00a20b0c0118013000e00fc00d8045000200a45ec80fd0262016437d80248027010c03886ad002a000c0028007000200fc00d80490bfe00a45c2803d0046011456684d7094e2f644948b8100a2053c293855b0026026c01c815a802b04d407a8015002611ba012c0b1006500260008029000e00fc00d8049170a002400084f08037000c1178005049900460148671004a01cc1da805b00a500060cc801b0b3e00041bc84e90b2d00060018001006e066417280810036)) (q (ReplayFast.packedGroup 3 0x17fc0148b8502ae097403d86d30126128c359897d004e091400a8555055201ac02f4009800600140048091000e000401f801b009217fc0148b8502ae097436984a30ca62f6402285e1159202ec0d9802d0aca01340154009800600040148007007e006c0248b851f7e001471c8d790c3e0484726800b17b202d40048dfd0b9224a424986331f9a08740098f03079600340228ac9159602ec6b286b316820c342788f8100aa37ac00f807508ee0044000800909e22d045ec86b3000e00fc00d800d008a2b3402485ff0032010400786b4802339e40328017082a15e4008400d800600040098029000e00fc00d8049170a) (ReplayFast.packedGroup 1 0x18005000202442f9400197be2f6401f8007000200a400d804900162eec023802f0d860022005c00317b224a400d8007000a0244000803f0092)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a0000080800000000000040000a000a000001820200044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a0000080800000000000040000a000a000001820200044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a0000080800000000000040000a000a000001820200044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 45, 53, 59, 60, 85, 87, 101, 103, 122, 175, 183, 205, 207, 218, 230, 235, 243] 0x808400400a0000080800000000000040000a000a000001820200044000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
