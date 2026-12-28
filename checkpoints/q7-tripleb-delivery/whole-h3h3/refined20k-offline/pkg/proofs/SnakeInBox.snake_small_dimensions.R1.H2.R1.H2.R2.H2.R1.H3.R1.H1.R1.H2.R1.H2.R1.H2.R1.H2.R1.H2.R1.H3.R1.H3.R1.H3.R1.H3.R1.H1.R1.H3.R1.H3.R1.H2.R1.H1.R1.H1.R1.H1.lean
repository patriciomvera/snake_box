import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1181c7)) (.fork (leaf 0xe21b435865) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5582f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a1) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2944a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba15429845) (leaf 0x6a054)) (.fork (leaf 0x15a2ac5282d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xda1ac32863)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa25449815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19631c61883)) (.fork (leaf 0xf21a432829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61d439833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452835) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c698cb)) (.fork (leaf 0x11e23445883) (leaf 0x130830))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10f195) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ba36c668cb)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b435865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2744688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1942a845)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c434851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x11018f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1101d9)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba354668c5)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c634c61883)) (.fork (leaf 0xde1b435863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca29451825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c32829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1121df)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea35469855)) (.fork (leaf 0xea1cc32835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be36c6b8d3)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc778df)) (.fork (leaf 0x1722c454889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x10a17b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc39863) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8a1)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x73066)) (.fork (leaf 0x1da2b45582d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10615d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x17a2744a88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11620c05803)) (.fork (leaf 0x17a2b44682d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc31853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x10d1df)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15623445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2644b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21c434865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c64859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce39471863)) (.fork (leaf 0x13625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43b839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2b45288d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11718f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3746d89b)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5582b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1f61ec3986b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61dc39853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10aa13) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d44a835) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c6589b)) (.fork (leaf 0x15626c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1a432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc31833) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14e29451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e23c4580f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10315d) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0x102139) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e434839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x10f1d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x111197) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc78881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a433829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3346288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11318f) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69853)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2744a815) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1da394668c5)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c23827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x87)) (.fork (leaf 0x1762bc5588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10f18d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114a27)) (.fork (leaf 0x17a2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c62865)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec578ab)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc558a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61d439853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1141df)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae31c61847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be27c4d897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1b634c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1722a453889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c63867)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3544a855)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21e434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x13625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x79072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba344668c5)) (.fork (leaf 0x108a0f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10815d) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10e1d9)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a2544681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043c871) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212422809) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12620c09803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1101df)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d452895) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432849) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3d877) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x10e1d1)) (.fork (leaf 0xf61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45282d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61d439853) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xd618c2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1be2844f897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1941a825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x4f01e)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da344668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578ab) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61dc39833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1131c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622a452889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc963aa8bd70ead0c8e58e882106250c864368aa313dd0c663ca8ac70fa10c5e47681ce862b13845934313963a266c3198660862305c4212430f95522a3a176c9d313aa073a175c66516390b964d489ad16650b6e4a082da85bb264c4c68b3285b725140e942d98cd22c7216bc75f17a61d6216ac10f02220742169c52109b90b4626e82cf863a0c6c0e542cd877623444c242cb9f823f42126c24d1c410ad61268e1e8563093470e42af849a386a156c24d1c3107f60fe8d3c855307f469d42a783fa34e2152c1fd1a6d0a8e0fe8d34841b083469742a1841a34b214ec20d1a550a6e1068d2885330834693420f841e344214bc20f1a1d0a561078d0c8523083c685428f841e3422146c00b1a010a2e11b8ca8850f08dc653427f846e329213cc237194509de10a8c86844f089c63b4275844e31d2115c22b18d108e61158c668423316411c8211189509ce11c8c4684e32c6c43e426b962e1b82134cb170bdd099e58d85a682eb2c640ba4265963e02941d8810084c7125416382f084c32c8c4348a2f13e501ae03581ca84af075c2ef88dd0ba509460828b1e849f38cc1648e34849b38540008e16845f1f7c3f087e30fca074c112c8c3118e2cca111cc7f1902084e2f58b20841f34140ec8d06841b348c37b8d248413344c5b68d1483fb34c40f48d3281eb33c46778cc316ca3312005c00b19d6336a005c24d01ea08dc6558235193a08bc646822718fa0834104820f0426088c0fe800b1f9e3f34606400b8016306a0fec1fd1851088e1118c328427084c620420f841e3142104c20918c108361128c6e81eb08dc11a8215044e08ac65f8cc1195a32bc6548c991936323c6448c7718d203d4108820d1892312c6228c3901e630da07acc5918a603d458f424d846e08d410a8cd519ae330c662823b197632a464d8c8718fe2d4c640423b998a330c6568b61195d08e611c8c3503aa30da11cc20d187108de64f81e7194108d610a822f1915085611a8237042a08441068c5b18ba31546248c4b188a30e40788c36846f08ac6354235844e31e2117c22f04560894636422f844e31ea115cc6300063192113cc7103ae31ca112c209042a317a104c20f0412313a107c213041e30fa109c223042630c2111c223044a3f347e58c0a844b002c60c422383fa309a10ac20904223132104c20f041230f2107c213041e30ba109c213042a3f2c7e48c08842b002c60b421383fa3092108c209041a30ea104c20f041230b2107c20f04223f247e38c068423002c60a420f83fa308a106c209185608341078fc51f86300a107c00b182108360fe8c1e841308241068fc71f8a3012106c00b1825082661081fd96323072005cb15181d00260048bad001507e60048bab001507de0048ba9001507c60048ba7001507b60048b9d0015001e0048b87001500160028b43000d07a60028b41000d079e0028b3f000d000e0028b3d000d00060008b3b000507660008b390005075e0008b37000507560008b350005074e58d8b17165d074658c8b151659073e58b8b1b1655072e58a8b1916510726582800a83772c0c00541b995fe002a0dbcae1001506d656d800a83672b6400541af94ba002a0d6c9c3001506ae4e0800a8353225400341a79126001a0cdc891000d064e445800683232224003418f910e001a0c6c885000d062e44180068313215c001418790a2000a0c2c8490015060e384800683031c1c003417f8e0a001a0bdc703000d05de380800682d31bfc003415b8dfa001a0acc6fb000d055e37c800682a71b1400141518d86000a0a7c61f000d052e30e80068287186400341418c2e001a09fc615000d04f630980068277184400341398c1a001a09bc5d1000504d62e780028267172400141318b8e000a097c5c5000504b62e08006825716fc00341298b7a001a093c5bb000d04962dc8006824716dc003411b8b6a001a08cc5b3000d04362d8800681ff16bc00340fd8b02000a07dc57b000503e62bb800281ef15d400140f38ae6000a078c57100050386003856f0009036e003856d00090356003856b0009034e00385690009034600385670009033e00385650009032e0018563000103260018561000102fe001855f000102f6001855d000102ee001855b000102e60018559000102de2a88008816b0f0400440b385ba0012058c2db000902be16c8004815b0b5c00240ab85aa0012054c2d30009028e1688004812f0b3c0024095859a0012049c2cb0009023e14e8000811b0a6c000408b85320002043c2970001021614a80008103064c002407f831e001203dc18d000901e60c5800480ef06240024075830e0012039c185000901c60c1800480df0604002406d82860002035c141000101a609e800080cf04ec0004065826e0002031c0bf0009018605e800480bf02ec002405d8172001202dc0b70009016605a800480af02cc002405581620012029c0af000901460568004809f0194002404980c60012021c05f000900fe02e80048077016c002402f80b20012016c057000900ae02a80048053014c0024027805e0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xac41ee8f0c856307b478c42af855e0f7478442af83da3c52153c2a7055e093c71f42af87e23932153c3ef1cb50a9615282a7049e38f2153c3f11c950a961f78e58853b0a74152824f1c750a961f88e48853b0fbc72b429b85360a741278e38853b0fc4723429b87de3952126c24d05360cf4702429b87e6384a148c2b505220cf4701429187e6384213cc2b104f20cf4700427987e6383a13ac2af04ea0cf46ff427587e63832139c273054e08ac68d829c84e706846a3423984720a9414d82911a3108e60d08d44844709e41e9822304ea08e413983f489631654256c03916390f961f28b25139a2c8a255cf6f093e3dc2254c9d10dae1e3c21c42d1964e146c16844a1964e148416842879dae3b641e282868937075c2ec85d28927075c2f085d280fb075c041807c879b2c9428d8276872300041e6437f83ae030c04f807c869707641a54363945628b41c8837e863f2c743158362850b20e414242d3964e0c7c169448f964e2a944e78a8e84af19143c58256891b014c030836c89130dcc5ac836c890f2c743318bb905b1070e0e08b690385041608281088183079c060448589ca2c9a241c4dd164d10962128b24800f001c42544818002216a23fc9f1164511be5108b2488db28a4592446194462c9222ec005112d115e50f8b2488ab289c59240e581ca2c72229c661163911463318b1c889f244c590444d921e2c820bac6f702e905ce37b8b1902e50a7e000829e888f029c58d860888872444590414583b20512220c1e90e1510ee0eb807c81bf037c58e40e981d22c72071c0e31639039e0738b1c80630754018442f885e2c92216c42d164910ae2158b24887307643674293800e0a4a21bc9f3164510d64fa8b22886727dc59141f983f22bf2214ca91164d00260048b06884f2a34593441f93da2c8a20eca97164d106e5498b2688332a3c593410382062c7a080c101163d105e26f8b26882b075c2e942958012155213fc43d08862cc2115c29504fe33e46788cef082a09fc67c80f519f6336c66f8cc9045632b431a8cae882b2c7408b8b1e84ff09fc66d44139bd609bc6f44411900e2f6c405440f85be0b840e543c3964e2b1c3ca83c2881b2c7440d85e905d5102e4bf8bf1130910266b8876b1ae50c861908b22820f041c58f440792ae257c599440585e20bd415d804903a10fd61fa8c5684ff09fc67143b7876e3e52201c3b71f25088e1118c8287a70f4c64944019b7e1f9c6e043ff9dae251c76c43fd9b7e1fb46e043fb916e165c01c8b1c87f30b8c4c043f78ef207cc0e9800503a10cf66fd88391bf10a366e68dbf170a3702143c959166509de163842e847705c421642378b1622c211ac33d164d085637a8754841f05741b3420d824604ac457420983aa160a0fec8dd11b2073a085cb1f04a22d6408540ed9d0a0c3474340cd93062fd44bf400b84120fdc0fe820d044e3484107828704ee002c10a8235046e3404681823b01da32bc6568cf119de31fc64080cd0c962c72076cc8719360a346568cef191e03b458f428d9952325c6538cbd19a2336c673427784ee32dc14680f519990a1e14680f5050e3344674800b1a050fde0d08d4a841335746ad83f7041235321fbc2271a3a0a84154829783423522113c29707ee09fc6748227050e334a1fbccff04fe338c66d427f844e333c666823b045708446594227842209dc65c421184fe0fdc1fc822704560fd410843f9844632121fbc3d319290fd658f8c53009a31521f9ce07000e38221f8ce41000a390a1f7ce4f05c639421eecf0507663c1a1edcb231ece293c7b243b796463e441db8f8e87b33ec40fc8fb285173ee40048fba850f09dc65e828b07a608d464c4277850e0f64111827687b30f4c64b422398fe088c58e80911901068669f81a11a810f5e37a88310fb10f566df825f1b810f4e64780a719210f466778cf10d721acc0e943198dea20c418c43cf9136266c2c488b0879b0b0416f829e876b2c9c46d83b487972c8c4f98bed13e90f264858b20878f02740e843c59dae3b644b08b2087872c9c5468bf715290f061db8b22877f138c59343bd86d2025c1b743bb808e0bc20abc15702d21d5a1dbcaa709fe2c9a1dacaa3138e2a5a1d7c66716390eae122815504410ea61f683eb03950e96241848b16610e7e1d982fa873b230446581d287372c84436899111b62a8c1cb4399964224445f68912872f2434590439593de2c8a1c9c24703a10e4635a86b716650dfe5188a2d145628bc0e986af0d622cca1becf4b14663d321bdc2db06d60de64ae896303a50dde4c38bcb13110d9e10d8b4f043d0d9623d8b9108e90d8e2ee8660862f23bc18b43618f261e441afc899039d0d6e476889913010d663f787e916650d5e6bb8d8c86ab36fc1258dc08213042458f43538e1e203a1a8c3df092a11ca1a7c91516410d361ef849708e50d2e36a86ce83e33de40f88f7a869309f4085434782162c7a082cb1f16ae0412053c0a7163d0d167548ebe83db3c440f68f12867f3e6c19f434387be13721a0c49d05e907de0fb8fa4867f07dc7d1433d89ce2e0426e433b944a2c9219cc18b031a22ba19bc87116450cd60a081d286671b6c0e9433183fe138a197c7890d9d0c9e568832682fb129c0be432d8c662bbc4c241f79f3e07dc7d0432b892a2c92194c79f0f3a073a193c6f50fa1)) (q (ReplayFast.packedGroup 6 0x138419f862489d31f4c5ee87d0889728cc2258b2480170b2c274800b03ca357a005c2730015189e78e83e51e3d0b2e689815d1a29088e11185f7163a165c16546259f5e0a2a311c22b044d18862048d4c8c3f2c94163861d892a109230dc6e90ee21d7201ecb210bce258c1e44033807a00cc0184619948a290c0e945818b022c8a30bc87509011856678811719dd180630084548c272c8c43488b9034e107a308cb230dba218c1ca45bb8b762c822e1c9910b85183e023860d806a00c22b0cb2303a6158443481a71171182e2f483968c1322dc45c8597037e181e5278b22832722cc0c988b08c0b0b0c14f415982b21d5a300c19108ad17fe75285a99d7a3b3c2d44429938e10a22dcc5b9117117ee18181d08bf31d8c0e9423990ba1202108cdbf0fe2370207ac21101ea08e22fbc2cb0072088a2f9ce651cf117be7a58a451e9907966b881e51ae517b676b838f1db117ae29382c706d22e6c1ba45e18dd611540c0875c8bb33cbc7a04119842a1bd408c45d79ae21de46b945d59b2e367a2e9c6e90eba05fc3ed45d185920dca2e7c6e90fb205fc3ae45cd8276074a2e5ce931d4d17260888b1e8b8f36fc3fa8dc086f33b5c1bc8ed8888704f409c84428b8b0d3c0a183968b8721bc09345c1813203022dfcd710ee235ca2dece23066e38922a5cef90a963bea08cc1190eb916a628485470a163bc428682b10b5116ce3ef85b28b77219c45c819b069d16e65d988b68b6f1b74518841e8b6b10e40e745b38fca2cca2d8cebb0b5f3b3c77145ad825a046c3af45ab892a11f22d4c5131e4a168c2d3cf330b4b3d0c7a945a387ea0f740fb84e1052e0cfc15445a18fc6074a2cfcd9f1b65166e4598be9116916662f389168b0b0e540bd84328413161410441838dd21f843ec415b8306056c3ec459590da049e458812711711646590886d156e0e5a2c6c593149a22c22c3cb210bce158a095c12b024e11422c1c81906a5160636e8a45083d06ce0d98b328aff2c9c29082348afb1c74402457b95462c9c1e081ff077d15e64028bd9101515de137880a8aeb1c6c38c81ce8ae71c7423a4571833a072a2b7c58b041115b60a6816d028915ae0a68195028915a659085df156e158a2b3cb23156e21b423f45658e260d2a2b1cb2110da15122b0cb23086610d443486dd03a5157e4e489cb039d157643184808ab728bc51881d28ab30f941ef8b23154a1062109c2131639155e59385210906155610382050395154e1f483e7039515460e3854f83ba07840e8454d84da05340df454b93462c822a4c991164106264e789d1039d061e0c3818908ad151e7728ecb1d5a3ada2a2cb2113220e5a2a1c70f103220322a0c71b0c8e201229fcb250a4e05bc212453d9e5a3cfa157cf211dfa0aba29bcedb1dd914d67598ecc8a673acc76345319d163a8226fce611ce90fbe7308e7a867b0cf41f744dd9b8a376226bcdc51bbd132625b8dae898f366c6d743f39b3636d2151c2a31b1906860d08d6887e335446b442ad8342358a14dcd511ac509d613a84df1d6909d612784dd1d45093e12783f31d19093e12783f11ced093e127827505360ab4715424f849e398a13ac4c704ea135c6f844c7898a13246ed44c58986131c6e344c3896e13146d844b7896e130c6ce44b7854612dc6c742a385320a8c6bc429983420a646b241a1851e06846a9452f876626ca1fbc77103d60fda197c7191396076437886d7065d14b642185ac8a57296c43f452594b616aa273cad70c15129e57b89b687b72bdc4b443d995ea259a1dbcaf5119d0ace25382b282f3150c0bc42118422139a11cc21119be08e41ed8cf6851f084414783d919c107c60f883b689c707c427143f587ea138a291cf491eb1147e7a38f588a2b3d247ab45139e8e3d5a288cf271e7114367938f368a173bd415a45099daa3ba2283ced31dd1141676a8ee68a073b4c77345019d523b0227fceab1d7d13f67408e9689f73a0c74b44f99d063a6227bc2a71cd909366f2824c89e7379c12644f19b7a3742276cdbd1ba513ae6ca8da68017002c6c244e98016360a273ccdf051d084627382111969139e6588cca85173ea414542a99f4e0a2a150cfa91f590a5e7d38fac844f089c6b64273844e35aa005c227001635ba115c2731aa9089e273829705520a8411582271a3d139e1398d5889cb09cc6ab428b9f560a2a0fbcf9d03ed0ede7c683b689c73e2c1db44039f12100a270cf87080507c67b181f087eb3d840f843dd9ebe0fd21e9cf5d07a50ad678182b485633c0415841ed9dfe07b41ee8f0a83db07b478b44df9d3e137674483f39ce60fc61278e5e854f38c415342a59c5e0a9214ece2d05390fbe714829a849f0ab41f783f11c4e093c71b43f187e239121f7c3ef1ca509366fb824c852337d414842799be609e219ecdef04e90ab626b82ad07e637b419e8dfc87e70fcc70544d79bae13266e184c79b5a13166cc84c39b1612de6ba82a39ac20a660d08d4e851f33d411c41a187b6068415182991a2e33cc14741a18342350a1edccdd07b332c46634223988a088a165cc4304450a2e165828b07b23eda145c28b1f7d0b2e16583db07b23ed21edc28b1f7907c60f88f7707b63db20f8c1f11f010fd61fa8f7507b63daa1fac1f11efd0f4e1e98f7307b63da21e9c1f11ef90ad615a83dd1e1d0ad60f68f1a8563) (q (ReplayFast.packedGroup 6 0x1c0e137870190122f8c40346ff9dbe14d475646fd9d0a0c2c74346fb8abe217c24045379d0e0c1c74242af8a6e0aba07ecb1f0762012c084405b895e133c07e86fd00b6086413686fa8dfb0d9c37dc63316391bb646f8b2081fb133c2578af301fa237c59040fd81fa022402d821f04de1bb458e40fd899e12bc579821904da09bc58e8b21132a260407e821904de1e4c20840fd88222f8c3c8880901fa22640e746f991423a1a376c4110dda1e4437246ed8f261042314c5131e860fd47a981f707ba18a2372c69306bf226c1af46e1964e105c5cb84848dbf20145e2880c822f045c3598b1c81cf039c58e46d9815e0742368cdab080236cc6e4469187ba169e33185a68c6f18dc34846cf93122f1c4bf460b8c162c822e0cb23154a10ca216c2d50b810e4e122839281471094051842c8d9b2c8c36d83948d971d8c374875c84ff239447481ce822b23a430184148227044c08a827f05a90a366e7828d1b5636ca1adc99111b619341ad81ce85eb0bdc5c582f48c97236c32546c38422171c0e946b7932a260235ac0430092037a357c0a1087519d606180c5039517467718f531de23d0c15884cd8cc63cca18bc0a506d9084e5918af304261e540ec86af062d0cae40e8a4903f1084e19584cd09a2130410987950ba22a8c59045d195e6102c1d98a990d4e2c9456482c706e513362e8832b09a213042668af304261e542698a8714fa1ad433a8b228d6b019459189c70c3d19d64e386c3164917461958af30d960d6a195c6cb0c8a076432381cf11322c7c26884c1099a084c35a86750f2a134c1bb832b139e2c8a195c3b309020cac35b85d10dee0194033893112662c9432e88310fa11b2e4c88b208d930d6c4c0889b06511b1e2248a3316491b163238645039d1b0e20583b3033a07640a2865d0dee1abc41881cf0fa2029c301836e8d8302442a2410182022d7c08146bf82ba107a346cac915310cae35b868d10f20caa35bc2c909111ad632381d90c8a073c4308b2086db0dbc5c5836c8d6302a418281d08ba321e42e846af906215021a0c04b06811aa63548b2288db2c942368bd308c1041602081048d3b2c8c55189c70d51110e59084430935158640d85e908a5084e34e856115e612cc269814d10621e54357857704322c8c1cd80918122084a357cb2111b6076432681cf0ad22c8a356c61900060742355c39f13091aa623f8bcd08651a9e3ca8ac715311a964b1855b0d3f000c1c481d08d3b22642b08b2111b62bcc4c889808ac32c8432386450ac213442608b1f03b2073c46d889913221a741bb45618d3e191c0ec8645039e2c8446d8af30966133426084d30d4a1a9c5548b230c0e22644c888610b0e062430885608d4f18cc58e869501220e6c59146a58c8e076432281cf0c662c7459088db16462194551861f0d4a1e34592806500ce058c4188543079a02cc0e8826d007d1a962a280910d29158609385608d4705b421246a192ba074a34fc4c109a2191c0ec8645039e2c7c59088db113226441bb869d092a2c9234dc3b10d351a761d988611132236c1768481126a0b2434dc67106d2029c18c469990f2120234bc9cf0d1d1a3643c868c8d2b053413682188d2718cc348c99b13011a3e44c855c8d1b21ec212468b80f20b52344c8390f2a15e2343c6330c921724074468585ee0bec5a58b1e86472c742c983228d0720c42a04681938e2b1454c467d84de19f22e4c6330b922c7233fc8310a8519f60a6803e8cf7029408146798292057c0a2467782c606740a246758c8e0c5a063c0c7163d066e45c81270336074a339cb1f021e026c08341f39ae235cc0f581f303a119c61d880a506d119be26282271b0235fc31083f080ef06fc03b81c080f3086403c821c8cdb044c08a8b308c4f05240b181448c4702cc0e845ff933a0ecc4c445f79de2144c15883f50cc607dc79986251e860cfc7a983dd09c116a60f481d28a9706242ae42cb8c662bbc20842ad8596188a151c2cb1abe2c742fb8cc5055a0d5c31082a2895712ac2a586271d2a3a9c74785fe8b4712ac2a586270b51142e25585a289cb152c28542af8c4e152c15743d389560f4a0f6c54b03d9131616584e4867b16f419e429d8b7a0a72111c2cb044613146ef42a58b7a0a9227bc5bd09ed09ce165827284570b2c11541a184460b2c0d042278596089a13ac2230b7a0b2c13a8ec689930b2c11184c889870b2c11184c2849f088c16585bd049e3a82335c22305960ab2334c223059613146ec46678596088c15142998596088c14c428f8596088c14740f58596088c07a44b78596088c25b8db489d7002c27543f589560fd20f8c4ab03e1138e25584e287bb12ac1ee45118c4e1442286c6270a190ac62a582b0856b152c77b82b48ccb189c79146638c4e3c92330c62b0c5e073a32fcb1d022200dc074465d82de0512162c2c506d100fe0df803f0389196e1638368830f1e443c98831164a1bd40c381cf0aea03ec10a40e781ce2d140724429958e2a8c2144657893a0694239460b932a182a1c5cdbf04ba37021c1c38307162cc232acb270f2a2b242134331964e148419846539ea63d541be8f3d1e8119467a586191e99193e04883968c9b226c325c9911301038e58e80e3169e039a321c089048e0882320ce711d2a18fe73c863d9cba399231dce911cba137a31cc1f70c53) (ReplayFast.packedGroup 6 0x12b613c8dc91bb90a4645b8609095906fe0ae81be84f316f413c424d8b7a13b46dc824d1b9a13dc6f084fd05220d1436485031cfa094c74985131d4e1c4c285433d8b7a0cf23c4c5bd052113ce2de84f28f0f16f4126424f8b7a093a2d4c5a903a11e0e15c829e80e301c403781c480eb2c9416383cd00ea10923bfc2cf062912a637784a88efb0f7c23c436191360d82346c8e70d19015e1b9805706d1169e58e89a10b26114a27fce651cfe1ddc27c8ea709fe3aec2818ecf04a63b8c28984bd0b4e142a3bbce7f0c810c3e59388db061d1dce101831d014201f2312ceb71da21424129851307ea07dc312833f09c20f747a98f43099a12f477185470ed70ffc76145d59b9a0a3420085d482172c7c025810a8ed3050c47f88fd03351d96363844b03a11d863a98bfd0cfd174e2e98bc10b9d1d664188705039e1bbc3ed46ad88961ab23a9c90111fe107a33fc90111fe0e5222bcb2508ae2ff423745838f0220c433f8bcb0b051d467428e8701da17ea3a7caa30d0116ae2d58b7706a11d2e337879d0d891d2600281d28d5b1b1c3564745964a187424a874380ea10ba353c4950861187630e8b2484932bbc35342438492090c59842f785f62d2c17b47419d0a0e74743473f8946012c178473d8de610e2188cb2509460c422decdeb04de37a2113c5bd044e1cec6b34227844e35fa39dcd711ae62df46af47379d3a3a6c46f8b208e6b107c5fe83948e670aec1b980af05f11cbe0fd83e30cb91cb601c826d038d15262a488b88e57127c24a84548e5320c438e880486232c9428e83108e4f226c10445ab87be16aa392c19f0ad91c8e591847f17d610d2390c1e303be2cc238fc5dd08291c5e02c805d00a20302389cebb1ea63b3c7a18ee3097a1332388cd4d07e235ec6be81e51abe0a6a35bc1fd0d6d1c3637686b71641120643081fd090107ae0aa81eb038914ce76f8ee107fe3b0c299404d809a2c7a385c363090d1bf6431858c89e3236c27846639b7e09646e044f195461072276c4f109da36fc6e08db7170a36aa09fc451027e114a0d9c1bb036514465798808883b2c9c20c8be50839143674288c91d0d13962728510856b0ad4288429d856a143213cc279053909ce1398d7e8b7b089c6c045118cc61442153c6631e690a9615285bd054e39ba37dc2a51cd51b261528e6885633bcc158469796420de43bb8773050d104e068841288c30054230467790ea1bea337cbe70d9110b6010842c8a9703242a545e18bc22c92324c3b1163d172e4d085ca8c1f051c33b456d818a183a214c429164d06560ca856c8c6b2c9c55189c7151d08ee592851d047517de02285f68c5323b434b460d95e60f0453683be84d3024413442ab866e2c5415543f1898a0fc212dc78504b51816564841a87c30f841f181ca8b9717a44368ab7122d148e1ef8b24897b3bc4158441388262c8a230c5530c09104e2ad86dd08fd0d1e5928a2f10ee1182156c60103a50a3e023810884b7177c08a40c7818e18d458e409d90da163202dc05b16d20272129c4e50a190276267805b029a12bc02c805f0c66192458e808901d200d4167405f8bda016c1c58413099e361c6cb84eb0dda3a7425e8eeb09a23e142578af300be05345b4805900a201745918f291ce2148c4c0898507660ab46c98da309e218340ea853b0a7237541268f5b1cba226427b8ead051e022410e809d04ba096c1298dab0a6e1c146db84fd082237341a283471bc23b0c1488503054a1394734850d1cfa1c2c2e58eba8c1b016c0a682ce851f2bcc29184cf095e016c02f8b6900ba014402c8d4d02ba361c2688f85097a2c8472e828e8bef03140cb860c855b3534156822b1afe36040f28d5f1acd0d1e04486ed163e0d1c4c289811136226438286590732045448d891d0dca1bbc3ea434786360b3c33a803501d10a3e7568b231baa1bb44c08f5b130a0ecc7388f29045632bc2f686530716079c2098d9709d63a747758cc3051e19bc1f88d931b4613c412684f7068e36ac04e80910732336c14c87011afa36446cf8db9051a0fcc6f08dc90522377415282791cd20a7473e864109f23a9c27f8ebb0a0a1394286891f0e150d1e6578cdb0dda3a742098d9719860a3c3378d931b4636dc6e68de105220a9473484eb09e2093427b8e711cfa13e41a2822b07e22c74591886d1eb6226c1d98f291f2e0a643808d7d098e364426e8d9f067a36cc26f8dc91bba09e414e8e650c8239e47538e911d763a942828eb709ca3b442868ee3068e3bc429882b11d0a3a1c37c8663113e23241ce88cb0bde18a42fb8f3d0ab60f2c20f855f15622ab437e831e8e170dac2fb82c706fa2c9237ec81705c914de29b86fd16611c0614c866706ae07946af452393222c821a3cf291d723b447718ef10a45041e58f810716960d1a028c05100aa0872332cedf03db199477781ec8dff208438045238562198c79985230cca07b437f8eee8e131c14402470793220fe208ec11d163d017e3768af30e0e017c4c0405d80ba018c10e405f91362264384405980b2017c10e45f98ece17e2384c705106215e22fbced71f2e3b0c1b58ecf058e3b8c79d85f68e0f2644590409d804200641c9809d01811c163c98791039d194e6788cef023a2c7a314cb231e5217bc79986288a472c8c7948f2f1e8a148c1fa81f70c4a0cfc270865307b9)))) (q (q (ReplayFast.packedGroup 6 0xa5e0fb82968a03204c28048f390263af240fc8131d7509ce139881e844f089c40f47899bc61e2240ecd7d103914a62948ad316490b6616c8b1c912307ec4484847908e2c82318c631163920464088b1c8fc7181c3f147618ec22c8a209c0d5082513c62788b26885b007c216454b817a152a400c80116411dce16c8b1c8e271c4c592460f81861dca2cec3e30c1d15963c889cb0de61592133c04d04cd09ae0ae826a84e30b24138427b84f62c82128cb1f0cda094459841118f26180c4188326820b2c7c08881048797080c0418218841316741044151964a1c4c0a883ca8fe72c8c15b8b2503a6156c13081510e250ade5928a310dce1c4a14fc2b7053d19a62828ed111e50cf6334833c823b2c7c08e87f291f71c1419344e995a220c427448f990621e0440248f79b92135a47ac0f10ea909e60ae82188447088c13c45618ac22c72479c2531dc612f4478cf3b164a2c8c794837d0a1523be16d85ca91db251422748eb86ae0fca46ac4c710b20d5a469c8cb0731233e49b893508ad232e491892708ad13a637a84e88b63204c2d884bc918f284c50684e891870b2402b47118e222072411ce911045227e41886de912b10046e44853913e0dca31dccf1024233ba2d1c64110263b0c2d184ab10461f1c42f88950c75168e761885315e6168a460c3b1110504a6164852b04e10436094810d0ead22ee0f4875084cb099458f44dd89ba0cf2253c4a70a5d04060808b1e916b0a9c7a14895867a216426ec87509b91c066618d4d112a0d5c002870088a703dc22941238246114a459c50f06291f9e3f383551b9122b626984b3043122ae0f481d0915300dc0e348a79bc21e223b2cf4b0eca3d32451c7811036202a2d4c38f0b51228641887050dbd0b1628d81cb059e0b1244fc057009e1b6244ecd7b1039225e2eb86c2912b330c58e8d4d06ae16f42df83d091070c74441489381360e3c1b54891829a1972447c3f71ae511861678461039517d6747882284cb09f4132449b8bea126a446c2010406072a1b6c0f519b5015602a806306d9222e1d983768bc3080426785e09113079c3a84887807222c2442cb2310da26442c88ab70f8219fc3c7488381420da243fc14b122d086e10d8b69043921f61ab8da090f72c7437c8873102e114a43ac357098d21ce7428e870a1a231459948718fce37241ab838b03e5100e76b8ed90bda16a219fc403067d16a64b185a890df131c3dc486b9d96218674788231d6d217e74283031d0d2176413885b800a1b0a42ccd711ae607cc0f3877089f73b0c6db85d51bc21e243648db31b9213ec73e8ddd1d2609e44098e650a0239e425547e79b421f9a42bc00507a121262668f85109120b64168b2490ab09e46d08ddd0fcf36ac3688db30fcd214e7618ebd10950f1e1b9836f05760f1a428cddd04f1213e1ab8da11b65188e1b980570c452136160836890973b3c284854704a612f428984cd10933d0c7a983dd0c71178610184cb03961696160829e855b1784156450b8a2613342d2850a908f21b455185c48fdb3d2c3f68f4c84f73ae476585331d59094613d82508f3b1e740e54101814a0402393c59d0e4d211672e824e8a63137c298484390c21a620c5c18f03160d3a420c101163d08e643a8238907b1bbc21c43c990da0f2241dc79310751a7e6af869e8247048c175483b8c061c7a41bc26f101d1a7e335869e900317a440048358bda0744419ced707123b62417c2010f951d3e46a874e905b173c1eb86010b9a1f4234fc3570c4216f231dce711cce39e431d41619dae3b642f6869f06f1051e0b081468f772c8c43587ba9057131c0f98356905321941cb47718ee21de40e9472f829a1cba413cdbf04ba37023e5c14d028905660bf8158870b3b5c1c28ed88c6318c42c484528f93063c19d460b90ca182a3dac11903a51e76167839089c3138419f473784de201a380c7c90f6913fe39b87cb09fd18963e586248b7b1f243ce8700849b1cdc3e5824c89571cdc3e584aa85471e743e482a28b471f2c2d1450b8f96142a298c7370a61088e3ce87c90445140639b8500868b1cdc1a241a18f3a068213ac7370f3a1f242de827489931e743e484c889871e743e484c28cd71e7433546698f3a1f2433446678f3a1f2433342998f3a0a6207ac79d01e90d5e3e48356896f1f243ce84b689d71f24275400b8f92002c6ca8da883ef1f2c0fb433f8f960cfa411c7371d49207e3e48d92903b1f246c848138e6e3a9a408c9a10b2e114a400c9a10b211ffe59286eb14621c4a2d0c7e10b411fce04c8102849f1f2439b879d1ce2093a31cc7cb09c618e23f7c3551b551fb63b281e70c311fae593823504020b3a3f3cdcb1b2e131a12ac2551661135e26b82788fc70f0443684328faf21b43c747cd82c6051e0a381448f971f2c5928f9715a63e623e5cf970a523e6216cc2eb17620b6212ec25d04b309640e847c99b0e1e5c6c447c79d0a230474347c392f225bc1a747bf899a3d0a3ddcb23145e10ca2b8c19f0ae11ee626e833c8f6b1e740f986530e011ec63ce8b1f19b6185414c47a58c0e11da3cfc79d19b6048467882988f331e643ceccad018e32ba3cdc6c91cf9113659083c917ea11323ccc0f519b51e3e5908991069d1a8e5928553058e1a8a389c33b17de11522d4c38912ba16a2293c2c70a4e19c2304c81b0821) (q (ReplayFast.packedGroup 6 0x39f43bb8e7911e613e428084ab0c4a2bb443d42db963a122c4c8886d089d08362a283e50e5505466a6822b044e357c6b38799053620746d28d971b3e36e4146800b09da2c744368151041a1514592889911360b8c4c8886d0bca17742ba855f039e0764378875b033e0b3c2d282db07f6155a0a8c7d71baa229c3c38151033e06742d6415193222c7431982e3113622646ea8ed91dd63d6c43684750c0e39743648151089d086639b82188b473ca479d8e710b4623c473c84bd1cce3b8c3dc85ed106620aa395c5e51132226c4c883610da72c9437a88310bba15d40e7873d02321b4c2ad81d303160cea389c14b092a2c9444c889b0c66127c1b088310dea0434375855b0e3e1f3c39546f99cba1be43a746eb964a1bd44188575039e1cf408c89e10da61f240e946699e52353411582271abe359c6618799053620746d28d971b3e36e41468e71163a002c27683ff128a25043ff86a307a21d041ab890719b637543c4878710a20cf427e86fb1cce13fc1a2877711e63adc334453d8e02131c41d44ff9cce397447e448b87ca226444d8633012217942ee8575039e122c5928899113617740e786f10aea1c4c4f083610871122e1d88b250de20f041f2836110621cf408c875d106e05744f082ad038a086419d852907ee135446142db964a0d844858831046a0464294882c841b0b8c7758b1d0c662644106819f033a16b2106cead15463e144808d971b3e2c941be8f3b1ce23d6c43684751e52181c2458e5d09ee083416d8ec3121e07fc6ea8dab114e36cc36483d31cfa214427c8e6509fe0d1473c83850a790b6e4808b2505b61bac469420d963a163c10683ae8eb711d430384330ab6163c457811b025a1d6a243c1110abe121a2d6c90f04061e7229ec2550b45121e592889902220d8441886f515a215d448441519cba3ca45518f851b2e367c592837d1e762c742f285dd0aea157c0e78ead02a23b0c48784ff03fe21446d5853c82a32c943788b1d10da05443f989e10b1e083421c88af090e1fe42d6490f87822a8c37042b7963e030c15b47c58f0216843e2490d8da610e2485caa30491242608c882c920b2c9411a85290dea115a154c6f50c010a5e14b82a891431e3440d82ca912f1e04418880e911f21dc22b488983e622723a7cd4d0456089c6cb8da31b3e36e414688a70d9239f400584ed09ee13f41a284ab049a39e42f688331cca07cc3a745b19b563ca440e8d9f0baa36cc27b83d309fa1e241a286c90a0639f41298e930b6223c2438c5dd072d1a365778aa30d191dbe28d87eb05a1060e3ed8bc1030506060c0841e8da31b44428476d8eda1dbc5994561963a26842c4856090771ee4108838b111e33c467783d10242001441347e781ea0a6a3e3ce7d0f673a4c40f474f90a20d5c483453d9b660f4e3f388711b920d5c0028896867f13bc33641f19e623d047aa83dd03e207dc145833f07a63d44794853c8cb31d3c3a5889910f2152a30bce5d11f917862b684938c1e1e72038cb2300e22a8c1fd849516490fee4e3824880e301c459142b78142042206ecd5f1a9a17d447e87c710be20ea038c49d15e601c43c08683092a2c94197846901ba2644231849f08b611ac249886d15e61e043418b25065e264455b86450d8a2c7c2af88990c2e2c742b686f5106209b4307879d029a15340e283fb0b22161c3d987c10ee21d5c08d855b056d124e4c08899039e15a215bc44103a50376319860880e31274450826d132235341158495164a0df479d8f851eb6118c22d846b08d22bcc6af88311ace01c459286f51062127c5798ad108ae21e406e8b25093e1bd4568845710f220c432386450d8a1c142af8575056e1cac08c843905b627843eb40dd8c9a102c38289191266201419387dd0aea07fc1258493043a0f043eb40719d8624144c0889906c21044402857503ae0db414d881d1cba01c40eb8659163e15b42f0879d0a9a037434a83c10ac501c66628dd51a9a08ac1138d971b46367c6dc828d114e1b2400584ed054a39c473e84f904da3bac5798b1f19b618542b682a30bc21e7448387cb10a201c473286411cf21404444884b1e5124166a6822b044e365c6d18d5f1ace18cc66287b1103a367c6dc828d001613b46ea88a7054a336c58f86150b7a241c42886fb0c1e09b41be8eeb15e615b42f0879d0f9601c472e8e651cfe1ddc7948e7109f214044258e791113357c2fa8889121522866a6822b044e002c6cb8da309da1254592837d1e763e146ea8f5b1dd6127c5798b1d19861a4c31987991132226c1b08e7107e212746af890511420a6c76189090aea2074428849b1b3e336c6dc828d114e0a9437d8e7d09f219042808e5d1cca39e4485884b1e51242e6a685f511fa1f1c42f874110b207a419e86530ea1212e479884a921335341158d5f1ace1e6414d881d120e1c0466d49079b2e367c1f987e6920b2c945688831132a0f5431985751302061c36f49039da23b8a47fcd7103de35ca47ec3ef104639c426f483b90b2130c3dc433d9b2e130c3dc87ef067918ae4c8878f1776113a1eac62b107509566df8dc107aa0952447cd4d0f720cf42e38813911e35c2356cf4b0d5a3d32351cd710ee235ca33bc013001e1a8a240c89901961202279c0bd019219da152c4f305491e1e3c382a489ef13cc27b42a18f0e13da0fbc1f70541) (ReplayFast.packedGroup 6 0xcc62ea83310bae22721e9cd971b5620742cf83d28663373442d8330801326b4567883f00110ebe01a8b27092a2c943ca84291645056e22a860102b6074a1b6cb1f19b614f2198cdcd0baa0e2c44442b183121072145c6c30006209a0fbc1f70515042604d8108849b0bb41244183903618cc44b4035806a2c8a094c8310f02060a086c40109ad01de2e2819b069d01c676f82b0806b1274038810d092a00d45928b91132221b431585910f8201dc1f583ed08ce055c58f407780ee067419d8b1e80ef0d943038760806b1254592815100e2043409483af17223bac24a8035078213d403b83eb07da119c0ab8b1e80ef09b40ff886d0d820eac24c8491132217142b187d71e523ab47c28d4d0456089c6cb8da306aa3d6c592837d1e76357c6b385a506ca181c1b687611cba22740ae8d9f0c8608843a88243070a3b0c6a6822b044e002c6ea8e71049900d60388129075e07fc7568f85021a3b0c1aa826d092a3d6c592837d1e7635346af86e106620fb423384590f320b3c14d803500ee119401a826d00ee3ca41aa8f3b048e1d4472e83fa88cb087404487511e520df472e83fa88871bec73e43fb9a9a08ac6af8d67103a3bac7388dd50e9d0ebe58f812903fe1254592810d093e01c45c8833f075e119c2d243af8c1e15b41d485e1121e20bc3eb86f711950dfe45d874086db09b46b88d730362190c1fb433f93222bbc32c42c5859e0b14103837e83071ba43f08182866b0b3c357417f928a1662094c10d0252119c23283ed07d605fa193c5750b69055e2b6815682ff2c7c2b681578c1e072a094cb911ce21254775810d1322127c0388129164a05443238645163e157c19d81d9033a08043628365121e1b8444c87d70956158a094c1291d86055c7618e71164a05444188d5f113622641b0817f163d055e4c08b1f164a0544418826d1abe2644436833b033a08040a68365121e1b8430387d70ac612ac44388b10ed21d844e481c702ae186c078880302ff3ab47c28f5b164a1bd41368dab1a9a08ac6b3899110da089c005833b03b20674100814d028a073c1b2890f1cba15a41b684430c0e1b043eb85631b2e088414d8761025e368c03987db09da36dc0bb874102c216c2094c831164a1bd44c8812915a20c9c1bb84570e360824499887712321d743e9839902fe0cd219dc60f0f3a067c2f0432790622c9437a899102522b441bb832708ae24cc47d42db89ea0cfa16ccbc10fb50ab60ce87ca851b157c34781ce82f7181c219839502f6066a021cb250dea085408c875d009a0ab42ad852906761ccc16482f900ae0fdc0e185970086074445b81e9073906fe2f288ec82a32a8c1fd41299136121c592410d963a20045c88b1d02a21a4c57782db03fe148424a8b2515ce2bb44c883771dd618cc7ad886d093e01c441886f5119e122c1f283ed08ce116408683ed07ca2c9437a88cf1d862bbc0ff8ead1e520df479d8d4d0456089c6af8d670f320a6c40e8da51b2e367c6dc828d1f0a0ecc58e800b09da02442f2812909e6157435182c906ae241c3c482a5037e02447388f290782240476c821b048a091c3a884fd068a140c12988f1097a3b8c767881f1d2639f437d8dd510a106fe3eb8b1f1d8639c41aa81ff0a420294338836b1baa12d41c4821b072603b472e874e8253179459286f5119e2bb431989910aae1f5c0d5852b094e1b8a086c545089e2ab42bd81ab059e075409484f30ae616243fe8773102204340e187710eae14bc2d18266825306ac59286f50e0a04a43828b1d0296126c1d782d90aea073c2cb826f037d04a637584150a5e1f3c4dd84570c0204a2245cb250dea233c418890f0a4a27242454525932221b448785c50ac61f5c59286f50a4a062c517833a8b4b067c0ce84a08b4714b44de45898dea04643ae876d03a515ce58e814b075e0b642cb88170ffa070c203877b0eb906fe0df843885b72c7c7388d4d0456089c6af8d670f320a6c40e8da51b2e367c6dc828d001613b46d58db307a61e24152849f13222c74319815106ee1a4c24a82db164a0df45778f851dd63d6c0388dd510a21bec73e84f90c82140428488f309fe14f466d452b8bba2c9437a88310aea14ac08c875d0176156c391816904d514f66d58d971abe35346618799053614f458e45099e523b0c767850904a623c42d184bd0422198c0b08ee28aaf0f0459286f5106202442f285dd0aea046415685290c1a0b3c0ea8705039e20dc13c84388a571c1436945258dea1b84255857302321d742ad81d302d21c8a255c6070fc628c43b4448b90622c9443687d70ac606ac2ee8575042a046429789bb0a4a14ac13381d509160d940ce82cf120a063c138448b8c0e0f3a193c9c910850b6e5928b1d022220c456886f508ae21dc43c89330aea0c9c3e981190eba1c143fd817f0b1204fc0e9420d833a1cba0a8cb1d10022c7c24c849509222c747ad886d093e01c40a8820d1e52116423383e51a9a08ac6af8d670f320a6c40e8495164a0df479d8e711dd62c743198991093e2a8c7c2848b05b63ab43348ec309560d546ea86f90e260eba255c3e515463e1475686691d862ac45568f291a9a08ac1138d5f1ace330c3cc829b103a36946cb8d9f1b720a34592837d1e7639c458e8633001613b44c88dab1b660f4c3c482a519b61c042638dd510a220ec37d8e6709fe))) (q (ReplayFast.packedGroup 6 0xace46488b88563234455689430fad0aae28c83b90529096e171899106ed08de4368aa301f6066c2c581890d9902764d0809c82172c8c2ad84350f760cca019c033164e042c1718aef11b6192c3238645046e2c8a085c033164e042c1308b1d0f2a20841654121872613ec0e8411d963e0474090410b8e1e042a11bcb2715460ac2085c033164e1e5411b8b1f00960ec412d83c313aa274c3628689055621040858b1c8557029c18c410b9042042a12dc49d163e0ec40258b25058e0bc2128cb23149a1b544e88320846f00cc5778b26834b2c9c3ca86048217198440340fd913608da06cc07b042d035e322825a81270acc155408d834a1162019cb1f009600cc19b849d1646023446f831d172e0ec404982e305c2118c20783a903b2068c33b8a4d13220f2c45c88b115e6162c1fc84690c8a155c2af82c9110a0bcc02d830d0215024e18f8b1f07622c8c0258337093a29344c882f1058e2c9422d849d163e012c0468b23149a0ec4178835d01260c7446f808b0ac20f941f684d5096a0ea44428675034a00c407e80d901ae1a2a120c165048106561008194811b2c8c58f804b00660cdc24e808d0a762bcc5d2853906160b8c2318a4d132222e42958b1d0762183c20781d9090e260406383d304a20bcc16482c70aae2c92185c31f0119094658f804b06160c1c1284075964a146c03a431f863e2c8a22dcb1d06460f3c2c985e50bba0bd4457855f0a7a0e7218fc49d163e012c1d882f1058e2c942648af31322293419b8565090e155c4c08361106215e2130cb1f009609f4080412b9eb60f72046cb23163e0cdc22d83ed011a103c4c8852b0c1e2c72046c45b07be2c941f28b23066e293429e812b066e116c1f283df164a2c8c526853d07da023458f804b093a19d44c8848b0762183c26481cb0d1e07540d280310aca1c1425886c5039e126c28488ae82572c7441089a10b2622bc18f86330a4a04fc09586d504c2074a22dcb23066e15ec22d89910a55116e2bd8033046a2c8c58f851b164a15941d8849d00960cdc4d082f1010a14940eb845a8af700cc11a8b23066e12742bd82e308c6293428d83cb164a1594243457b963a2c7c02583b10c1e15822b9c7d317c61f522b0c49d08b60214178455d811203a22abc6470c8a0a3229ecb230db628c421b452b85c61632292c35f0b1914261ce82f489f7022438b44c985920bc2255cb250a36187a245cb23149a1594243cbf511ba07f41af823688d7012c58f44638402080c20743cb8b86264419b86e107822c8c3c785630b8a01dc36d841f0ec218641e642ed93220d7c4c3410b8cf2074202ac5210efd00ce46d803307be2c940a88b2280671c3c02a803302150966207815d0795042e3198b1d163e1274307840f0152236c0a88b2281532c9428d8676806701543198b1d163e183c1d8803300961274178808508b5024e04980a905f901560198aef11b61c1c24e819908e500ce23187950c8a191c577810b1072203413788190066099459140338c662c7426984b30982134458f860f00aa084c207803280ab0154044810f0136017406040338c662c7458f860f0762042c13e883909a612cc02582130066098c59240338f2a1914323849d05da2b1c17880930c662c7432380c70592021424081cb0d8a0694379873d00661f6412c820e821718cc58e80c7021511a604980a905e509963ca81890d19042e26085390a762c7c025849d04ca0ec40858841014e0c6459283cd00ea044a233c09301520bda231caef0f2a20c44024101963e0ec4080445b893a195c23984598346072a22acdc90f11114e3f8874904b90f4e27788b2875f1b243e3433b81a21b743e24331963a18bc2b0412182420742021c49d00850a2659289cb0de61152142cb1d1342121a0f5cb1d198a1ec20c2ce930a0105f619e84c908021ee20b9c86d164502de5fa845303f9010e1d780430f2e12545928a590dea3cec6a6822b1abe359c6d5822700163d6c0c280b708d6118c22d84691baa20c43ca87810f222c9c7c28d9715e611945918da31dd608543ae837d1b6e13b446888d90d8a01341988ec30e06229c7388b1f19b60a9407a829b07a6214437d8e7d09f219042808f2910960cec58f83b103d61784156814d02e6071472e817d03de39941448e79050a17d4420809b0ea10cee29e84fe830b12546a6822b1abe359c02187811b56089c6cb8da31b6e0cc400584ed075e1e544688e7119b603d414d83d30f120a946ea88510df639f427c86410a0219045928b2306fa3e147ad8dab1d5a207c775850882af181c07dc86d1161010e1d788db164e237446c857510622e440218af3174a1b7c4028b1f163a1b140ec833a80873d6c1d784951e522c8c5928a591062237446c8575023208545fa88db11be1bd4436804307ca157c11a890501f603c456988b707ae1f442e7818d0b99010e4368b251062237446c85751722397437a8a590232236c7c28b2711a22fd446f8d4d0456357c6b3882d15a608d4233845907d60fb43cc829b103a2c7c7388dd51a9a08ac113800b1b4a13b41508b250dea20c408c882d159a2af41be8eeb0eba3cec6d583b102ae2c740c186330dbe365c407897915ce367c0c2804310e6171c27d415b8fa2056c3ec44878c6207f20adc13b02b5119638d81fc8853171c20ec38b10250fee3a881e70e81) (q (ReplayFast.packedGroup 6 0x2c8c5518a4d0fae211c11b408584461ee41c581f280fb09141204035964600d203ac2ff0485013e027833c80c7024403c403580c6226c44c832917e200d404284d1096613042698ba515e62c841cd88db154621b404885c5069e01d420581ab00fa021401a84d309660e6c048869501422c7a03ecb1d0bba1b940c48a99123606ec29789b507b2021c205891b036a06ec58e81ab07660b8c391867f0352291c4528a4912ca06cc1c488170e1601f2043c15d02a6086203ac6330d8a2c7458f81d90141018e01a84b309a62bcc03a8693163a09b4590839b15462644325886d01221e3c1bb85c50c8e191410d88ad03562c7c0c4826902ba11fc2f881a9036e0f6c132896500c60e2404340a18c1e064203ac8db164100d659081e711ce1e345798aa9006a2b1454c89d513a61b1403a82571272102a03ac78d11ce2aa45628a9913a62754362857511f100d658f8035174a2c9424a83cd015a01d41638aa903ce239c050833709a2130429c853b0762044c109809b06ea251c3c742138762021410981d10322010415b41e78142021426884c1163e0ec40f38af3006a2c8455488db066e0b2c32386450499079e59282c71182015c0f342cb9552236c47c871906b615120f3c213032101f6592846b00f9064620782ca82cb059418c40a191422c7201ac03513222c8201ac03511b62c8203ecb25058e122a01ac03516462bcc4c0889911f215d42b44035964618cc58e8b1f071e1c94042807d0396084c0f381d90d8a15c432286470f1a2bcc0c48b21006a219455286070b8218441af854b0322028201ac0351062150a01acba5006a11e2050c59503a501f658f8633163a031c26884d3014201f21c7c0c709a2134c57982e306ee124c21d82e1163e02141c7443b88761914323878d03b21b14591854b126212c221dc40f08762c840488aa90ac62c8a258caa503122a62249c2e1163e02141c782e31116191432384d109820da41638b21164a2aa4126438f813602841c74109963e043c084438f8426072a1b7caa506dd0dce30186f5022a1ea43ee436f91ce1a0219fc60708f102160428b20810f18cc0638b1d04da01e432f81d0810b0dbc0438085066e236c00084d109822e94579833f06e61b1458f84890156124c554862b071e0ec424589d50491124e1b784d1010a0cfc2608af3174a134c259808706e618cc58e8b1f091209b402e80ab07621a6c24543739322236c4c283b306e602ac46d8991130a0ecc02b848b02a22c8a245cb250e8a125413181d1005e1a1219fc0011322236c3a5836f010e021419b84d1096613042698ba515e62c7c24588db067e2c8a245cb250e8a1254233848b164619143238264891726141d882f10082247c20881d104de026c1ba862b00b90d6e2ef835a864f1bc4193439184da0e4c090815506cd0dbe2688060845f1484338408d811a22f4117406187d60e42029c06100a60dba243cd9f1b721752235c2c700ad11a63cc84c51ace22746d084b7112a069a22dc575113d0f0e1ee83c288332c9c57788db083111662c98a4d0e7110ae3c5841487f32c742f2887f05d50436261810c87972c7c66d86150cd50f0e271863909c22bcc14b433d85e62e4417c431f964223742b44223998a2c7458f8cdb0c2a0cf20d3c799098a359c44e829b06ae241c6cb84c304461fbc26b41678a360b1c460840e811b16cc45f822e80670c7c04680330e0e059c591886d149a15942434167863e023417180330c962c9c38388d1019a0ecc24e8b250152146c163840f11062c7a04eca4d01f500ce04686450c8e00cc1f2809d164a0f0c18f8633163a2c7c170860f075100ce1e588db02ce00ca04ec08d07be2c9c59188db0f2a0d02019c647011a00cc04e4167863e0f2c46d825b05c6127459283b3163e012c323864513222c8c1288aa310da29340c485950d8a1aa436685b90c52069c0e982c903ce0bcc1868167089610aa1e5cb2707f200ce18f803305c2191c58f8633163a0f2c12d83b305be2234025864513220b8c24e8b230abe21b452685950a7a16e424981d903461b142ab84f30592074c17981e70cf20c321fcc31f00660b8458f8633163a0fe45934435821e0b5418682bd05e50fe624e80a909250f2e0fe81d909250ed61d8826286832c9c5518340872b17742d3434183121062186c30d0bf502561a0809505e1054646d815086bb0d14281433396461b544e5839486430ecc066430587260c14121431f964629344c8886d01fa023424e8b1f00960ec418f84c9058e2c942b284870aae0a343c988310af10c7e02583b105e10c660cc854f03b50b2e39281ca813b2c9c591886d076a18d434e89c713fe1204194408d95de2c9c1658b2307da0234171840f013a2c743078b1e811b2c8c526831912de25e45778b2705962c8c1ef8b250aca0fb41f583e517961274436836106be14f40eb849b0752023423582f5073a22bc258859300622c7433a8b1e86332bbc59382cb063225ac58f804b16460fb41f5809d01f62c74258860f0cea0ea4046803086330c644c8837686332bbc59382cb07be2c94591886d09150b2e5918aef164e2bcc24e899110da293418c82e305c2118c48782cb0aca121c185834f0ac61b6c3b0431995e612740cc847285970b2c593430b890e01da165cb2501521dba076c5f509fe217c07688270f71) (ReplayFast.packedGroup 6 0x2ec228402d964e1484103831d0059124e0168b2688d3272c23441fb83f6124a0a9c89911ca054a19bc4ed066d14ce4538786866f0cdc3c344ef81ea13121dccdab0802132212fc4ef04be087a14ac99b0c661112141c28307720a52295c2010d290b9637987d085bb0b7417283768a4702041b344ab89562c8227dc5350a6512ae0a88b2287ab0bac25542d391b60b4a1e4cab70791057e1f283d50a4613c20a4c14902be0fb40a244f9901a2f2c407413f963a164c09f44df9ae235cc13487790fd913560e7835f0aea23d407d44b1904639c426f44ab876211da233cb2505860c4222ec86908ba2574590443387da1f2a212c6330dfd101e37b86f507ef148c25543e1964a0f8430f43e996461b5c2b343e79dae256476c43bf80c23974364436383ea0e0a180c30100e906c60d881da86af357c2048508866f121c453431591a22c82151caf3130900b61df8ba5062900a6014802d038107360e6872c853f1a7c263429b902e20945994211802e004459383e705a1082e37b88310ea9065e01781d0832b188c21740e783761552069c3b30bfe1b3c073406d87d20652030c4f91ce239f2018cb1f19b603d43888d4d09f601840f2835703d6065c018819901a6018466d80f50e2213ec6a681e506ae07ac018806c81a7365c0ff82031b3e37546d58db310a2372410880d31a9a007431d820b09a9034e1b1882701a60f442de8cc30536133c24e84630322119c14f429b83321092036c19908661092030ccdb01ea1c4427d806d006235346af829b06ae1c046b88d7304d216fc2eb8615054620c41b184330ef61dd459286f5032e1e5c175888d05be10fc591852b15ce2bb425883b100c20b3c1608337164217a455b844d0b52101c1b8809b07ed14ae418809489632c94568888f0961132e025849d05e10dce568878506e5082e1368827006e082a212c197084a0ae400a888c88ef072c167884c8573127423941bb8762029416081ba81570ae43c180ab091101b60368d4d08ee1e6438884fb19b61c0414d81991abd11de036861503321c7466d8d5f1a9a03d4388829b09f60d5c15182690bae060c1b143eb8f320a6a19dc4630b5501b603680f519b50c4e40d85e9156e0cea036cd4d0e2213ec1898d5f0536336c38083eb00da15b21f5c71109f635341898d5f05360d5c2eb826919b61c0430a82a3006220c41b1881b0c660fac450851b0fd510ce4188af301290fae3cb8af310150c4e22982df05c222320cbc00f002e2232077c5290469025631988a280db003c006840e806300c41ef8b24808b2c840fe880080632c8c58f803105d60faa018c3eb05c2336c07a8711163e353427d8cc30b7a18ec58e8cef19e21ae41b183eb03aa0cbc1f2806d09961c0414d8d5f0d66156c29e81cf0bb62c7440d80f51a9a1c0414d8d5f008a065c661849d08ee0c4c3038597086600c443480ef012a14aa29ec55b032e003424e840f08ee181c431843287d70fac446452d859223021b1cd9703fe367c6ea8dab1b66214442e8dc8846f0d8c11b420b9b7e0e2c10585508a5703d46a6885906ae0a6c6af85f7163a330c2de86530c7622ac1e845099ace227227fcdd5114d10ce2198b2289f707fc6ea885488db0f941ef846c89e7054459244d781220e6a251c73516450d3e59088d1069d02a659284a30151135666185bc899336dc6e644c1805e188a25bc63b10b912d634f886e89671c1409d41f995ce07e21a1c343164d0d46593834311be096c1a8446f964a127c24e846f10ee15d43da44b183a616842fe87dc894b0104179449382d615aa234c6e7121911660e7835f08d110de36d845881df03bc66d8cef0b790a562528294886710cc5e78436888b260c5fc8980887f127c132441f949a107a089c113087e1114336448b861a0cf2154c2a916490f36592849507be0f32240c8310e110d0e28d834282771f6409d87d0813b162c04e445181720d7c2284473881e11ca23ec60706c911a613f815286832c9c470834088cb2c9c46d834088a70ec4163873e81f7264407d44518e2a15ba1bac2c707620dd21decb1f0a42029413e83bd0206014c0e8443b90620d4a212c2e10cad07e64d08ab1149220940fc4419892e0f7c23d43e387c611ca0edc27d0096076a1e3c521078d105e59282c70a7d0e8630a8b1e84930f941ef8b23164a2a8c46d824884e709cc6b88227045635345bd8d7286172c844cb83a0834f0c2c590410d821a069a193c0bb064d0f6e4428b20852316e414843d98cce11a202ac055164d0cee070833a87ab236c48543d38ede2c9a1cfcaef0c95054e4e48152871f0f4c593435b8e321192194c5b7164506fe0df8b2085ff1f5c59042d985b21f62030c31b00c10ac61588b2085f31fd422942eb85c21c92165c8d707a90ade05e848084d3007400c81f2811f008c00f81f280d718ac5904027811e009c035402f85f600bc178426588e62ddc23e42578f2e0f0453a8416849b2ab45588b32848b0664171849d08e5090e296888083cf079c592424190122f7c402423790361144175858f0bc6156a0d2cb2715de239c0d28bff0ca90866551841884272c7c1d8810283cf0af418841bb802e0044167852106d106de06780d1073906d61d9839f169a0be20d9c60708e906ae207835083531d0c212415390c61a62056cb25058e1d12043cb211322))))) (q (q (q (ReplayFast.packedGroup 6 0x266419544b18ca60dfa257c11b01fe22ba254c4bd1f0a142a054cb2503de02a409c434f93220d3a23fc199048a11f407d447b87622c7a20cc607083111e646888ee847307f411c43e99646272c1f4446b8276074a11bc8eb083d06c62588eb682d72b9c576899b0c6608da0a2c16b036205121b7c78d15de0dba0b2c16503a111362218422886b399421a444790fa23aa222c1e90ea110d629f83088297052c0cd42f990ea0be2210c513084110ae46d8a98884718fc2a544218ba20f0a20fc35509590fbe6cb81b881b303640f643cf963a043c2ae436387fe3b0c76541f39ae235cc47f836303e50f2624a858c875b0b8c1d9897e873b0b8c4ce898084970ee46cb84868197127413240bf809a092a05dc0bf0176157c065439993020b8c2d54387883e2c8a1b8c36b172e0dc21c0cb23139211fa1bace6707dd036627d8b208103020406c437387e221d4329881285d30ba4084830c84f73b0c13d43578a3611aa1a9c0c30a010d2612f83571a990c860528374862b357c2a843098a96030e7388e78813f2c7c04f804b05aa030c1a442f991ee17ca168cb2111c621c211cc35f0472073a156c8a70f3509be46d86ed0685070e38c84a882672c840fe83988077153c0e8803b038504be099812f0ac1097e1e4889d103a1cec1f5421f90ea23da0ebc7b903e621d20dcc8eb095a14b41aa856682db079443a4167963e09f433d4139881e114a09ac16708a503de2a78381070e1c82079c7eb121d03a60b689c7164e272c1f281351642087c436825f1642087c436899105be0b8c09a8495163e05b405389c7164e272c1f280b902722c8410f82e3132202e443682df092a2c7c0b689c7164e284c4e58a0b11a203a459088d113ae0bfc48e825a81d303ec45c83cf01e603dc0788b1d05da221c1d9891d05fe01ac1cc83c1012214ac231826d0cea01e407484351062092a09cc1ef0a360ec4163857106d211ec23e86ed02ae22e407981d705da06e40d6852f1372139c223813d02720e6212fc55f03fa04bc2a28463121d092e0258754843f04d424a83e504c9086e1e082fe826f20841a941359642271c5938b1f026e07bc09a855f1392272c3628af311a219320fac35f052907be28d82c71181075e17181d6826f27244e589c7164e1b14579816d014e04dc17181d7164104de09a855f163e284c50588310e3607bc4e38b27026a157c57989c913962c7c36281d5092a012c03681cb06be0b0c09b8b2083df1d5402683b483af1c1c19086ed11a2071628d865a826f0c8417841359392272c3628af3017212040b681371392272c3628af3036a2f6c0b68137026a27244e589c7164e1b145798b1f014e0f94405826f0afa102c1d9893903ae125428d82c706d60da425784cf06360c7c02e814f05ee00bc31386d8836b1c1c590416d9426283450589c9043605b441887d10f2606d40cc8575163e1d5402683b4836b27244e38b2707ca12540b682650436283450988310fa21c140ea87930f2e15cc4e586c515e6282c23c860706c20714036851b058e0b3c590849310da264406683c1028222e40da84a302ee0e720e2c4d5164105b64e38b271426283417082df0ada20c410d82d108e20c2405c845f138e2c9c29d8af30a72284c50685731392272c36282e30496125450583e5118e0c54156806500da1f3421184210aea082458f816d0eba1444381804d0cfa097c0e282f903ea07bc10f8b31095e2c841d6899105e61114429431585a2271c5938af31392272c36282e3164226442228167163d0b4617089c707ca0c540ce82d0862b284c10d89c7164e272c50589c907ca11f418480b910620c5403684d516410c5617082d08613284c50689c90e0a20c43e8424b9426282c1258b21006620c4192804d0b31092e4e4821b142628344188a4d05c61f44382858b01f62c8210dc8310612284c505821b08e2066438e8755163e01341da421b938e0c2457989c913961b1410d8705163e08340ea8b270af60c543268b20843711344e38b2706122bcc4e489cb0d8a12545098a0d17fa0f94402880b0fba15d413781d7163e086c1b987a90a4e1bb4215421b841a092c20784790c0e165c08a83150122086c11083c102ba0bfc3a98b208b330ed458f45978376163616383b1029d11364e381ff164d0c264e38b27092a0f940ff8b21089a099203ac07506120e4a182c8a7077d01d603a83048af70b3c293444d90da271c593851d07ca12141e0848317fa0c7416f840f0ae2197423e86be877703c407d414f881e0eec0e541418282053c226456f90da264445c456d8f2e15542b045698c5a1c7a2b3cdab10e9158641887d08633125c18c4045865e011207ac0f5113a207439d87e68aa313bc6b3881d06ae35343f344eb87b221f42048d4c866f13ac19b45338866131427683b90a6511be24a846e834313bc0d0454b9d2a207a2a1ce9511e5140674a850080c31bec030453f8df639fa29ec6c900c114d66e587888a5b372c428427384e6368a263c2731b49002e139800a844f089c6d144c5844e3692219c22700150fce2de83f287e316f426343d98b7a36821e4c79907e10c9e3cc84c481eb03d41f8415f95de057a086c3d90219032e065832683470f24590414983460522105c19d086505b60b6820a88a321e4296421984322c9a195cab306550d060648340840f) (ReplayFast.packedGroup 6 0xfc21b7c0f51b3e330c58e8db3095a14b4273836e812f025c1794295844e08ea0fac8310c661c0c2bb871b0e320d8435b41e390620a540fa8361078505ae6cb8327044e077c2438dab1b3e36cc6af8d4d07d605ac738879b03c6399473c84250185087e226821f0f65036e73880db1b56353466d8b1f1b2e330c1b68443022e3ae2229ccdb163e36ac2148e710f360fcc28584439cca110a1cacb1d0c5a0e52221ce711cf2110a06ac37f01aa0f4208bcd5f022d108e3d9842309aa09ec41384ac888b20e405f44439b2e330c58e85f501da038414f83d10ca61112219c66507f621aa215ccf119de194c359837e83af075c298437386e62c820ebcd970bda20cc1b981d683c7365c0ef8d9f1abe35341f581e2884b03b421285f4884318f41a9421f9b2e135413d80e1104e216410f41178a62135413d80e110b2209c4228cf119de194c08b837e81b7365c66d8dab1abe330c6a683eb08562c7c0ef8d9f1b662c7447b80db0b8e10841c1437389ce198c0b04301964a3cec18040db9b2e35346af83eb06e6077c6cf8db311ee0e2c06d442b90ea18841b943f39b2e330c0ef8d9f1b5636cc6af83f3163910a66cb8cc303be367c6d98327044e121c58e84550a6a0fa414f442589aa038446a441d89aa038442c44198b9e11aa20ac1fd093506e666d8b1f03720d346788cef0ca6045c40943f5831210aa1f9c1e30cd612b41f4c421096d0f66387842487871c6436f437399862c741e1887482d711541c583d881b7365c66181df1b3e36cc58e837301aa036c2e3816a86e7365c0ef8d9f1b66357c1f5881306e60fa20b5c3d102d50fa608684b711ed0f6622a85350b8e204c43a43c38b7e0fc41b980db07a10e0e6cb8d5f11ee1074086434d83c60d3411b862102890dbe1e883f0869b107c0f143498c76209a0f8c51f03e1078e6d58db3095a10a40dc41df864e0d220eecb1f19b618540a240f783c207740f181df01ed0d0613d840306110c660e6831886031efc1be830085df110c73284fb1cf2094c2fa85130a020bba180c513060100260048b22866b0794284432b834207da18cc1a1052d0c3e1428ecb04a60afc18743119d96033c430409983ca0262187c513097a2122184c5030b5e094c254430183b63d4c180829685df076c25e82ef052d0c061ee81a085df1a440d042dd9e5e0b72153c2a70a290ba61538f4485cf133428a42dd899a3d1215fced11dc90a167678506848b3b3c772423b886613b2005c00b09d9082e7c183f4840f3e0c27141e79f0613820edcf8507e907367c284e283433e14270419b812210520cac195164905fe17382e8801b003419a40f3954603ca03ac30100e905c646e8568829308040a44145813e0fca094c201041502f605e83408147191c103409f84be0f6204cc1a1113902361a28504801309840af800902a60cbc362836f164e0664094811109d21e044188ad10aea073c2fe83d70e4e074c2ad886910ee11b4120880f15e61eac3d3847d09450026004809f00122c7c13e804b011a2c940b8849702be2c9c3c68aa511ce028c18c80990762210204fcb25092e05c40cc8b1f03b6077413e804b05d60f7c18881e708ce0c6404f855501320644420814505de1df2046cb25092e06640af8aef15e62c9c1a6841907be0b8c590823b156e21b446889910b0201da004c8310f02057c142817f1796191c322819b0e8e1c643a682d904fe0d7c00487df0fca023459081cd05b9066e0bf87811796057c0d28831101a057c41887810f5a101c16c417f83362c940af81a507be20c43c08199050a2bb45798419048a05fc3a382d9011a15bc590417f82be069459283df15e60664122841910621e04094880f02fd066e3c0883102be104440287470f5a0b620bfcb21156e21b4468899102fe066c093891703a61edc30942838a320a0a0b5c3f111ed057e0b58aef16422c8c58f8309065605ac3c6815f048a192c3228647015211920cac1d1057e0652184cb2115e605ac3c68b1f006a0c2446d830f1646123c4e886c50e0e114a195c16b09550c2659284ab02d7160c593816b163e07bc0368138850b2b9c19541cd948e15ba0b5cb21164605ac58f8b27050a0bac24e81990c1e0ea4239847f105e05340e64285964237546a6822b19b603d4262816b04c20ee44538533163e2c94591837d1e523bac30a8f3b1f0a397429e8f5b050a18cc66283d90da2399429f835309f6094c28983c31ea63d0c26684bd0a0239c473c85f506110a165928b2306fa3cec7948eeb1baa35341158cdb01ea13140b582610772229c72e8b1f0c2a1e0457982850da214cc29e8e650a7e0d4c27d82530a263e141e18f531e86133425e85011ce239e42fa83099e763e1476183831d9e0c24756428581ea0f643048cc482d72c744508b2702d602a458f416b963a0fa4591816b163a206c14243e9963a18cc3c08608850b2c8c58e8b21100217a41f482848a231bb440045019d8614021d9c3b30199142e73280c28a03151c0618ece89f73b0c2838ecf1d5a10d2061c0c30a850f1e1e283e7078d108667886b919dd0e0e7948b2304f6033c3f68382878f1db434b43838806108207bc3c7070603da273cdc10fe236fa26ac02300421d42067c0cf01a21d02070c0db01c21d0213dc01900361d42051cb25164e106c2ac8529014507b613d81ec8657)) (q (ReplayFast.packedGroup 6 0x86203ecbff0835014e163802e808b027c6d94007800e014c5778b23163a2bcc03e8b25163a2c84198804480fb0d0c2884053800e2c744188094800f330c1938d97052a39740038dd505423bac01a8f5b15e6089c5918b1d16422c7c66d805303be06e409b811d090e39947618e71114e14fc73c853d0842036c1aa8ead086a01f45928f3b06fa3ca41878eb70bea10ac06e40db800e375466183271b2e089c02981df090e229c0dc8b1d15e62c8408e8e5d052a0a8429e8e650a7e108427d8e71164604dc6a68cdb163e3bac01a8f5b1b560db422181170a0207b425e82b501b63cf41be82a703b607dc0d083dd1ea60ba47978f2881b7397400380530372399458e8af3164204746ea8cc3064e365c11381df090e229c29f8cdb1b56110c2808295054214f421084fb1dd612f415a8b1f1ce22c8c09b8d4d06da045c0f680db02d63b0c6af80351eb6040c45a8f4b1e9a137c2f781f10896290c36383fb02c20abc1e880ec80fb06ec0f7820d0791014e66d8b1f1642330c1938d97052a39740038dd505422c743198eeb0a7614e45d280351eb62bcc1138b2303ca1274019804b1a9a097c6cf8487114e14f40fa811d1d860ec473880a901ee1e6c1be8f291b560d540fd827d00a614840528167026a01f40c28ead1e761ecc1878eb70bea39e473284ad046e05143cf8653077a1014171870c81ef001c6ea83271b2e089c59080331a9a097c24388a706de0a5472e82a10a7a399429f8353163a2bcc08e84fb163e3bac01a8f5b164602a406a837d0a0212f415a8f2905ce076c0fb81a107ba3d4c07b87be823b0b2c0f140f79e7601b409a4053814a148413e807d07623a143a8807500be014c1c780f7052614da081cec3061e3ca2070c169030101de47b85c7070500ee6cb8b3104aa23fc26e400796462c740038b2110da3ab41ef899b0c6600ec7ad8eeb1cba0c9c6cb8295044e0d0c108890f04de0c7479485c505fe0e5c2b88e710bba040c070847d035616ac07481d900da22441718f3d0a4a357c0ef8dab0b7601dc2ca8d4d0d460fac6cf848709ce17bc1e188eb10ea13dc29e88f7068a0d02081cb2310da0f7c2d5847d05c616143b440e1923e0d4201dcaef0732236c590400796462c847568cdb163e03841aa8cc3064e365c14a8e5d1baa0a841808f5b164a0df479d8eeb044e001c7618521014a3ca40118d4d04be121c453853d068a00ec25681b9028a09f403e86530c761d4441a83090f6639c43cd403b96462c9459080230602001c79480e1163e02942908ead1baa3d6c7758d97023a09f403e8b1f04fa06640528ec3064e0a5472e82a1164a0df479d82271a9a097c24388a70a7a10d41a2830907620a0c0258ed71db217b44198385106a040c1c6811f0075047672e8ec316460c9c6cb82951baa0a84592837d1e763bac11381df090e229c29e8435068a0c2476b8ed90bda258c1bf8e7105dd008e4368b1d13360d22003cb23164221b458e899b05960ac40fc8cdb163e03841aa8cc31b2e375400384ad037209f4019849d009635340a28cf119de194c31d86bd0d76059401181e315da0ec415d840516660cf41718a470565001e5918b2110da2c744cd88d1037e39c416583ff056207e47568cdb163e03841aa83271b2e0a5472e8dd505420c0477582271cca39e429080a50762064c13e80330096084c03e8d4d04be121c453853d086a0d1413a8eb70bea3a1474384d50a1a1d0441881e3118a0474576887306b20a6c00341b99baa2c8c6cb8cc31abe077c09b8d9f1a9a0fac0dc40078eda001a0c9ce5d1cca330c1938d97052a37541508eeb1646089c0ef8137090e229c29e8435068a09d475b85f509620372070cdab1baa0c047ad8b25163a266c591828b1e522c84756886d03260d24070419399b62c7c6d583271b2e0a5472e8dd505423bac591842907e604dc29e8e65086a0db41a2861703250d264108565072a1492070c3271b2e0a5472e82a101c2229c29e834516462c941be8f3b1dd6353412f836f1b3e10d46d98424827f00cc6a6413790622c74319899b026e1c3c1b086fd027d0a2e1938d97052a39746ea82a11b560c041d280e1114e14f45928b2302a63bac08885751ce21e6c09f8d4d06de0354732842101862c8475681939d6e0a2a09fc831163a18cc4cd8593149a04dc410813f06920d8438281930e4e074a1d2ccdb163e36ac1938d97052a39741508b23164a3bac21483f3022214f47328453088614fc1a983a505162c821d2cb1d133639745918eb701b63abc2b2886d0a490d263b1843686833ab45908ec305de10d41a0430196462c940a88b2080770e9401d428b9cca14fc7ad827507fe13ec28084bd056a3ca418042759eb6141448184bd056a0c047944171814e05c2076c28b04e9038666d8b1f19860c9c6cb8227163a121c26483490132139c42b40d59ce239741b78e651cf2336c6cb8cc301da035432983f081ab365c661825f1b3e36cc72e8b1d07fa17d41f880e101a910967618e5d1ce20c2476b8ed90bda0dcc4b1837f095a0bba1fece710a5a17cc07643e99d9609ec43042259b7e37041fe86c30fee08921a4c3271b2e089c24384c9069202621e1cd9719b603d46cf8dab1b66330c1938227090e2c7c58e84550a6a0fa41f8436f9b2e336c07a8d9f1b662c7c661836f095a14b400288270c76) (q (ReplayFast.packedGroup 6 0x8ac6ea831f007a33140ef85331abe057c1dc88a700c23ca47568b211d8636ac5928f3d0a360b1c0c28cdb02fa078c06a82530046397409a4047963e02645908991001a000c418878105d6011c197860f075201ac38d84f903da1eb42c883d70dda03ba035c31f016e2c82023cb21156e21b44c88b2507be146c0f785ab05c60b7c023857104de069423e85910ed201aa05bc55f03fa073c1ed80010ae211f204ccb21156e21b418f8991001a1e04577839b02a2070c46d82490d06179c592835f039e01ac0c4800102f602640f78b1e813315c41b2406996422adc436831f132205042c385e711b2068c09e8758807b060c04c8574801b000c3c0803d0e361c6413f8b211322035c1af800d06ed00f60018781106213e43d6840705b10036203893712721582001cb1f0246003417580e7076206ec38c871b0e3a02942908b23164226440fe886d156e0c7c2c8806b0aea024401e828d0abe0b24228841306d6224c1bd819107520e240018160807b0ec459283f702de0752006c069164226445918ab7016e0414579800d0dda0c7418d859105fe15c40c887a107da00f2082c0b70f2e2c840348b23065e2adc18f8123014a148441882410c8e1b140fe828d00020bfc164845107620414175836b11260ea42b881910712058205bcb2100d22c8c55b8991024620c427c80b715e606ec175800d0dda0c742c882ff075215c43db803c816f20c427c8b2100d22c8c1978ab710da0c7c4c88123014a148412085410d8a07f41468001016e0bfc1648451076206442b887b706d6224c1f68205028e1a941c0403d88fa1d82006cb2100d2048c591832f17960bac07381bb15de2bcc18f835f156e21b44c88521090608bc18b83e507da0ea4164803d082619d400682b70122073c0d182090d41008e0b88ecb097a1efc28f80ed037e068407b8023022d01a60918068820b0904063810482472c8c0918b2111a221b4035891f12460c7c197855703c9048e2908b2111a221b40358947164a0f7c1758321092a048a0f8c7bf0a3e03b40df81a101ee045c7a58f4d0bde1764225843283db1e8c3de84f883cb234417641e39ce211320edc53b09320aaa0eac0a5058906f65bb81bc839b10d42f985af10c212f47658665039901c614e8ecb0a2601c40ea41cd856a22d415381cc83ab1efc0e6c0ed01ee06840dfc29715e607da068c5f31d8603420dbce5d026903460db80d1037d040608086f5017d06fe7618ead164216bc12283e9080506e60f784608213042458f41b79d5a10d42f98ead164216bc122831106f1065e0588196808b336c18a8d5f07960114310884e83630a7c1d041a5834a11f41f283df08262c920d2c3290b020f320cfcb25092a09da0c9c495058e0bda0c2c6a31026219c44980570dda01aa084c109088a19ca0c0c233045a1872043cb2111b609441af808682e3240c1b182be82db0b0c0c8416b9dae3b641e283e7050e258c4ae8a550b1105a643081450f71059e3828415039d05963df80f682c3051c0e8400b84e6002a0afc11d098d052e223841f0ace14b20a2c4d504f6209a09bc5af048a3b5c76c85ed1d96258c40982f910c104d61ba81b0825724fc2c44123882e0b3a04ac7050129047e6cb803080471ab401185d8823b0c9c19a81de822f3d5409541159ea6081a081cf53039903de7a9812a81db3d6c0ed40dd9eb6082a06ac3450509030e00385b905221524303854c806300c41a6409f8062027a009c16d053d0036009800c806300c427540bd9b2e194c1c584b4816f2c8455b8828812b02540e7409996422adc46c860a80d32c941ef81ef0376125420b83c8806302640ef40238bda1992003c0071642008c58e881b0bd22684591863302460c4c23c400780462c7400388a1164e07fc5908b2310da008c55b8f291cba001c58e85e90646057c4508b270062399440d87970c6610447ad8af31342048c206832703be131411d8dd50542092c0c18313114e1c7438c80b70a7a14fc2e583f906a619443a08eeb00d216ac1ef82e308fa052a034cf3b1ce20bba023c2e1081e01a41f04023808e0c9c6cb822716422c8c00380bd164e07fc0618b250046353412f848709fe00c472e82951baa0a8429e8e650a7e108427d8dab06fa3cec7758f5b1e52094c28980dd1ea61efc25e850101a9030e00380bd164e030c25f8af3099e2c840238797163a0b1c41886df06b61c6432486e502e20da2061c3271b2e0a5472e8007017a2c9c6ea82a1044e2c8459181ff08c616ac59280231a9a097c24384ff0a7a00c4732853f084236ac6cf8db306fa3cec77580471eb63ca421280c301a902f658e8b23000e1e5c59088db0c662bbc38380bd09a616ac27940bd95de2a8c436899b017a116c16840dd83b60f7418c8af30655027e0f283ee808f2c8c0038797163a266c04f81a51062080c2318047000e2c74591809f034a1e5c319899b06762bcc0f188e9022a26142038937025d011e59286f502a60444568813b163e116c2ba8af301b609941f283a9033e0d1c0ea80470f4a116423481d30b1e2c8443688af036e0bd206dcad10276127c24e81190ba6156c237409f963a266c59180070f2e07fc5938aef11ce01f449b832c812b1bbc1a5407d964e01f4213400796462c74003863313362c9c590839b073e02542ee89d106bd025659388db0cde) (ReplayFast.packedGroup 6 0x3ab43cd8065164235340018cdb01a61f9c6ea806f04d2023c076841d0f6503760038b1f0c2a336c00180dd04d2023c0768dd5013210d206ec007163e185466d8d4d1d86000c6cb810d098610d42d7809f06e604d46ea87b880df1e6c6cb84470296108c06840659abe2c840cc80070006365c58f8cdb04c2034c6d5859f000e3754175860f075239740258201029215ac0328ead01ba39c403780ec80971274003860f00960ec4207819105820bc208fc20d0141034e18a813f01e9028600381bb014102b6592851b0159028e002899110621c3c05183250ebe07f40d787670bf2034c44c8989039216e418681ad0a5e23341db89b4818b031414741198006365c77580d90cca0dcc127409f82e22c82009cd970026027c2f98169036d045e21781a9022b065c17d41058a560642081c99110da29342b280fd08b103e610b8b81044103be1d88356803f07fc00f40ed9d8620d42d7408d886a0232075c1cf0e0a0b92073c4d504f60e42072c0d50ed60232071c17902e90386063863301c5037e234874080ff3cec5928b231e520df403f40af9baa12b204bc0af012d037613681e1115101fe289816501010036006807f02290206006808101b9036e171898081af0f5400340958e1e0252069c6c502cd009e0138b1c813f027c04c40cb8502076a05bc487066e0c1204ec6db148a0e1a04ccd5f0cd6047a006c1bf03ce00340d0408b801a07c2043c00d0399020600680ec80ff0034081402d801a00b203ec00d092501ee006821080f300341a84073801a0d0a02ac00d00a901c600683d280c300343f54059801a1b82029c00d0469010e0068484806b0204218400d964620c43ca8aef0a82014c5778795001a010c171803480872c841cd864b0262010a029cb250955000e001800680872a8c1fa403b892a014a00fc019003e0084090402b8782158c0a182fe802b1e5c21d4009800e2c8c5798011002a2bbc59383a904ca032c0048aed15ce005c01581ff094100ae590886d0562125459288d11322127c0088015075200040888ad110621bd42ba80db08ae061c3828877013a010c0458257069e1714095400996422bbc5938003002200541d48af3002e0b3c1e98ec304ca3754000802b0e3a2de40b98b2315da2b9c24f8af30afe20c459286f50eba0f1c3aa8ead13222c9c11a850f0a2e14a41be8905059201645268d4d001228bc154818d031e0a244eb82ff0f8607f407888b68013127c4188b250dea1d540268e5d1b2e357c00582a1023209cc6d58f3b164e1b0c26488a70a7a0d7420c8797030e1c143708e7101e23ca427a84910f362c7c66d88b707620c543f3833d0b3e087c18384ad0b5e00ec0044059964a20c408c86f50eaa01cc03c8418805726445778b27002200541d48af3002e0b3c11a85290afe0f4c5928265093e00040d98475164621b4015825705721bd4418890507ae01640ad89cb00c2063419c818f00e100ae5798017164e004400a83a907a60b3c24f8001057200aa03cc18707761c12039cb250dea2644517818d0672063c14480718ade03e4099812f06bd01861388243106204ec0e985cf02b21c6c1334059895e1d5c096806080572c8c436899115e608d4294857f164a1bd4418890500e220c437a8b2310da128c0ae899112f223740ab856f00b215d4015818d042a1d7407884b30ee101c62e28397031604bc2ba81190eba03840e9406f8f36108a035cead164216bc1b98136807300e407d406985c6166a031c7e90499018609288ae80bb1d9c25782d680b32c8c52684a306661b6c0d3405796420dfc3a889450b8a113c1e0806280a30c3425281d080932c9c3ca800d11b62bbc03e404780e601bc10b400d808e2bbc0068b2309e22c82023ca7b14ee011c0da8a7717ca1a0c32281891645011e5648529158e0f940568b25092a0b1c53d8a69008e11ec01781d116460bfc4498b1e808f011c59189d1139e1b141cf8b20808f0f945638b25058e14a41718495033e02c417b8b1e808b171c351403d8066357a015c03904da06f439640278112043c07240259cba10d2006cac7164a125400683b1163d00362948ac7164a0b1c0038003007a011c0128a7914fe0034003803705c609b40248045004e18dc06f86b500560bca013c007006e09b40228026801b2b1c0068b25159229ac53e852907be0744003800304da2c94163842f032a112426d84bb00a1012626b8b22808b1a1c1ce402781d6012401582f2804b001c1368b250352055402284b909b20d9c2a9802700fe00940e3405196461c8c26b8278808f2b1c5928035806a16aa022c203000e020c0d484b900f100f653c8be5106215e43228086804701ec291400d958e2c9456482c714f229fc003852900060224136802309b6134425d805900ba01441b8800d0b55008e04482c700ae123400680350b55003617183ad018e034a004c13500e1000e591800900060c7c01e8cc5080236ac6ea800d095a2c7c30a8044801b2c7c00480030f02011c579868300d23bac01a85831a9a08ac6ea831f007a33140ef85331abe057c1dc88a700c23ca45908ab710da2644756800d1d8636ac30a806b065e157c0e781fd1ce2336c11c82b70b22113435180d502fa094c0db80231e76281c50d83810f5e0f5a035c00d0762185400480030f02011c579868300d23bac01a85831a9a)))) (q (q (ReplayFast.packedGroup 6 0x9bc04783df092a047c05487450ae216ac15283bf00b2243c6d58d5f1cba11f4171859f0fce21b44c8802b05fe1e6c2b781270b761944449821f044a0dfc02880e5015e20cc043401b95e60cea007c007163e183c28d800515e62c8c00d83df00a60c6c590870f0762293401983c9001e080441880f300b200743b382d7009a046c07f806904c5007659180e907be293428d805316421bb4015810a80372c7c003860f0a36001457983df079a0fdc029831b0792146c57983df00a62c843768b23149a1254007820100ce0f8c079805900f20b8c4b585950b7621b4015809d03a5006602e8062800b001c7618b230006365c7758f2900ca0f7c16380191a9a09b411582270476001479e83cd015a2c84756801b018e18cc6628b1f19b6023c0ee825f0c2a183c1d8811f090e36ac15283f1003a008c17182df04b6103c72e857112da01b40a6886d0a7a357c03b80c301ba00940bf84bd01ca39c419e82530be6010441a808a8047019400283cd07be02b400d8b1f0c8a18cc0638b21000e0bac1d8860f04da1254163851b07be2c8c011831b059e15c40ec833f06be00e41e7811480470ec4260401d800e2c7c17583b10c1e191c5908495058e146c1ef86ed03fa014c24480ef0c46076429c80b3006e1724020840f0372038417e86b101260e9c185401b80360074590899100ca0f7c00280ad079a001c00c826d058e146c1b083b313021bb41378623006e008c238845f038200a4027401b9642264403283df000a02b41e68495058e146c41880030d06201438c801b03fa11ec06d805b022a017c311402380ca146c1ef8005015a0b1c1e684950981007603283df000a02b41e68495058e146c3cb82030402118c39481ab099e11ec260400580ca0064591801d1baa1c6438d871d1cba0df4003800304da353424a82c70a360f7c7948d971dd62c7c66d860f0762047c17580f51b56167c5908ead011e07f40238e711abe03543cd87e704a6087c0028b23164221b475683b11d86000c6cb8eeb078200ac3c7889310260dfc037814b097a17cc173886101023b2c07b82dd0cca075c06c4005800a1e5c10084630676133c44680d700760d5c00080ab014e15d436281d1033600d2002c11f1b56001c1758495058e146c1ef807d000a167416740059ce23ab40018d970b3e001c17583b10c1e09b47618eeb00fa016418d82cf020a05346ea80890ea201ac25e82e7010203dc16e8005007e117c01740058ea2000c6cb859f1d863bac0e88835000a199476588610be6052c02280ae803b2c8400c8d4d19b603d40018d9700ca2c7c08f8dab0b3e00742038831017e001c175860f0c2a0f7c28d80231cba2c8c1be826d058e3ca47618eeb011e011c6af80d50eaa094c02580c70c6619140848cc51d5a03740d884bd00ee0b9c04080f705ba01c44c88b2310da0764100859d029a06741af848b018501c60c8840f00e20b3c6ea80ab0a7614e4244808503e604d4765811880972644591886d000e183c28d8023092a0b1c40287970f220d844c086ed03fa12241ab80f1076a025c45b840f0b3a0142023c06d0095008e1d88b1e803b101c0328a1710622c7c08f8a19000e183c1d882eb1642146c00e80070c1e1e5c10087d1014e035a00ec023014e1f443c98b2301d20d8415b857501722c844188065080e006458f83b1000e0bac08f8a5713fa286450b8b2301d20b1c28d800310da264415b801d0912071405387d101d61f4c3cb87910c8e082403e80cd07821c8c0a0817703a609ac22e86e3117a129a011c495058e146c591800306d20dc423b86ed03b216744c8855701b61aac1cc805f00b61b6200ecb230dda0b3c4c081d90aad006e19d80730b562c8437687068033028c5918a4d0e1e019424a82c70a360f7c41880070006191c3228b1f0c1e0ec4590803310da26440118b23163e293400c801b003a010417882e300a215ba011c04703d202b4074856500ba08e404a81fd03a60004015814f0402058c01140a3964629343878065092a0b1c590886d132203f405c80a300b6236424040a380ca0f7c5918b2110da29344c880fd01462c844c88831164615940fe898106c215e2051c0ad008d016e383847b005d008e0118430808f2c844c88b2310da2c7c003860f00ca101c023805b1646293418180b111720f342b2835e80b700840198b1f07620b1c0c9833d081e01340ec80a2808f2c84591886d163e0ec40018007058e146c1ef82d503a203bc04d88930dda0c6c062878f111a016c4874035808e00d2032c06507b233140868007000637546af83cb1dd63ca4076825300fe12f46cb827303be121c45384091d5a39c472e806e81930ab421140b9817203243228480821b01940198b2081db2c8407680650066336c06980031b2e357c1398dd5016d018e526886d0dea018a076c06500661c3c59286f510622c8c4368991149a01740318ec306ba3ab2031c3e706f228c436d86cb0ec611042518a5514ae018a032cf291dd6019412980d59cba2c846a6822b0006365c113823b1d86023c6ea82a10a7a03b472e8b21011e353411580031b2e089c11d8dd5054214f406a8e710f3503b61ae8eac81ab3b0c76b8ed90bda258c756837f0f660352032ceeb00ca12f403f40659642023c72e8064811f000c6cb8d4d0456089c66d80d3090e375445340659ce2) (q (ReplayFast.packedGroup 5 0x3cf40b24011800a2c7c4c888d10816193400d8005163e08344688991059a0f7c003860f014a0f240ff8b230022005c18d80550bd6086a00ac015164a0f7c002801d000e09b40028015164a12541ef899111a220c406386330c8e191458f840707620fdc28d82c7015a006c12d8377022e132c2d5803b06c20d7c0108089021e026c013853905b2076412e80c1016a038c1d1830a803b006400288d11322007458f864d0035007612d82a30b55006e2038003000e183c0028b23127224dc48f85610f221c14099800105fe02441e08104802b3bac0028e711cba001c591811102062b44047879b0f66000c6cb8d4d0456089c11d8cdb01ea121c27b84fd01ca027c25e84e5163e0bac0a985750dea0df430783a91e5201fc173808101ee0b7406c8531003200144688dd500162c7c4188dab000618cc32386c50e0a076409d81390029006624a88d116462bcc00d890f04ca0bfc48f825a802b331466d8d5f044602f4409400f998a0b2c3198575001719342404005801600140048af3163e000c590852103fe001c1368b230c1e0bac0508571075203cc3e5814d05a608b42b1809101f1002e0058d4d04be37540018d9700163534115822704763974150800f1d5a3ca46d58ec31dd6121c2cf88a70a7a0054256814506e60d74129807f097a16bc3d98e710f3500560058e5d1baa000c6cb8d4d0456089c11d82a1090e229c29e800f1d5a2c847948eeb086a0394129807f097a39c4068400985be0022005c8311dd60014579800f164a0054794800b04a601fc25e8b23003a0b8c1708a4d16423ab407d886d00321cc425183c1121e00b41d4401d803a3ab43878eeb000a2bcc0078b251e52002c129807f097a001c58f860f05d60ea400c843f020100767568eeb001e3ca4005825300fe12f400c823d0252028458f40199cba375438780031b2e00746af82731d8636ac00c80230b5e39c4243859f0191002e38780191baa002a011cd5f023900665918a4d001e2c9400e8b21132221b400c400b8006365c00e8d5f04e6002c45384870239002e72e80031b2e00746af800b05423b0c29e835d1d5900560018d97003a357c139800f164a00147618eeb03fe37546d58bcb15ce2bb43878831002a20540ef84870b3e13fc5908ead02d639c405b835d1cba1e6c21185af097a0ad403f401d80662c82007c005003639c40078b1f0a3600145798007164603a41ef849505d6014c13282cf00c21bb4171819d00b22c841b283c110da2644015817b05fd003e79e8b1f07620b1c0018d9719b613bc113800f1a9a03d4243823b000e183c28d800515e63b0c5918eeb00f62c847568ae715da) (ReplayFast.packedGroup 4 0x1c00280110c66331400e8647018e12541ef8ead0006365c66d84ef044e034c2438b1f0c2a0bac7388b2310da23441ff826d1cba3bac00681ff019614741068dd5114e02dc01885f3086a02340138861013e12f415a801f002a020c360840f039605b41e086850002010c36287050a7201d4012820f01750056001820d0a3a001458f80cb03fe19143238633018e12541ef800704da2c8c32f83ab1e521d940e882e7057a005c00a8229046208b40c081070dea1a9c0a980e908b202c421e870508721a1416d8258802b147458f80cb000607fc1ef8007000a2c8c07c821d02ba13d4012815301d21164382883c801b00447568cdb1b56008479480d30006365c6d5859f09de089c11d8e5d090e13dc7388eeb002a051422a853d0036039404f8253097a09ec59180cf0fda20c43228647000a0b9c00b800d1e7a054c37a8ad108b21c1409d80de801b1efc07b800c804b125458f861d085e08f411f8113020d007e46880071646000c0448247003e10b41e08024804f000c0ff8b2310da2644468800704da135413d80e700ae0e4c1e08089085a00964a382fe8047193c07c4021800618cc6628007163e185466d801d1d5a39c472e8dd50025007658f861519b60a641e5803d1a99006e3cd8dd50845005e3228647000a2c8c38c84590102))) (q (ReplayFast.packedGroup 3 0x2c7c30a8e7111a239745918eeb1d5a00045928153002212f400580271baa229c3cd87b3013e218413085f3001e0262005ceeb002212f40028b2300022c940a98ead19b6034c0038b1f0c2a39c44688e5d000636ac0888575020635340478013013e3754006800a802739c472e879b0f66078c0a280031b2e36ac2cf80ae8023004475680031b2e001466d84ef044e08ec72e80d3090e13dc58f8e710026009c6ea84fd114e0ebc072401380022c9475680031b2e001466d84ef044e08ec72e80d3090e13dc7388b231b5604442cf8103011e14f43cd80e51baa108a008ceeb09ca000403f400d8c6633140f580128003) (q (ReplayFast.packedGroup 2 0xc1ef801880072c8400288d1163e00045e58af3000e2c8c592800b000a2c840018b2310da26444688b1f00022bcc00381ff04da0bac004860f0a4206441d485710f960534079822d0045002e08882eb0012223430781910752076448782ed123e0bfa000cb210006365c0028cdb09de089c0698487000e) (ReplayFast.packedGroup 0 0xb231642012400280011642))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008006000088080004000000000000810049090000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008006000088080004000000000000810049090000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008006000088080004000000000000810049090000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 79, 84, 87, 90, 100, 107, 158, 175, 183, 187, 205, 206, 219, 234] 0x40008006000088080004000000000000810049090000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
