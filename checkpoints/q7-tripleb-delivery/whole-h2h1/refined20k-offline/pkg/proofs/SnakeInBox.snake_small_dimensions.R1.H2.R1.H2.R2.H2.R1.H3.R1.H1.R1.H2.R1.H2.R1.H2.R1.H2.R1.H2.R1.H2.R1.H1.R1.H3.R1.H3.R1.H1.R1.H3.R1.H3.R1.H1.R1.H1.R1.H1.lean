import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21a432849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x5702e)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdedb624c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc35867) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc758af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb155b2b4)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe9dcc252)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61b43584b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x120890)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1a22c448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb956b236)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf1ddc256)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102169) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x610a212422843084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11f88e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10d18f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb5563234)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1378be))) (.fork (.fork (leaf 0x105145) (leaf 0x1de39c678c7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdbdb035e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11d80a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234466891)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x6b056)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc3d802fe)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc29833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb836e)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1941a825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x107147) (leaf 0xb355f2bc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcb58f240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba354668c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1288a0)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436851) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12581a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbc5712e0)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf3de0258)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xc758730c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17a2ec568ab)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe2dbe37a)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b869) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11b806)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45588d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc838e)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x143856))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdcdb2362)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x104a07) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x85)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234466891)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x6704e)) (.fork (leaf 0x1622a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10813f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x101147) (leaf 0xb255d2b8)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xeadce252)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xca58d240)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe45c1380)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x108a0f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1161ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10615d) (leaf 0xd95ab248)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba56d236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c828)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 11 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235462855)) (.fork (leaf 0xde1b43582b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x1762bc568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc6d8623e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc5382f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11518f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd5da4246)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea39452865)) (.fork (leaf 0x106a0b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb6565234)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe75c738c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c72869)) (.fork (leaf 0x102a03) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbf57723a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238460881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x2022043f871) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc4d82302)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61ec39833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde19c17827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123896)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x121812)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3946a8c5)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5250)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c434851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2fc5788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f195) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xdb5af24a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x101153) (leaf 0xc8589310)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf37c)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x124898)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e43b839) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8569236)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf0dda256)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122894)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x138840))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee3cc738e3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1298a2)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f43d85d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233464851)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5b036)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdf5b724c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc39837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xea5cd252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec5a8b3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c124e)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x142854))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xb9d6c236)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf25dd256)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x104151) (leaf 0xc658523e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c578a7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12789e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x11018f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea39462865)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5d64234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be35c63897)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe75c7250)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b124a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023c460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234466851)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x73066)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc4581300)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc56831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123816)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11a804)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668c5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436831) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023c4778b1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61b43582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11620c05803)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc7d8830e)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac568ab)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe35bf24e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x102159) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43b859) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb7d68236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x122814)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1942a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738e3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x129822)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61dc39833) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f43d86d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7)) (.fork (leaf 0x1131a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf85e925a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c234466851)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x6a054)) (.fork (leaf 0x1722a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec39863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdfdb824c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd259d338)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc39867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x104147) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61bc3584b) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x128820)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023fc778df)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c8a8)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758723e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1622bc568ab)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c45788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ca31452865)) (.fork (leaf 0x10a177) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149862))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x12b826)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d432855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10317b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x12622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd45a1246)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb4d62234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1101f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0x103145) (leaf 0x1be35c678c7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe65c5388)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x115195) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10815f) (leaf 0xdbdb024a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1ac2582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10c153) (leaf 0x120810)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac578ab)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe3dc024e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e434859) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb8d6a236)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10ea1b)) (.fork (leaf 0x1161a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe95cb252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc29833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12689c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5602c)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf95eb25a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15022a1c87310da2862295c52b1046150642483788a7f280c265853d812a088a29ac11702320dda297c9b7141114b604a8a0313762822295ca07103e0b6c4114529862e0c541b9452786d62192292ce7f1d1d123e2478cd68a47123c66a4521891e334a28fc48f19a114762478cce851b0a345f8451b851a2fba28cc28d17d9145e1468bea8a2b0a345f4416582ca2f8a289c16517c114460b28bde8a1f05945ee450d82ca2f6a216c42d178d14262168bc48a0f10b45e14505885a2f02281c42d177d13fe0058bb689fb12445b244fb89222d8a27bc49116c113ce2488b5e89c70a2c5a1446d88da2cca270c46d166111de23b8b24895311dc5914457962a12a422b8b0689bf12a458144dd93fa1e82160c9fb058102664fd8098807727dc01d44db99d633b426cc79f1411123e6658001199911ae37e86ff0e021c0c1bc880510122862234c1a3140105a64fd816302d11176500844f80aa2812224c08300f5110645e88bf06e910b65dd83b7177905965eb8bd902c728040b18165140617dc505428d97ca0ff45f3410397522e9c5228b7e81eb03d45c9400b80162e8c5c9828d0016119c2488ba302062d545b28b77001612441458ba302062e945c58b8d16fe2dcc5b184d916a50a365b48a4316d5040e5c98b4b14722d32005c4db020612445b3846716b2123c5a4846d16720a342208449089e1174216800b1d1a3a2c564400b80162b5a216c42d15c911762348aee889f117457e4449889e2c32220c44116390a362358b2a82071244233828b08da11dc5bd8b7d16d22dac5b28b5516ae2d2c5a28b33164a040c22b8449160a2c1c5808af5051a2bca081cb1502062c3a26dc49108ce0a2c5c78b9116fe12e45bb8b6516ae13665a18b3b146a2cf225ccb7f16d228fc5b544a989522bc41bd8af28953112457a449196b60f1c5ae44678516123c5a3428b892212a4233845708922c5c58c8b11160a2c1c5808af505162bca254c477164d12462368b34891f123c23b846b1651123e2368b3688ef2c7c0018b2088db2cb41d68b2e88d711042338b1a8883113c2208b0a889f11742278afa88bb11a422e8aec88d311a42358e8b1d122b1a235c00b15a911a62168ae288cf110422b8b088883113c2208af8889f11742278aea88bb11742338e891d0e2b12233c00b15a511762168ae088af11042248af68883113c2208ae8889f113c22b8e871d0a2b0a22bc00b15a1113e2168ade889311045738449089e3a0c7408abe889f002c5664449885a2b6a220c44108923a147418ac08893002c567444195ba10b64fd8ad8801727dc5654009801229e40054427801229dc0054425801229d40054415801229cc00543ff801229ac00540078012297c0054005800a28a400343fd800a289c00343c7800a28940034003800a288c00340018002288400143b78002287c00143ad80022874001437b8002286c001437993fa27e450a437793f627dc509437593f227f4508437393ee27ec507436f801627d4004436d801627c4004433993d2002a193c9e300150c864ed800a8603276400542f193ae002a177c96900150bb64b3800a85d7226400542e38f6a001a16ec7b3000d0b6e3d7800685b31eb400342d78f52001a16ac7a7000d0b4e3b8800285a31dbc00142cf8c1a001a166c609000d0b2e30380068587181400342bf8c02001a15ac5ff000d0a8e2e18002853b1704001429b8b7e000a14cc58d000d0a5e2c28006852b158400342938abe001a147c55d000d0a3629480028517149c0014289800e14940024283800e148c002426f800e14740024263800e146c002425780061464000424f8006145c000423b8006145400042398006144c000422d80061444000422b8006143c000421d8a12002210dc5070011085628280088427140c004420b89fe0022104c4fb0011081e271800884071384004420189be00220f8c4dd001107be26d800883db136400441d788da00220e6c46b001106862348008833f119c004418b86f600220bfc379001105f61bb800882f70dd4004417986e600220bbc2dd000905d616d800482e70b64002417185ae00120b7c2d5000905b6169800482cf0b440024153859e00120a8c2cd000905061658004827f0a74000413d8536000209dc299000104e614b8000826f0a54000413585260002098c28f001104be146800882570a2c004412982fe0012092c17d000903ee0bd800481df05e400240db82ee001206ac175000903460b98004819b05c400240c582de001205ac16d000902ce0a08000816304fc00040af827a0002056c139000102ae09b8000815302d400240a781660012052c0b10009028e0578004813702b400240798156001203bc0a9000901d6053800480e70294002407181460012036c079000101ae03b800080d301d4000406780e60002032c0710001018e036800480c301ac002405f80d2001202ec0670009016e032800480b3018c002405180c2001201ac05f000900ce02e80048063016c002402f806a0002016c033000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1be001806e85230edc2e34225844a280a113c2271405001e0038290845308a450142f585ea2812324c64913fd190e32189fe8c97192c4ff46458c8a27fa372c42713c90bf617e8a0485e70bcc50246e390762822370c83514111b7e4c18a0c8dbb00244f546d592fa28322b2c985141915464c08a0c8a7725fc5064497892e2832285c5511411141e1d6856487f3002428543f587ea0fe450b44f78a7627fa23bc50708ee2ec45d4811f174d11de36e84f70daa11dc5c28b6d09e614c433d84e10952015c26f8aff14562c0236ec4f716fe2e0c23b86d596d202fc5b546d3838209d413046d19942198c64f46cf9b1e184c6c846c585be0b841b946c3941a26e435f86708d7328040c2815b08d11ade0d981a48d6b09e4026810a8d570e241b946a5801213bc28546a380c20dda02bc057162512be2578e528d3b12bc72844f789ee2e7233dc67b167d14c62988b4e83ff07ec52481fe888f11642238a168d3338b44a68e2e8d2731d43828c768d23363c4258d908c2f078430b868f8b760432346c87910c11a2e3e8893713fd1a2665881e1195d1a1e6418c8518ea31dc6348a5d18c11a163788a028c6b039451d80e28c4b1cfc398461d82c20f922dbc0ad015611a227fc36110c106ae0d58a0089f70784500845b00aa11a2271c15d140112e64c9898d1431124642388431431119e29987c884ff1874312837483c309fc50041df83c2077c1b9442d8b6e28321f0c14d0ca10d462e889fe85f30d444258a06851b0be4502428b8c6618d41ba416587c2282a07ac3ed0b0903c650185e90dfe1bd2063cd3d061e34fa005c6850d0e0a340b2846d17aa10b427d84e300160a2c2338491176e2e9c5dc8b69097203c45b48ba7018e2cea078cb4316ae03d45b48ba701e22d2a07acb6516a62d8c5bc8b8b01ea2e7a271c4e316e613fc0818b8689f713fc08184fb17162e840058bb88d0f18dc5ff468598023042284c63717f911b6284868509ee2e8423684fb17191a165da84f717362e4c5d98ba9148e2e9a27bc46d17122e1c25c847788ae2dba236c45709c62dd222bc4f70d0a1a1c236847700ae115a343c67b16811a162988b5080af2c3c02b8b108d0732f40038cbe8d0333e40028cfa8cff370430b8dbe8b43388c4978e24895f168472784af1c9916862d08a0c8cfb39bc2138e7089fb39dc0048e7889f7138c5bc84fd0a62119c5aa44e389f619f433d84e28cfb14c45a9467b9676023c59e463797e618dc5fa44db940a33b467584db057a282a111c223140519e61be8562849331d41248c768a632d2c04b8b4c834f06f41bb41a390f214c43e440c59402068c06281a6880738142018e068cef225c3d1467582c6025c37782228ce70a541bc467192fa2832337c07100ea07e2336c0a9014607e224dc49b141919ae50689b7116225f2334c8a911560dd2323c64713fd199e02782f28ccb070c0e283728cc71d244ff44b5896a08d40fd46618b6a09b4074405780ae2802061c3ef07e20dda060c0c101860dca1cdc39d07360dca32fc803101a0de232ec81f140d196e11882288cb3088c11380cd0caf08cc1bb46559c0a23d47034653924a244a328c1f9146207f2327c3e7149a0f82318c11506f2001429a462f9ac6204c6b2462d8d3a1a6450c462b8d361a8450c4629940228142e284550b5a0bcc0d18151018a0dda313c9b71376282c2b08a028b43393472785a11336281a30cc7590d7e1cd230bc88d141118563a287308c27216442983788c1f22f4489460d949606a2305c8391411182645a88b306e90bde17b8a048c0f30b4620460598ea08dc63b4603904e281a300c83f150620f2204c409142d17fe50081ad149a153a2fec277022917ee30d85f98ba2171a2fbca0b136e152447345f59c6e105471c45f39432109450b45f1870a127a2f6c279022917ae1bc8781104d179e504888b0aa1178651b810e8bbf357c6ba43ff9b960ffc6e645c39cb2170a2eec277021d176e534849c8b9b1bec50145cb870a125a164c46505911716502845505ed167e2cf8e628b87167c7304345868a281a2e0c425143116fe4d989a9143116061bf85808b6f127c52b8494858727fc32382c30c8916ce2eb83788b5f281422a82f88b032834265858082d711940b54587940206b42a785ad08c62934505892d0b0d0d161a18a61068916b650084550a9d168e70283f31c0d168672684bd1c9d167e72e84251cbd16762258a0a8b231b2436383748b1b280c504855f13760b5c37b82bf06f1162e14c83788b131b143618374843f058c10f856e8b0f22c448d41ad835a2802160c2c109b31364505456f8ade280a2c2c3bd14c20efa2c0ca0d038e16022c1c6210e6d14ae2958a068b0312b424e457f94061afc4dc86f08afb281417d8a6305ed0bee17d8a048af71afc50644e5884a139204bc097140615ec504456f8d7e157a2b5c9ff0e8a18842b5456d8932283204cca03141215ec04c456b93fe14e449686448ac70ee41e080ef07de0dda2b0ca0102c2113423442d7906a0b5c41d455f940626ec378455d82c20f722adca0d0d6e15664cc897e8aaf1a4c34c85408aab0edc2e7861d0b8d154e50487971069154641e8ab31075153e0d38a008a9b264c49c89e48a97023413280e88a9322e445d83748a8f26dc50645459106222450c44cd899a272c5014541908a) (ReplayFast.packedGroup 6 0x146a402c3eb142d1ffe38083788ffb314c63447fb8d3e190a3fcc537125a1fde3e58aa90f991fd638085730ded1fce29b87cb052a191a2f5c78505271f2414987d08a57281c29585410ad217aa3f8c4b1092d1fbe221843a8fdb089452582268fd717a437c47e98e5e2a6439a47e78c3e186c1ba4399918228341cc88b714151f8e0ae86e68acf281c2b389a50fc51f9630d85f88fc7281c3c2865c8fc3228c45283748fbf1df438247dd8e7e188439c47db8b9a2a5437b44bd897a12ac2a847d980b6017c07547d786e619940a146ab831227fc31186148c1b2804306854e870f0e1c35547d5941626e450147d3940e12c4042833e83b707740ed83728f7f283425681d3092d1ef6152829e8f770e5c1ca83728f73023419f464f8c9e282a3dbc18d006d1ed61b08881140d1ece0468a068e9b22b445783748cbb281c438865c8a9b21dc213874d0a991dc60768a3301cd1d9e0af83dc8ecb022407445319c1214c23b1cde51bf51d866f28df68a3f376c6db851e8ebf364c6d2475d9ad236123abcd691afd1d566a18d568ea7345c69646839a2e34ca340c6830d011d3e63d8c8e8e4731ec64a45038a06319238fcc4f18c919f66278c6a89f313e462044d589aa307a31bcc07183d17ee26a8c188a3b301c60c450f8a1e1d9c6ca450f89c21d946c044e189c21d8c6b544e189b61d846ac44db89b61d7c6a244db89b61d7469744db89b61384287851d19c1136e26d8d1889c317d42708757194d17d62d087551921168628a875318f91456281874f18cd140e281872318a1140e27c871f188513e627a8637185d13d626a8515183511261d680130a52112226ac50d0a063022232c189031e18944ff4371876e22bc36385fa843f025c0f0821e850f1d34213887f1272268c4f240a1850e028204fc371013d00fe232803e85631354158431389f20c4a163c4f9058d104627a841086b713d41ad42ad89ea0ab201ec4f50079115e22b87708953115c5cb84a90cfa2eba286c4570a1a17d45cc44af8b4212ba3b6c5a10ed91da63b4876c8f63380c70a47af9c0238523d6ce031c251eae7008e128f5337846f847a79bc237ba3d2cdaf0a451e8e6c68da08f43362c6d0479f9b1a367a3cecd8b1b3d1e6e6af8d768f2b35846bb47939a72353a3c8cd3b1aa11e3628c8d228d131a24692448f9936123a3c4cc9d091d1e0e6398c868ef331c4643477798e632223b9cc4918b5002e0058c388ee32e5c28644578ee2115c5b8477196da2e1227ece6709f9146e73284fc8a27399c73545099cca39aa236c46d1845137e2368c20801711b40058c2488ef137c605446d8ee2142428d851308ee11b45e9477189be303a3b7c4df181913f673484fc8b3f396c2cf44af9c9612ba3b6ce49095d1a76723869c8ed7391434e45a19c4216823b4ce1f0b4119ee70e867a8cff386c33d45319c3214c2291cdbd0a4514866dd852087ff36e41ff867f1b890ffe1ff8dd08ecf35f43b2cd670ec735543b0cd410ebf34ac3aec4db1a29146667385188d1333a428c451799ca145a288cce30a211a0666f850e89b71474344868119ba136c67746818d0233f2344cd071a11123e656848e8a0b32ac28244f3995213ca341cca509c114763ab851d0d06328c3448cb28d071a0c6604757991a1d5663c875398c61d3e6268723987e1c7e6158637982e14562818c048a1b2eb425445038cfa18dc28a850d179a2eac28146378c6e2fda33ecb950beb2db45c040579602015a292caff00ad13f629284fd0cfa39d227ec4fd1cf9149629285f50cfa39ca2fac4fd1cf516862fa8e350b4238aa2fac5f51c7d19ee33d8e330b4238a233dc5f51c7914c62988e310b42389a298c5f51c75148e291867f1b91148e1ff8dd48a43148433f8dc68a430ffc6e9451f8a3e19fc6e1451f87fe373a28cc5190a3e136c67b451f8d02341228ccd071a21145e28b851909b633d228cc6811a05145e6838d0e8a23144428b84db19e5145e3408d008a23341c686450f8a1e144426d8cf08a231a0467f450f9a0e342a247c48f0a1e1a2465d450f8d063322282c5230a0a1a2465c45058d06331a279c52109e61a2465b44f38d063312270c51f09c21a2465a44e18d06330a26fc4df0a3211dc5e8851089bf18dc5fd44a98952145c2878505179d12a631b8bf880af13cc298867b09c212a426f805686d70dac50246318af2025c2b986308e3312b425f89808cb319645014143876e06140ad814280f70eb4040807a8e2f0eb405c809500f517c650684ab0be117e61db85f88cb7280c0aa865a8e2b0edc0c1815d02851c464db8a0b137626f42ae8a028e1b248c49e891685030784140470980be00d408a449f90c22a2c4344499941a127c52d84988bc3178408942d785ae282205bc3c7016d127624e8a0c892b12545064707893e28321eec3dd14151be637c8a028deb1bd450146f78dee280a379c6f31405193632689fe867f0cfc503470580021dca37dc8e514151bc64738a0a8ddf10944ee4501884e14022c7c3c70b1d1bb64128a068dd720f450446e9907e282214fc001053d1b9e1db8142867b0cf450343418682281a1a1c343140d0d1e1a38a068c230ff430845c7875a01ea01bc37b006d06a60d48a0087bf0f7c50543e787ce282a1f2c3e514150f8e1f18a0a83030ff40c0446f882a11ba0d2c1a51401))) (q (ReplayFast.packedGroup 6 0x25423a4c6e7028a1d244cb8941081d1d263a481e11402011c23447498e920dda4b6c96d0e9a25c43ef496d941205240fc81f707720efc103812f066605bc09483770a6a25b40758031021e04540bc8097100a282c4db85528ecf16a41db85a706ea28244bd86bf14061d9c3ef87050f0e1e660a483b88ecf1e5c3cc8767141525c63cb87991416138c1ee496b8f320f723a4c16f02ee0f02312c6210e921acc312474992d61d240a481f692d728040c2896b02921b9a4b6c36b140a012417b818b0616285a4b5c0ab0c421cc435f8a03028628024b4c26d03ed259e495853492c724b43e442c5811a13c427384ed08ea121c246848b0836106420982c502921b9a4afc05b006206a24aec18b0342285a1e7c1e104f223b43f442c581560f3c4ff894f12a202ac5048411087a255c1dd8959002e0b1443443cf83f207dc10380cd025e0f3c2cd85ab0b4a10f450b8929141205e40be834b01d60ddc0188113043e043a1e7c95d0342217c1b58a0505ee253402483ce92bb285c0c5817906960ddc502804905ed256e3cb879907cd256643d8871067d255e3c383330d660edc500815d1416255c50081e1008e153c031895310be0dac17b49578fd216a42d3895586ea15243cb870492a7166c2d587d892a302ac1bb8a0902de05dc20883ba929f053c50047d58b3616ac08c80ec8f1f02ac0a1815d0fa9104605589970d66057c4c388a11416138a207ca0103c2282c27188f903560f7401a83cf82a60dda1adc78f0c150d6613c8468858b28145048201003a006c001836b00920bcc17b83cf05820c1c50582c506b610441ac840f11fa184a4a6ca05051a28bc17e415f937626dc0af494b914225264db898682bf282c0af8a02928b054c0bb83c111420f9a4a1c10f00e6042a4a0c9b7130d24fe3e8829305ba0de249dc9b90da924c621e87ee925707dc06d81fa9253046c08e8a16923f27fc2ec89270c89172e50684ab0b95245e052807903e90d861b08868857b0af4502490f91921432419c4b1067d20b643d836b10d1201e1fe837889bf203426f46998d32201a3d2c82d0f49147e419882d0a3d14c634c853087ff20b41ff476f901a1dba340c8270d01144641385108b43203402b85a11929145e41385168f1b209c3c64477901a11da26ac057101a1352236c80d08d9138602b8827101a13846bf4503901a015c2814515901a015c28a44db80ae203441384db1aad17ee02b880d0bf517d640680570be9243602b880d0b42323a27ac80d00ae13d2286c80d00ae1432081c80d00ae040a3b9c00b0ee51da634c8768895f1a64257476d8d321db233dc6990cf519fe34c867e8f5320cc3d447a790661e9a290c82d0a41148e4168db10a45242e4198ddc8b3320cc6ef45978b2e16641ba47878f0e0aa45034909942e201421e83be82bf057c37341878306061c1b9490790622822482ca0b1207058411441918322064c1b949018c0a320a47fc4391c2d23e6226815d08d123de0b78376835b069452881ac91eb31d41238c7691e71afc2c148f1940e023425d833c91df283435f89bb0da923b635f8a0291d715cc30545bd975216f45d346198d7e18643ac8a990e5d1d2e3a5864489f3015c40684f9182923a6438886081cf039c51880ea91cf34a46a688e59a62344c68d469b984e1a6c4ff48e3906620b46f18d291a3a34c46a68d5d1ae2361c6cd8dab0a42377c6f587b11bce37741ff8da71b2e360c6b68d5b1a92344c3a947b18d3237fc44687b10eda19fc46ec59f0ed6170c46e48e1895a073c32848db8de62a8434244578eb21af422b400b901a300446d800a9067375c1cc8dd8901b2f240a68bca8d331a64505880d1401209e4138833140d237673684fc91b711dc23648d5889610ea468c65f0af9233622583dc85ab0b5416e86ea808b011401c803688bf117c22689148f170d741af8a168eeb1dd43c5870491932ea408f8ba6918b0fc41f780c30a6a00e43b848c186ea18242f7855481af037c06b833e8feb1fd450148b7914e261a44ec9bb13961c1a44dca0d13761542021c039008600da44cc2a511290b663e582d90f91225e50080531402116c0b0818708d1225615c829e91270b7416a860a8947128c25047eb8fd61f42448c30506ed223e21e8a16911b383c70885a31be637e2443cdf91c15221661381bd1851220663a870f18ed15d661984a9982a147222bc5750d09040e22b81030951149627b853901c9137e60a84df186e3074600847680af149427b805690fb346c6984873984e1a5c614405981d2016407248259412209450141659416059453183e490db27fc2ea86970c95219e6f38df890c71c4c1bc42ab940e1e1c4fb82aa90b7021c11e81fe90a7312c629484d84fe206a41ec8bd1079212e63a871318ed0afe37b82bf0d0920fe4968912907b1dec382483b812602da41cc9ff106f14dc49d87f6906b011c0d2483399b20aa466d4831936e1344505482d9b661ed46da482799b21e1c66d48258ae61b8c14c86f6900b0fb440242978dd20a5c370481b8b920a4237ec6fd10351fae53e87ce8267280c37f87ea825b2ea45d3812d02660dda411c29106e920860dd846e903f09dc085481b8e06286240ccd871b3501f603e85c685770aec14f428f8c8a0a3c325481385f20dda406ce2d08be38ba403c7690cfe167c3b585090b86) (q (ReplayFast.packedGroup 6 0x38e0fd80a510f2038c07480270a5221c4503448586a62572223c0210032195c04980b6850b1af435d8374844f02a403b822680e70294039822783f6198c1134251859e0de2125c021003e006432b883a847b363c1ab8d9082432ea40908ba683fb01e44ed403f88e612240108019007e195c328403f93fe1884501823d06d600fc24484730cde0a1403c809b03fa0a04128824b0222222c50442858912280c11e836b007e11cc33781f703f202941408251049604444458a088503198c109423d807e217a109c733154e1cc201fc473091219442398489013607dc132848908e6029433785a50b5600fc1b58111022628b4500403f88e6122433780a50b4a16ac109809b047a08cc2cd801910d221ec07584f7007e1224239809b03ee082c11e866f014a16942d58213048a169c2d4859b16fe312c47a866d0466280c62f86d10cc621a443d80eb09ee121423c8c3b13ce27ac6d18d8f19162da45c9810309be311c62b8c6d180227fc5d3847709aa15d46228c530d0e325c282851718d231fc64984f30a22348427c871f0e9e1a0468e8d371a261a0c6a687730ef2123c34487911aa635743ca8d491ab635cc3cf87a50c4239542458e431af227946c387551b3635bc6d58d830a42365c2cc8da70f520ffc4858ded140a28bc504811503c21cdc35d845705021e5c5058447100a256a140cd8f139a18bc3ab875f0a3e1ec470b8281101e27b44f74281867a1e1c38286090cd22424505403f8222044c0128a2d05020a1401f803a93e334f44f18d3e93df24243828609141527b6334877f0e0927ae2448473046602943378213047a00644f58367140927ae0888113004a28b41408285007e00ea109c215042604424f4cd3f1a7a0c2450249e78b3616ac68986d1191623d46258b69174e30045bf85a5172613e438f874f0d021d4c694430d940a34a43a98d491ab635b46c18d971b4e0ffc4858ded0f62147c3af87570eaa34f469f8309061a285a4f2cd3d1a7e05ec50b89e3861a28124f0c75f0a3d1ec66f487b0844f1ccc39881e1154e089a4efc0550219277602a8a0093b702940fc49359402062449a49d98b52169c30448b58c6622d448849d794160fc40ac816493ab05cc1bb49d39406317c34989d198d231fa3a5c9ff0a721d2a487cb7f121d273e2208704907714d441d46578462195a4e6ca090dd21bac04b8a83016e08cc50149c187ba059c1f245078aee141a271c4e309f526f625d82a70cf10fd608d811d07ea14d24dcc5a51365223e21f888e8d0f32143438c5f18d126d643888609367222c42f4881838212d226cc36b10bd1026440884b06f1100e7028e070806102215ec2bd09b126b620d84130a9d162e15f86f70b16182a4a4c54912911ece43887b29357017403080e2935302e405d8372858b0fcc2058a0b06ee23ec16249a79b36383c6d58dfd0a42267e2cc8dea926b115423447438e8624d4372499b90e21ecc4c0459d941611341ee4487941611341f241458b3a05240a289fe88af16a42d3837482b7281c1538346828b25ec4bb814509e211d4243848d09160edc50087e3141622e422b83750fce16a439888e90f66056a32ec08d011e197222bca01030a1b9c0b181431406169c22b885f0fd207844cd80970a0e023c4c0886093370dac5028055131f042c51d810c9313025c37047e3830a1f8a4c0c87b10e20d0a3bac5a90ee925e60db88048b3b11f41db89790b52169c1ba8487140a28244c0859d0f2e282c2714981891611d40a283b712f216a42d3837513021c124c2c6bf130726ec4c3459d9412232c3cb859c930316a41db85a706ea1e1c3bd8347940e0d1c519834092ff1e5c5044979828a11d42458979011a23a4207834292f323a45034775847208ac3ba497180aa1712207c87b10c105162078145140e21c4430474994021d244b5ca051402012c22a82f700c616b24a8c0490bc125160b789448feb01241bb47758e7e1f9c39846258d6626644c344118d7e26e44c3440f828a281c1db85a90b4e0dd420785490ef61c143cb8a08881f121c2468a0b09c60524373818514010b160018378828b051416242c98f2e1c12162ca0108aa2812154c4551409057e4cb8986828b0b1404684f109ce13b423a848708fa12342458625086605120adc73f029225a20a2c9ff055228244ff81450d660524373815f12a2104400183b906661d9c08c815b0b5616a42d3895301d600c41db83751402153c306815d03c21fd450581330a921dd20adc119003a1acc00b80130fd2217c5028a0103c2138c1b5804902b6161c30b806301320bd4164809c8553052450481450dce07e40fb815f0cc60aa435f8a0302862802154c1631412103c2d485a70551103e3f4873110c228140f0840f0c3e280443d887100aa1ae4154833f140615dc0b786f506ee1c4c38780030c260d6c1bc4941915a1f7a465c79712d508965018229146e0892154c3b706ea058c2718971141617dc2a489410e0a232c15483b88eeb1dd41bc42c985920b024b6c05b0fa9253e50081a9145a06aa0a2c94f028a1b9a4abc0cd03f1189631289fe8ecf166c43c88608e93015431446258c4a1d9c3a4873f029225a23a4c6250b520edc2d383750b3616942d5862114121cdc0f0896d0c4a16a42d38a090e92061450047498c421cdc2208749015610444a783b912ae) (ReplayFast.packedGroup 6 0x167a2e1ca550b8529de6a98d5a94eb24046234a7392023112535cd531ab929a625f84ad0a75296602080368e0f28343838a59092d1ffe37f87fe80d724046a98a411a5201aa46eca550eda2372533c60518bd298e6408c4b0e3d2986493862112251c8e39184f294bf05c419e4a5d829228a23eec925114e244a2ffc17702520dda02fc7590d4e1f72019c03300be17fa52dc0a700c2275252bc7850c05268e4d18a0c94ab282452a8a0b1caa271c72b4a559caa134472b4a5398de1a1a26ec2bd05a613724b8c97114092926123824306ed240661d81c918791b065018c6118da24020e4c6c10392280a401cd3d100634fa1dec3c114920ef2526c05f06ed292e4cf8dfc948f1d3c3404a4594822e4c46484f49477166c51d4a438e0a0dd2487c14902851436520850d121d29065b480bf16d528fe4858d34947b1abc35883748b7b017417a450d8a1a040c2de8b928c07281c438860294771d143994a3986ee0a9c2b14a3789e631fc649478981f60dda279c9f509e51a064fa86808a0b27d428244db93ea1e22247c9f5091d01ae4fa84da80cb01940358222946b17bc0b1859d140115662ac8a0c9467015440f4a2f82960fc41df485399061a1c3498852945714dc3fb4a29897607da513cc270d3e30a2128c28f04a2192a512c87110d10b167028e0711fa0b12511cd3d1a7e031c4484a21932a252a50fc8610d8e115a326c64d14fa192a50ec73d0e8e286250dca0f07c128560028378942703bc1e0424b810e092a466c8cd1415284650581610b39283e11a822f142d22d6049879e827f0c54503887110d20dac474813f140a04ec09e800114020154179846308aa22d422b4589940608c40ac822485fb281417e8a2f051904fe09f813b0b12280c50289f71401162618a8a070b1223a24fecd3d0cbe34fa4fcca0508b625ce02a82f28b1316a40008a09137625cc2c48987117e115a4b9c315140e04ec09e897313f227fc438892d10d22474502836b08c60bcc02a8a0093f717bc14849f98c4227fa4fbca0b08b615724d7ca03135e1c0e38186f493eb32841368c9e88db11b460a8c1c858b38141628e0688c7118c50248238e9a208a097c1f7025e07e24f9ca5503e927be438887b130205bc19f455d9416132c2ae47f1941a14a43f849ed93521122045c3770cae022c4f5c07901461d7c05b491b92362a6c488432b83be0cac37349e79b0e37f46cd8795133d27963bd8704859f365c6cc86911af61d5a166c2cf059a192a4efc08d03ed272e445885e8f5331d41218c768f0724ac1bb47778f061ddc63a8c7718da318452e8c5e8f4f09940e782608e2b02fc398459982921c52291c5230b31144629187a689e713cc288446d88da30da2ccc5990f5114662cc8dec87ff0ffc6c98da88a2f145c41385191a4925ae28b8d209217145c68f43ff87fe242a290cdad0a41118e2318a0089a328244e584d1140518a64b586288da300543684905849e27b247cc119135203aa0e8ca0d03a224ea3dcca0709761ee21e7c277079d1e3e057878e906326ec50189b7106224123f1c18511f10e061c088988c3b282c265861c8893003422447a585be1e92052c25701490b1620682c487270e4c3f141ad835a280243ac6af0b9e186c148469b8d3630a231bc76f0c6d165643a859510c9236e46d8a0293b726dc2b249cd84ee277a4d1c9990aa1238e4dd855091831acc29d483b941a13c424b46018c0228223d2c39111291e566d585208ab7283445f855a8dcb014c01b46d18f762252356c92d0a721f222e9c5d3052115d64d186e4861b27141868a0a89cb0eec1e0814d125e191226fc1cf08e512664cc838c88e709940fd438d8d5a260a1c5c0a506e90cae1c5838d06e50c364e589bb09320dfc506421594020154231854f037e06e450b40a5847608b435488c0807f01cc2cd88f5091230ec625877300e62a2c5c980bf16d2040c26f8c4718ae1e0c3b784791402177442e836b1a2608f4090803f029a008400f86d11aa639546d1848b1c8611cc5bf80870a6a1354407807700ea01a46bc875f0126082c132826d04d2317c4ff8c01191631b427c85750b4e16a42478a051a52320c0a4871f188a1e3402a8c970e9e314c08785050d0231a40f082150a2e1d4c63f8d1f192634d427987910a22346c4738d311aba35243ca8d5b0f3a35cc3d28d871b3636ac29085990f520c3419589ff014a24b431089cc865720ec3be877b1aca238a186cda31aa6239c6ae8d291a261d4c68d8d311a92356c6b98d871b3636ac2908599029211e472a848b1c8611cc4ed8d131caa0eac49b84e50f9213dc07580a5061a358c1958d6493b7276c6b18d650656039c27b892d0f91276e47180a5125a24224e6c4f70c89242627b87c8814b281470b84550d8a10dc01b80a505e520ee14287e70e6d203e0888a2d02251fb63d287a68cab195450547b193d227c450b407380e627fa11ec23d14121a44503479f822228bc08a475f80e201d40fd46899b2e198e4858da707fd196601080190e661cc40f08aa70cb2024c501462f8e8a084a2eec0210032280c32b80930fd916ae4388860888f309c0df8c28844f01542ee40e38fda280a051c0a3015207ea052c13b06e501e603c80a503f501ce430803f02921224239887b010e038c310808708f211cc2448253044e01cc14084471405)))) (q (q (ReplayFast.packedGroup 6 0x18fc1b58a768c7f21c43c3897105e60af447589e508ae17bc4fd881b0c8218fc579493f941624fc1b58a76927f0bcc59682bd078e045c40780970c160afc496893e965b12b422a8b2310e201543c382f3057a23ac42283fd145e234449787d0908b282429a8377101e000c04b858b108a182a3e7c8e90fae115458e8b2300aa2cb41fe87ce965b02fc29a810f06d629da3e7c05508aa1f3c1b58a768f9f28244dd88710f0e263c4b882f3012e0af4475860b0cbe150429b87ce964b169c2d48a09095a26ec35f8055038e2c941188155029619444cc8949034a049430e4b25817e015429a8b250bc21e7c4fb836b012e2cae15e86e085ff05040b682fe8faf21c447480bf163a015422a8a0304f222d4595813705c221a41b5898f021e2ca404a853502961f5a595c455163a0154501827911d22c8c0e385a70b5202fc2568b2b0996241c50585490c4a2c5c5924b2b940609e40e380550cb614d42f0836b14ed22d608b88b4964b02fc29a83770bc21e7c001836b012e2c942a98456964f2c9c5054b29828205b417a44998a9212641f089fa964f055c1f8816495e31afc3a68af0962f08c458b4b2590e228242d385a90a9226dc2a9850b143e15042f2c5e510352c8e0a0816d05f92c8609a8372963f259c0874b1d8b4a2aca58dc18506e52c6629c892d0f912c5e0a58650962b13042638a8e8f4f062413b87a6957b06c40db83769513154455e853a8e2b1cc4544873684bf097c38a4b138b361cc2588cc7f0a092c3e3878a151491164e081850d1726164c5bf47db8fb6280a586c0a306ed2c2e5bf8a449613352c3cd4b07948e1a4c37645038dda140c3498a46960b1e143e448c391861f22581c0050ffd2c0651183c713f921062bb884090b715e437145139446216c3d844fd8a2613f2295c4bf0a5521ae2d2886a95ff14d408a4afd812e203a57dc54908212be60e486b309292b066cb8520950725ac69a4717958227f20eec1dd0e2d173654185cc8fc31f843ef837495ef0ff432f4af5932a2b8a579c65f0f8d1dfe68e8d1314d5146e2d485a708ae1f843bf82c88a13142428d4af1932a260a4e9c9d315252bbe537849695db040c28e4aeb9a9629d2574cd790ead143e5c9850f16fd2b9e258808d03f529e62608a7895cb344c5354ae3914210424d3cc4b18a619f44d34a81903a358a535c6830e8234a43a949ed876e115a376cc4b0a2a291c53386808a7f077429f460390e2180c54086ec939f2124375453f940609e429f48b7937622da195c01700260caa2ccc013002a27b228bc239049e273a1c1c3830396166226dc4db0a2d123e24785168f1b136c3c6459f891e1e32289c59f0a2514262cf85088f3729ac3cd4acd94d635ca53aca6b1ae111b62368a748a0b32642824a73986629ca548cacd141929f653e8a0c920b28141b5805505ed1b4611c89048023004436849bd804200744de478f914a2a42058c0b10f1d1f8e3f18a0095c31aec45285ef0fc917fe05485fe95bf10142038534959718245654add82ce14d2547c929151e285a4a8c11912a12b6e0ea808103ed2b66040871695af02044b44ad5895a125a14fc2b3053d243629a810e80ff024403f4681921a1a02206c40d1c092b4e111807504512b4663f8722959f35e46c146998b2228822d0cd790d3113ce2d084f2959b12ac29487068d53280c2f786a90de921ae445886a86b727143ff854106b52b2e52a83749593181c33e4a7790e221a23a0cd4914ed164e2c987590e812b1e0f08736958b14d440748c187320dfc46041279752049c5d3425584aa1cba561c20107752b061fe8a228e9f1d3c3404abf84f2042a28cc5191bf91d3e34e874e95231aa454844b388ae23a21f6c4b307da0eea4d3c9a70c0a31fa55bc48d08ea07da55ac0bf04be1cba559c87110c12ac664b85048e831a9c3a0873493ab018c4ea4aaf986229ca556c915156e2442554cd4714ed2a8e05f88e8954321c422b8860953f074c0ea83728dff0dac434440d881a381a308c6ff0c211a663d58d870d312a763038c548d3b181c38f45c38d3a170a54dcd1d1a612a5e6c18a959a8e29dc6b643059a7a0c1469f45bf8b7e261a531c80d000a10224d3cc5514c51a664d3869891bb267c72188dc94c7317c4e98c6914c52a4e64984f280ff01fc2e348dd9bfa383c33f88dc8beb17d4340440d881610341bb4a918bde174a547c271021d2a36494879e951727644304a8788ae2182369c0bd04ca1b4a3ccc4ad0f3121ae438886a950b344c0354a7f916226dc3124a7d898629e6253849c94b31d4c3aa4a558ef60b22460ca0d13322302520c5350bc127d631086b30e6107460e781c103a2280a480c1490dcd23ae504884911d520f6310873083b307240ec8730904f19ec46e4565920e132c2b2480d98ea292463b4181878e0de20acc159030117e62f785f88ed71e5c41e44a38986128a2cac03914b1147e3b585c28a1f222c2ca40579aa6290448089f50a3e209c02b880d0a1e369227cc901148213e234cca550d311d566a987548b43290448085a08f37354c3cd45df9aa6177a26aca4109a913866a98a41120227d427045039482240428145159482240428a45fb948217ea2faca41120217d2486ca411202243227aca4109e9040e52081028c0f2404303477392021dca005c9010016312462e459f94aa) (q (ReplayFast.packedGroup 6 0x1dfc18280c7101a291a4cec65f0f95211e4ce884714ad2a8e506801110e92a5e13c86b8951313241b483f8948307844c787e300d21b124f9c61d140527ae43888688d2b09b434a45bd908e16f243aca9f15a90c463bd83110e090cee2f7887480db01b43c38a090676283447485a70b5221c41cc837d141626dc49f8a1f0ce10cee036833b141a21c443488e90b52169c504849f06d6258c501844111dd258e02a82790386248e4c780950d89156650686b30ab1241e50686b313322a22471c65713d60dda443c9b70ce1070e0e1890e816f021c05b466586e61994487442f8e8a10ba421c9bb0c4e1dae13c8a028b2f283435f88e28a7b0a4c1b980530ac110be2cb8730836b06d41bb433b8a7a10bc19d45bd9086150429b8aa6867701b45048787067621c42de433b8ed614f419d806d141a1154443806d141a282c13c805508aa265425f8871083a2a8c51786ff05fd221e4388a0b04f201543c3892d1566119c55186ff0b4e110417f8565164d1f1e0d88a168f6f198c54b8d968ed70b04504469593e625a22e0c095052516f6506892d08ce19ac3b5859085ab0b541bc453d867601b45068a090f0e21c429e839906fa282c4db86d50592287a29ec45500da1e1c438892d08ce0154506853d0d8e1b242208a430b7a2cba29eca0d0cd614f445e88bf096514f6505816104f2283422a86d511de1c44483813502ca0e8421d818d0526199429e45bd86d621a228bca17141e09a40fd436581de07d21b1c1e10f3d0cee3c3806d141a282450189bb0d7e1b5422a805506c60bcc15e833a84830904328436386d629da19dcab30a2e22fc22b432b958e042a0a7c0df1255051e0a3814f06550cbe491891c8637062439b431384f21582188c2c9057a27da163c2c110e21efc3e886ff120a220c444880b0b82278a160c88b0b4a217a158ca0b1bea168c44342af90e21f44434836b120a2cbc475865e855b223c1df4293831a2c6a036c06d017e16aa036c06d086a0a4a155c0d1024a253a0f6c4ad061e278c1bb81ed15ee052c1df42939482115402a806d141221c4434836b16522c9409b84ad070a16f43c3849706760aac156831d063601a4089853507fa052c21c892d05261504301865101f603344a7406d80da166c559413982c611a2099c2910fca05341df40e38e7e25a2036ca0900da139c27884ad070a290402a878708aa21c4591813302720cbc23c848905560abc15682b1058e0c4c18e8365063602e4040806901c60b041b587be85830bcc2e28113057a0b0408e81190a6a0d8c1fe8b27138a23ac32f8311087a188451789370a360a043e3413380da21c450484e709da12b41c28a4100aa16f43c384550d2a0bcc2e2813512c615b40998621125a2acc23387d1017e169c4f187b703da130c5a18a0b14060efc5658a8b029a1aec4fd4133870a16f42568a4100da1a544b1856d00aa115417982bd0b8a2c8c43884e709da106c497843d026602fc430413380aa04cc2f084c3125104ce50484cd10e201543c38a0311d62d2427b817f098207c45058af30d4e24340f081330cbe1f425a4c7870f9105fe547892902fe039a4b1c05508aa0bcc09a88710f0e074c0ea89a906e6063401b84f712c52426122824106ed1a561b587be89231a5424847bf90e221a2036c871141229041c284ad00aa16f43c384550f7e04e41978b2305560ab418e831b03aa01b4034849d099a24241b5886892131714179898f02260af413c853514060ff4475865f125a1f423dfc38510e212b402a85bd0f0e115424b87bf03aa2424438836b10d12426179813513520dcc496818d121200da5a3c929142e09c43cf40e39406038c2f681190cad2d165018279044512a660084a893c701544f18309151d2d0e2538af70ad92d0650e8b3f8ea21cda59ec15707c52cee0ab84868f6f139c53884ed00aa1bfc3e887c90afa278c27b8309151e129c260856d03a607543db83729673055c59bc1b503592a9e31686468de71bcc37a8aa714052cd61408a02966726a409a82f2807713dc01d4af789861304501851b141501ee0ea807a8a372b8428d47c781d2149429a8af70f8d2cc62d485a70fc10a360a0816d051927ae04389ea965f0af41794b2d884a18aa592c1d303aa1b12520ca410b4a217a58ec2bd05192bce25683af0ca10cee19d832f092d088e50184cb02c2088a481ca030996240a520c88b1411274662989d1152512a631b84a914e516f61c287a70c4216f249fc54905912436062890c8faf21c437f42ff85fe24323e7c5b713511e9e27880bd0f4d19060a5865102520efa31fc2ff148116f6474859b017e2c7402a878708aa21c43eb86bf0c7e21a41b5864103c209e439b826d0e7e28244dd8b29095a16f435f85a70b5215241648457076e1f3c4fd45bd9416206c36281d5010224ac0ff8535101e03b403a85bc8c8321c431f886906d61f5c47485a70b5202fc58e80550f0e11544c78943021e025c08e811b14122bc45948b250a6a12b432085a70b5212b44dd86bf0a920b2422b83b70bde1b1437a81d504861262320ca0b164e131c3208a2e8b7b0ddc42282bd0b79206e0c281d302ba24023e7c6c5029a2b6a320c4c1111d18fe3eb86bf10e223a42d385a9017e2c7402a878708aa1f3c0f082790e6e28244dd8af1127e169c2d48a0913761afc02a84550a92) (ReplayFast.packedGroup 6 0x1c49688710d7607b402a88610fae0bdc05f845700021dec2568055055e1f243f583fd09ee17044f18037048a207c0a4865081bb037401b45c1861e22420f6c2c1141102de3538a0309da132457c4007800e21c4004871d10c1001e003818514120b0402a81890c4600241c2806d08aa12b40f683e905e60af409d89a905261dfc03481e104f209f405b8733140616a4368828483db0dac3df400790e200243fc8055000e1a9c3578a0304f2218443480bf08ae0dac08580010b81001e00487e50ff2015443881c9070a1154256800710e20dac434400787d225c40038385030a06340c486230ff22824256887103921afc35d82130ada125c22b80bf09da139c20d80010ef6207c0f687ea800f280c13c8ad9162e263c1498535012600041bb8a1f060e018c185856d092e1324261820d09ce145c50b8a31000d1fe61608a088fcb002438e887110c1100620084051251146e29a837701221e7a163c0d10776035405a81ae84a3284c1dc4009801202fc16340098ff20e1412887e5095a202c04b800900aa01b422a83e90a3603dc29a814b01a20eea28dc7f90fca0154087851b0e7e1e9c0f086210e6d0026256851b050e1cfc3f2805504a20e1403684550c460c6c36b81e11412046c08e82f307d20af429a83fd0296101c1dc800909da0fe449784cd0b7a182a405c05500da11544c7827d016e0fa23fcc36b0f7d101e0a583b90776101c447451b8a3602fc559451b94121fe44b38069012e227428d87e50f4e12b402a8251070a01b422a897105e60fa415e813b134a078413c880b0912107431087990c821cdc1b9826d008a2672405c7a70fd216a42d38a0310e20e14496862108761cdc41487bf06e6220c4448839006e26c4405499d8ebe0dda4b3c89d0fca1e9c256805504a20e140368455131e078413e87e9017e02dc1f4489d86d61efa3fcc7f9017e2aca40fcaa306e51fe650487e5103e015422a83e9070a01b4256825112ce0ee41de80ef0a6a043c0f086210dae1784501851b113a13b405b809705e60af44b88871125a1efc44188890ff226744d8880b006d1fe6501860b11d60afc2a0865f0ff1202e50e84f710161f2a4b3c41d113920e6501860b11d60afc41c8540816f263c4078271023a046429a814b07720eec05b888e913b2c7c22a87e500aa207c1f482f312e201b412883850c42146c498843b087e259c50482bd012e12b41c289a503c209e4501889d0c160afc47588390a812c7e05f8ab29073197c41c49678f4e12b41c2898f03c209f439780bf101e046449480b70776052c29a83e987d225c240fc36b0f7d034609280d1035d02de20382030402101429a80b706ed146e58f881f0fca063431187a7095a015422a88710a3625c417980bf027605443bf8293153e078404080690e6e203c1368966963f0dac3df4b1b8a9227ea589c3a30406194240fc437103d267626689bb138a15b45058011153d207e40f80bf1565207e3f2806d070a207c4b8805508aa0bcc0a887a7095a09444d286ab12e2015422a82f302a20af45048871125a188c03681e104f21cdc501826d113a23ac21183bd077203bc29a8845101e021c04b80ed057e13dc4ce4aa3953e26a403f49a5895a0e14087853502960eec09280d10359207e1b587be8657207c195484790da153a414c385076e206c5658a0a8fcb21ac50446d780aa089c563810e8a4f0bdc1f4c15105e50b8e15b83e884a3188412842c790e22182128c2c70bb2249c39f8645134a1e1443885330fa2149c17182510ad21b5c14c88288a4f236433485a70f4e1cc2198ca9f13522c7a163c2c7115222ac22b8ab2858f249c19884f100aa115429387e514122acc19887850e7a1d1c27384ed08aa02fc16347e58e6e1cc409c87e5108e115a510c831141127ce3a28b128d57166c355484790e21f7c37f865d857a0bca09cc1e10271149e21b83308a37061402a84550fd2149c0f082f30efe04ec4d4433180aa12b41c28331132a261c28d8995095a0e1422a826d0cba26544c384cd095a0e1422a8aa3094204fc1498a0915b6261451083ab13e5197621d83b30f0a197455181f68a372cdc3d3873703c2189c504433180aa11541988b2f16360cc41c2806d08aa06340c487310e6e078428d8846965f1e1443884670f4e1cc439b85a703c211a40b187bf0fca0dac5978a42966f26544c384cd03121cdc55181e1094204fc1498a090a5a26145108223141513362668a089547071c50189851411211e1c284ad092e02fc02a84550efe0dac3df477f82160bcc034813b0525146e0e38a9f1406000422b87e515c2058c5058aa3057211fc1ee433180aa12b41c2826d0e8e1cf4198877f031a01541c28455038e2a7c501851b02760bcc1b587be8a3728240368aa31416146c559477f870a28240c681850fe2211c43887850e7a1d1c3df8545123a0bbc3e843318f0a21c448e87eb160a0bbc27b8037066228240e38a031566146c3bf8a0a8663125c50483310f7e211c2a24037817600da58dc86b14112bde0aa8b3680bf169402f4af3838e317a553c5df0f39284654f87f08acb165c5018a0b141a284438885650aa21b243a6477f817e21c449b845503aa1efc1b582f3160a0ae427b877f153d295e4398a2706f11dfe1498036855f0154157452b892e172c29543318a520cc452e40c79552))) (q (q (ReplayFast.packedGroup 6 0x222c42d43dd984e30a450088850369042e04b85b902150f2650686bf12750d6e4d4877104da20b4188c0550dae178447642af80aa0f3c26c810e850f28344db86d483db06f432341238186201402382710246043a0c8cb7f1726232437641758a1a1dbc60e8aaf0a3a181c4d38c4b0a2a13cc533872281e3064436940c79412280c4dd855f0c16058c15e83dc80db031c0048399070a1562004c0c700da002448340d18c7a18ec3e440098012115450482c113d60dac02a80d1141201b44e280c70d4e0024160887110c201542d389eb1112220c1b582870e7e0b7c1708a9f0f4e258c078831102ea188c39287e70fb61be43bd8097105e058c30189010b321b120bac2c113d60dac4b189c50d4e015443888610b52169c05f832b012e1aa456540f19412271435385a7017e0a1c39f88710fd61dec3f3845706561cdc2f780970ea226bc07886a914320d6c4998a2a81a3280c13c898f012a1b1454b406d818e1154505817511d21acc4cc80bf0b4a27ac1b580550792282400482df02ea23a405f80c713d60dac2d280d1140626ec44488830b4e16a4578805508aa1acc50582870e7e21c403687a7103612b436281ed055e1c943f3877b0fd60c443688afd0ded0abe2d28055017e282c22a832b0dae0abc0488119087e19e21e4c9a309a22c9c20482791406165c50443118dfa200423541759416283400480c705be21c443080bf13d60dac24f80d114061a9c39f82e100da2a7c3d384ad02ea188400488710f0a1fac49b85eb1412283440d86c5018e127c3d384ad05be0b8454f86a700aa218405f89eb06d61cfc03684550e6e0f240f08a4107fa0314219852a82eb18843bf40c78b56002417085a500aa031c1cc837d14160e143618a0313d609e41b58589070d031e504800905be0b8406385a70b52125c2a485a513d60dac4b18a030d862a7c35f8a6915ea015405f806d08aa29543f38457076e27ec24c86c5029a2b5c1dd86d7025214d40ba816705e9031e24b80090b4a27ac1b5859b12c6280c35f8b7f0b52169c05f806d14122bc44dd84cd141628244b18a0313761c640f68de31a521a446bc8c5f0b4637d46898c4b0ee62e4c081876f08da315c3bb88c90952314c63786870f1a01546d184550f4e206c64586c51562242c69a8c010f2213e44d3871f1526346c4738d310f36031c3ce8acd0fda361c3d58d9b0f2a267c6fe8e0f06221b44407810f012207842e082f5057a0adc42243119bc61a4450585a31bea21c46898d3f0fd61e041888a470ea61d546b78d831b2e198c6f382b10cf612bc27e85c30a621d8422089e113062a043ab44cd888219c224bc0090b4a16a44f5836b099a258c50185a71412125c35d8aca892f13342d980090b5228244f5836b0b4e125c12b8aca892f283425685a505be0b8454f80550b4e02fc3f3845706560edc3628069086a125a3dfc1490d891dfe2d28055017e1b5c39b8119022e290433c8419092d16ce00485a90b4a283450489eb06d613344b185a710e21c745658a99140612b416f82e1153e0edc3628ad7029a2a2c4fd4589812a263a266c00900da0b842d485a50b3628344f5836b05be2a7c05f887108aa282c2c484ad10361b143bf826d099a1ca4142877b0fd60f241f8814b08420f0a266c0090b3601b405f85a505c228344f5836b14161e9c16f8a9f095a1dfc135826d08aa01543108737055e078452080c50866125a1e4c2df05c2283454f805510e21154368880f012201a42e0856d092e0bd420c83c9077a24dc58285eb09ee283404880690b6613342b642af9416015439b86d703c214d420482b70982131c15782f48eff283416f82e1153e12b440d86c501020154438845512561efc3c28937160a1dfc3e847bf886a108443a83bd00d20fbc562477f89ee03b4368c1170a6a170435ec2b705e90346505805508aa05842f0895104f2187426589c1022e263c06883768b6701542e082f5057a0adc47583770a6a203c0378097037a224c2d9864a8b13282c02a8a0302c217844a884cb1382045c2c483768acb132c2b644099416250c08781190a6a0fb60618303856e0f9a068c09505260342004c009156507b60a583f1077500260038a0d0b4e16a40f6839906fa282c50480090b221e5c4f241ed8b52169c0038a0d141215940038a0908aa07b450580bf060601542048279116a01b422a83ed06d61efa1f6c5e112a2091408d811d0186052c59383bd07da133c44745658a9200242c8879713c907b62d485a7141a26543a681ed0aca164415e89e483db28344ca81ec8813001c2d48a0d1406169c504844111dd0c4647a8409000620dc06183bc86070b0450442af860624a2120cb1711c507b63a6853a801328342a48886800f1154004800703da015412086a7140609e450486b10d5e1cfc1c2806d125a0a1c438886110d202fc39485a908ae0dac444877b0622091416983fd01a218742de87e10c0612ac163424190e22184120800703da280c438827900aa02fc45a86ff0c51091608783e90a69090600486bd0d761afc25681ed000e072422a8871048a21a443080bf0b52115c3bd82af09da139c1b584ad00aa00fc3f582f70b82278c0a58240855f0dac4388055070a1154498843b093a10fc50487eb120a2b2c1848b151415091600481c90d7e12b41c2856d099a125c27384ed08aa) (ReplayFast.packedGroup 6 0x8a217bc1f9132e057c17b838d14110fce46c82bd07e6193a27fc5a510be16ec3f443c58c3601341b98001054a115c55084ff067d07ae42f836b14022184207898113de0cfc15481eb0a9e03144d489d5026e24121adc1a708fa123453882bd140a115417986c50b32282410f88ca856728041b5882d0dfe217c4c089ef040e05e450b84450a9e03144a983768453250415e80011352280408781eb004618f450583f50c9d07ae08781191402243448484451251069e02a8a0482231afc2c88729140600044da840f0565001e4ff893714020d8423a847d091a139c2768a710c8a13dc29980070d661b2435f8591140600044878b1713520d6c2d289cb1411001e1b089ff126e191427b80db08ea123427887150e6e097c0f08007022e03ac172807503d60442003c4f10e6e0784398825f0e2a28041b080db091611d423e848d09ce13b453881450c7e07842d389ff126e191429984f70c96001c500835b01f603340d6844e800f07842d38a0108ae208c0b181a702c607840ee8231000d069e5018ae1045228d45058487078a04a41bb8047034d18fe0fc815f10622822172c1f9132e0b940af435b92820af4000863d1416193c1fa80eb06b6281231ec77d04ae255450441a7837a0692003ca01140a1b14003845500aa19e40d381a488cf0dcc01c846711f218f41df4607881e0cfa233c0390082106c20c803685ef280c13c8a2085cb280450489850ed620c2159c23105c9057e359815e80930bf417b8049009e0ddc159837286c3166c3464335854e0d1c0a9817707ce282430383c1083219e2172c1dd06860cfc1b9816f06ee00e447c428d85ca01ba0f5c36b06c1037613c88b481b7052c50280dd01b6122c246828d14062b6419a842b03d50cd619a8373009e119c26c817302a60bea233c335135212342458a0315b211f4233433588fa12340a280ab015208920f5c335051a12342458a0315b211d40f58021028a19d20f5c0db0e320a3405f848d0916280c56c808d08fa18fc29a80eb01d207ac11280ab06e600e41bb85dd140119d636286788c7f123423e80db051a122c5018ad9017e14d433a863f0cea20b44a8463f8cae08940558373009e20b42f04467940628042d985dd05260dcc362859506ed0a360468335091611d4146833f10f6218419a848b011a11d4146833f10f6119c06e867508520dac434446788aa2802214c0c702e6054c17a80551401031e23e8a710a6a280405f8a0913761afc02a880f012e01dc1bb8003021e178410f81e10d0a0afc309860b018e232c2f78456874f000c309428d89e21afc06e8719011a282433a80db13fe11f427384ed14e21e1c0b783330eaa14d414684290b5202fc2d3885d01d21984134846703c21cdc30d87e714860e9c4ad4467940201540b78535066602fc0758a091376043c3cf8179012e01dc371837706aa1f6402e8a17135a0e9c410428d94121d5406d847d14e20a3423389a8851b03740b785350eaa023433a833501b6280437f8869101e01dc14644298d7e1fa40f08a0100aa1f3c15740dd811a19d419a80db091611d41a3834310f6281406e875510d228244dd86bf0916023423a834310f628141a3878713fe11f4538836b051a0f1c08b824b08520b84430881f0b52169c1db80ab0efd10a623389a9103e013c17f82f70226078404b82bf0cbe1faa06eca0510f6122c2468a0304962b640a286c506e626a4027886906d618fc2f0842901b9119e3c389ff076e02ac49684670f0321842d3877f88ae232c521428d86d628244dd86bf140a1e1c4ff848b08ea12340a289a9051a1b143f581dd0b32170404b88930efe0154500477f96520bec1bb8535057a000c08781e10b150a36502828d0cf21fd2146c36b140a1e1c14682f706ee0c3c3f5475588aa2802391c0390fa91c662cd887910c11b0e05a80d503591b065028055131d19d61608a08866b28144ff8a7100122802114c29102c627ec51a8a0102ce121a06dc9ff01b629c450280091401036e15286c112ea005c000801513fe122c23a848d09e229c450286c5112a0a7c505867514e2005400b8a050d8a122c44a8a0b053e0aec360897512de00044ff847508fa123427884e709da18841a386c310f6280422a81e114120cd41ae89b900aa17ac398825f08ae0a444fd8163140608a40d688b501b51b0e046833e8ceb1fa42d384570fce0a444fd87371402058c501826d0e7e023402a82791256022c4b681ac8c2f13dc3e640db8cea036c4ea89050dc117ae500805508aa0784136873f0e3624ac05181fb10ca0ddc29a82070c2e241404b830b00c6285c28b81ad047e17aa360c2a50002122c23a86bb130e28244db8a0b0f4a281235dc08d067e21ec50f46a9854a0ee2343c0cd129d1a061ae83428cf32c8c1a381730ce3054c17e46658826253a31ec35d100901f6048807c8c77265c3a689868a5b14b42cc4607932e252a301ca0509b225ca2f5c1630de9171e22a8a008b7321c443045658aca28322d9ca0108aa015454b45ab924a1f222c4c9150abf2aec489452b98a61b04637885289e701c403b8340813702a404d8340899b09b40e4824d0e61056606183770cae056224fcc610d01126604a8abe892f01341b9446f972623242fd4387870e199217dca0505ea299417d446b861611ba042c00d0a5202142e344099412)) (q (ReplayFast.packedGroup 6 0x5342ec80f50916037c00080d10866294431187310d7604d430140d1814e069c23a814d13fe1764246812f03f20f3c17284f1020a13fc06840df88ea05344ff85d9091a04bc0fc83cf05ca13c4149810509fe034650286c505fd029e053814d05ca27fc2458475091a13c453880df078a25ec14e808d055a0dcc02684ff140a1b1422a83e9029a038c088829d03c20f3c39b885d08ae0b4406840a7829a0b94245847508fa139c2768a7110be16a42cd80bf0b4a169c0d380df12ee0a742a4845700020b4c4348373009a0aa40468a0b130227bc23381eb014e01dc40741eb94160ddc0618b3a834f169c2d285a9029a0b944ff848b08ea11f424684e709da29c42e885d90e9a08a422b808d00020a4c0d381ea85cb27fc1b582e5144a281c17b88bf05c90bde00385d101bd0b961b5885f08ae22f41b5885f08ae1f5c503882d13fe122c23a847d091a139c2768a71000e023406f814d068617644a08a0502f207e409782bd0d8a1154103894d1412285c0eb895a8567262408a42a984e2046c4c481148453001c4ff85d1079e115c1ad894083d707e44c7866f03d616a42d3822908ad0416245847508fa123427384ed0d7e280c2ee8a0504f21b1402a82b30c51037e0468007029a27fc245847508fa123427384ed14e20f1450286c500aa0b9406f86b30d7e07e40978a030bba09e4159862881bf281422a89ff09e201b40468007029a122c23a848d14e213fc06f84f113fe13fc0468007091611d439f810503c2160a082ca0500aa115403680c505520a9c1998a0508aa01542348163018a0bdc1bb8629020a010a199c6c109b202fc57f40df81ea07e455b80df066607842c1433385fe136405f80430dca19e407083770cda0d1217fca0500aa18a433786c085ef025c0498a0314120e3442186cd0de90aa61a0833f055221ec37f42e5940a01b4362814d06e600041528a0907720eec1a0833f137210f4100817d142e04bc13885cf0552115c26c42ad80020a9422b8aa10c0d04464d48373009a243207ac26d011a07da003c08d000d02a61dd8347067e08042dd400781ea104c20c841b09e20ab405f89ff01521acc27f848d08ea036c07180071402122c23e84e709da29c4502800900aa0cd4172845705ee0bcc4868971057a09c4382878702220eec100895c85ef20b4504833f0f0e0e844ad870485cb186c14881390e6d03d615680bf09e227fc05486b309fe123423a80db06c2038c0038a0114e20ee41df82a7054a03d443d8a0508aa0154172861b05221cdc0b181e102720694149812505ed0b965008a0508ea03d4156887b09e212344ff80db06c2038c0038a7107720a9c3c385a7017e02a4359877508fa28244aa8b2705ca27fc49686210c890bde3ec851a85cb14d427b80ea81eb13c4246847513fe036c071800714e20ee43c383bf055a02fc05486b309fe280427384ed140a115402a80f50c360a4439b816303c204e40d28433024a1bfc17f40f5940a02fc22b87050dfe1fac15e82fb13c603d44bf8a0a855b02a427889ff0d66123423a80db01c6188439842a994022814360805500ee18a20dfc87110c1037e09480fb019a19941df40a989e2123423a89ff01b60d8407180071402122c27384ed14e2194455b812f055211d406d848d025e19444ff80e3000e2804245847d09ce13b453880bf0b4a0fcc27880bf08ea036c246812f06c219444ff80e3000e28042768a710d7e02a40a280df040e06fc156804705ca0ee419982a512a603ac27b803900ba0dcc50485990a5a261404b82f708aa281217bc2f70866188c48287370c8a1b8c3ad8751127224cc178884f1431037e06d8a01015211d4246812f156e19444ff80e3000e122c2768a710b72046408e80df06920a9c1bb8909111e19022dcc47513fe036c2d3848b13021bfc50080a9028a169405f85b90fce044438281a706b6043a2dcca010b4a02fc246847513fe036c071848b13021bfc35f86d714090fce50185dd03ba08d41e283f3077210f4447892906ba0d2417282ac855316e410182a505520a4c31181dd16690aa6154887b10c10aa653884ed09ce11d4245848d0ca204bc4ff85b904060a9450083cf068619b415482ad028a011c47c805b0a9d080e1dc83bb067e10f410185bb86ba285a1f9ca030462280413c85dd054e195c29a8047056617821e2c41b0d520a4a17bc94f043e153a172ca01008e169405f841b0826223c1ae81791412254c407810f043e253a156c5ff07760efc153841b08260ddc07d8686837f081c08c811d0bfe0ab2088c7870ef60d1a054c5a5017e123423a848b022e19b433789810dfe203a003c9ff1402036c245847508fa12342788007022e0b9405480751302177435f84ff10c202fc37f880e800f280406d8475091a0bdc0a289ff000e186c31189371402122c23a847d091a29c4088899702be14b41e281bf04f20f3c501845715c61df44a083f3141506fe0af862714110446278847509160d8400389ff0c3e051408886231402139c27681bf0b4e0f3c42f87e90b7216ec0f58055140906fe23a80db091a04bc0a289ff000e187c311893714020d84245847d09ce13b453887e7000225044d481a7037e16944e58a08837f18f41ad810901fe20b437f87d70b320d0c07589ef06e6081c0bc84f70072285c3218377088a06fc343463d8566) (ReplayFast.packedGroup 6 0x16c1bb431f88c20fe2050c0a1063d1bfe5028d2914461e4a374ca0d0d8e0a1a373c92505591b7e319878e8553174c154453b8a762832088c1111b211b4639f808d14b91b26496863c8d8306dc50b45db827e1b522abc5490bb512462ab849087eb0fd41fb83fb1251185631086148d772aac3e546a983c20692133c26704c11a7e1438a0a8c872a6432143139402063402683128d1b35b438b8aa88d0f0f9426886d48d030dfc40283be8ceb05841ef46118baa1842332c749140919764598a54824b0494526463f838e194231ec621055918ee439818107b9186e56f89288a03099c280453b914e14ea30cc6cf00060c0a1a4c34902ae0dda0a2c08d0289181e04b88da8a77265c29d4603897e12ac2cb44bd89a212f2229ca0d03be16ea222c44508a6285a2f5c2a705f20cf22f1ca0d09560dfc2b245dd9416132c1bf89d68bb726dc1f98aa50da917360b189348b7f198c2decae91b3116ee5068aef0935033e0b181610d09032e06580cf067d16e64ff87e70c891676220821e8b3301b44ff455f84f201540d742e585ca1f4229ec7310e6a28040f0805508d2188c4ff453195aa2832268c4d11416271c504452f8c0a212c501452d88da300423b44d39416280c4e484d28a4316f44ff40498092281227fc6d1140904ce30d813285ef14f450040fd84760bda079c0f301f908b61168b1a892b1fcc4ff424f849e24fa13fc25704fd0c4e1898a00810b075404241059146041207ac73f01e90e7e1cf8b12891b2a5c500448b95ee28020a3c00f028d11d61cb881a88cf29e4506443388c62582214ca0d0bb612520eec31703b901f605c807c8713280c2e686f88217078408541c38712070a20cc36b0cb9104e3898b0e838b071456c43038606363a1f9c9db14190fb650689b712f90f1600e801907b90e9e011801f07b90e8627b80e4872712e42df438d900e14d21b0c5211b2e36643488d650ead0d6e1fe86ce869306ac01a8788866b14bc37443339c16390441342ff94160f9c52783e284ff27fc13f892d05fd0cc634f86468607364411e881285ff173c3a5410189ee191207ec11701fa040407f80f902450bf608b876485ef178c42642e594f61f32165c2a5077508a61148a0a806b06ac01a8468855b157c48a42a982c611a214ec29d14190a8e4538a60853b165c55c88ee83bb020c0ee425f86e6061c02981ae84530adc4fb422594061bf435387da843f188441f42039b121e8c3f687ab0ed213f428f867f1c1e37f44cf8795159e36720fdc4bf09621b7a0fcc62113fd06fe36181f501f603340d641a784ca12c40e789de828b073c258892a824703142a7870906ed04464278857143104163be82c881a314d41fa8302818f281422582b905e5015e27089e100ae1a446b240b194160fb41bb40a98832104c17e40a79406195c1bb8651016a0892003c007140100263b08530800f27fc5388007140e0024502406f89ee01ba003c00710be0dac27889ff037e0f3c0538015002600342458475010626a40ee8a030d7e1864502845500aa02a423289ff09e2186424584750866188c33c8281066102a648689ef10c1001e05383ad091611f42468a710b5202fc22480830a5a077404b8a0314121afc05480c706d61b8437182bd140a0d9c0588a71091611d423e848d09ce13b406f8105000e036c4c0886881631bd40b180b101a20dd2082c5491416201432740df84d208fc0fd40db85f20f8416583a71491031e05480a70916020c0ee8a03091a282405f8449012e031c0b1821f0ade1c6c39285a5017e27fc2458475091a2814036845500aa0c4406d86c312ad036e29a842901b5031e05480a70916020c0ee848d141202fc22480970b4a27fc23a8a71018e02c41b8856f03c2281422a805508d2106c21986410489031e24680a7017e112404b852d0b520eb423e8a7106ea034424680a71412281422a89ff00da2174054848b0106077450180bf00fa16942d483ad08ea11f427384ed14e20dd4465894101be152450589c1090e2c9c06386810245037e245847508fa123427384ed14e2001c3c0814d07c21e1c097820281b72ca41a040b185460a6c00340a9814e122c04181dd14061afc2468a09017e112404b852d0b4a16a41d689ff08ea11f427384ed14e21cfc2a6863b0152029c1d6814d0162036a054c0b1000e261431285cf0d9a26341ba86f70dea1c943a8816301a20dac42e8545082a281422a83110f02046c3c380a881a3154c37082bd0b3902c62d48440814f27fc2458475014e051408b80df0b5202fc2d285a701a205243598185091a29c40a183930dce280c50581630162152457d80070d9a1be437a81e1012e1e7c50240d1828a02242458475091a034206fc08910be0f3c1b58a091372281402a898f00ee260443040d1829219bc336880f13021bfa053c9ff14e2029c0048a04814f29c427884ed09ce11f423a848b05ca029c003897b12ee03444ff808d09fe123406f8a050d8a115402a8679020a16a42d38440820b0f3c36086290222038e15284f281bf106c219829314a2188c1528341067e0f040be80df0732251206fc87b040228144b8805503ae2a3c12f85eb156903464ff84ff115e22b4450845714160f3c22680d108660a4c50282b90c0503462268a050d8a180c33c82b90221029e04689ff014e069c278848d08ea))))) (q (q (q (ReplayFast.packedGroup 6 0x24b43248a05076e1b1422a838513fe18844968599140e01545048787029a173c1dd83b907d2067c21f83350a160af458e8097082a05ec1b48b47073e0804249834688930da430d4431940e0234362813f092614a414986511452011437285ff01c223c2212ca05076e1b14500845500aa08b41488a0302c609e406e883108d2122c1bb8293027e19e2208c7c310d10fa640a886913fe1e1c43d87c305f2191a085c5a70b521524504878702fa2814040810b05b60fa42e186c514ca281c25589ff141220ac1db8b31105e21741b585a70b5215240be8385140a05c405f8a010b66061450186bf08220bc421286211412220c44481e104ee1cdc2c58a1d0a6e24cc40487ca884b280402a8469121a1a642db81630776102c2fb43e982162174504888311120dac2d385a90a921e1c0be8a05010202fc500805508aa16642e283e913fe281c310892d095610c4000813f08ae16441a385e5084910c650084550c4201541498801121a078413b82791406104447982f11439109642c86130cbe14dc3e5438d838e2c5a085c36b0b4e16a42a48a0902fa28140408171017e0e34504888311120dac2d385a90a921e1c0be808102e202fc00087971282182c085817d01022814362838508421e62085ca05070a27fc04b80071402015422a8a330526203c085898f08761884400811d04f220fc5018425143a23ca1c6c4570b220edc4a486c5071a0af420a8a00871b234c50283b70d8a28240a7836b0f0e0e1430585c7012e280422e880f07d2263c08e811b071a14d220ac6bb14090e3613e8406863f044c56e82f285f3281c255826d0e7e023417e85eb067e01642498782856717f456382248487233c4a54225821e0dac15941df84fa0da418f417d8d9227fa0a7c4bf0ed5036e583849e81b314d406c814e8103169404080bf01b60dac50281331401036e06d8a0710e221a2099c0550931020650083ad0b52152450480db140e280c20884bf02e218944ff899113161afc00a800d153e02042d280bf02660dac502805500da1c34310873d0ea20cac39b809708e61c2c3ed4133875a16a42a48a0901b6281c5018411097e05c431289ff1322262c35f8015001a2a7c0408a0500da246c4a3893d0a8621a439e87511022160c19a847311be1c2c1c440db908a020c00680130a520eb400a8a09017e07742d280db06d62224441885d0266036c421817103ba16a42d28845017e090c504836b03ba280c1c288b10822264c4c68a7f140a12ac041800d002614a43cb824f0f0e0cfc1a0835f02fa089445884111326263435f8015001a077c40b862113fd089622484a1012e07bc112860b1402105440082f908aa01540c78a8f04fa2432121c84908ad04ce03d8a9f012e2804099862113fd04ce50281711412280c25588b1082216a405f838d140a015422a8a030d7e22c42f7822d0ade1bd40a683e103c2090c122810f13fe1084218853515c204ca1c6c4570f2e093c3058787103a0bc416d834110b20be440089ff125a287424a838d0621205e40085450e761d4439b40db801a004c29480bf01b6025c03d40db83ba0eb40b885530516280c35f88b1010600340098529002a282422b84110956142c2f7822d102e1bd4366886910f62a7c06d8342909721ec4344849940602944ff48459162087c4ff484393fe001c364470d8c421c3448889470a87150c2a28868844b280c44488830a8a1d44112466f825219420fec1fd0cde203a24bc24302521be437a82cb092e042a41fc27104fa223a41cc7cd0f961e1c4ac42cf8eba0b3a2e1c6c5076e29541ba4171936e2822004c0090b8504ce0998171077101061bb85350082178241bc1e104e61fa241ac0210032099432b8087038207fa418ca01037a20a65008279106918ee5368ac3111d15e62bc888b0dc116f66b2875d0b79163e353873b0c7515a62b487011092163a413c08d1451014602880610bc1208e50684ad06fe071c2b2475389621d0624d8007071e1282078c4f101e111663a08d290ea50fe61b4845907f12086523881f878a289c531481b9402015422d83589027282c15c89f69017188411c46438c861922403c613141118be02d8031035916e602a85ac8473166c317422b93fe08e411589370a6616e2400c93d124224723fcc8bf117a2a1a387c70f046e280a3faca0100aa24d2352c27508960da426786a48fe71e44689890a8fcb14ac55847e1924a1df43e4449b893629c42b647d780320084045455d8f2e290a1adc35b0605059e5008a0b0c3a15740b38034822304446c74137827a04dc4ac47d394160adc1f782fe8f9f281c18b87d28f4712b41bf849c8f231e446948d348f1f320c5798c6c8d77015422a82f28a3b143428e4359940205841ac468b8d761a2a3c4cc1d155d1e1655881cf19150a1e45082868f0312ec58b477f8eb61bf23bdca5b0a6a05b419e476b936e261a37dc72710bd1bc650586f115761bea3aacc6d190519d622d86748c771d4439c4349944e18ea111c16b02d100d65018161006a240c111807506911d3650282b913f1176e2ed8a008b9b27742e6474b8af2222c16b47499402015434cca0102ba176e22d846883f700044db85910d32176c50381fb01160a86150829e8e27114438947358d2e27fa394c10506e91c966c7834d1b211c663af807913991c4e26483f888c3) (q (ReplayFast.packedGroup 6 0x2f413047c18ae61bca3dccd6515d51e8e55484f88f37188449689148f3326a428d4791817e02f43984783924a19a44894561886e1582197c621065d199e59380b0872f208c333402d872e00b23b7c997116d1dae54186d08e9f363c1aa8d908c37346c30d43d587aa0f6c23446c19b1e36441ad8355069a1b023a5ca9d15911d0e629852c8c37127c30d4217842e08ea2e9c8a50ba51cf605e8c8a8e3f02f405f883c8e1b21ec434405192860142385ca0318c218143a746ef831a280236ec4ad04811b4647285048d8f18144e846638c0a28da167c2cf0cc51aee26384c1142d0196505844b00c91a7e1cc837d0d3d1ad65178a388d53023441946958e7e1a52020c0bb00811a1e010801f003209b439f88e28c6718cc489468386d6217a33ec87b10c1199e0fd8c4b0a55197e05e82268933346c24c464d86ea1e5c3ef464986ea0a2c4fd4643928e26fc36e426789d2099a0a1c00f03b6050a2decd1d0d050b3e16785bc8c7f282c1ef8a6f07c5129e26084a70e810d960948364831f063c500463b9192164c5888c6918020fa231bca231409080e3418a6b0a0a35b46fa82028c4b0d2434e461b8a0a34a469845f780b600c40d245f3812a015429a80b90bd917be2d289ca8bd7223c1dc4193832601122f2c4f1070a10ea2e8c6f702721bca1acc62306b1171e1be83bc84ab07240f0825487930f245398c150a390cc629b83308b872b2451b84730b7318142a445999402015413b80c48b27300408145919802101a2bfc46308aa24621c8c391057223322bcca090ae2273a2b7ca0303b62d122b4ca0104ee1fd216ec2db05ba1f322aeca050d8a199c1b945578dde215442883788aa7132c0e387528a93317c34e45438a7221e43e5452d98d22c4228aca0b02c218743434103820629cc60a8aec8a1b30041f442438ee6090a154c8a5055103460688a0a89ab08c426a45059a9a29d227ccd4d159912a66a6879a894325ac3c8449f92d634da24dc90b0f2112664858d36892f3204282447399022a4a236c52d18ad002e296800a88bb11b462b444988da3162218c46d0015109627c867c880f13e438f43e989f231521e4c50d0c6d0e7e286876e8207040c31b416782ce280a01ac03514010c6e0c7831a86e3155c50643358bd6281a18fc57914110be62dc8a008577007c3eb4287850e2832159c7a314190a6e13686d085231d2c504425793421d0a07ec25701f9067e0cf8a0c84ff15cc2b4423b893628320bec23b04fd051e0c1814682e3322c2968a0318be05c42c9848f095205f2121c7770fca123a11ac92d122505f60be8ab08463040c3b7422d94063184302875483f7280c62f86930ea9067e45883c882fb3164636885282f714b4625800b18ae1dda0b8cc5f1406002c3bc87770d26312c62b415f8c8627fa0a7c0210046007426889c501610196505837d0fa501460288376805b0194016837281b7145406d410b90f2166c43040f38e7e27d206bc64d13fd02163da80e88027004c04240818b4a05f41c28a05010228240b880bf0216053c500805508aa16644ff8a070c4212ac2d385a90a9205ec36380d702be2b841b885d1048602345018163084a192c32481c704f209b427b8b1708d21f540fd829281af2824040817d140a0e1408580bf029e28042cc8a070b4e16a42a4817b0d8e12ac22a89ff0c4201540b8822d017e02040be800714122814085814f140227fc2cc8a070b4e16a42a4817b0b9e08c40a681a705361b1c4a483b70b3612ac22a862100aa05c414882b30046280c50089ff08aa001c1c28599140e12ac49681a70c42124c24181df01ae20b43dc819f01e6247440089470469035e5008599140e023422a8055092e07d413687370dae078406b819f01890ace07a83e10e6e03ec06686a8852305f40038a0901022814085814f070a28042cc8a070b3627fc05f85a70b5215240bd85cf029a069c255823114061154496829b0d8e252431080550522124c241867903be14d448e8801128e08d4122880f03c2025c2bf4291940a28042cc8a07011a053422a862100aa02fc07a83e1104e04bc39b826b03c209141b48367105a0a445028a0108aa01540cf8b23126216b450b895312110a461dc863b11e108b611682911406058c13c80dd034a11a40cf8293027e0aec33c82250a6a049406a83ba846b1664503808d06d60d9c416886901d219843dc832710de09a41358737033e1d4449885f2846305341c28a050b32281c255845500aa09e431f81c7046208d41178827048a09ac1b483671436223c3f7819f0771093e1648456833f166414982a5140d05ee2d4855d08ad053e2d486c5049e27b2085c17d010228240b880bf0b4e166c2d485490216053c00087970aa625044f28335012e05ec5008a05070a0a4c3c38a070956115402a80bf029a0eec1dc819f055610fc15986bf14060e1c35a84490bd90ace21f819f13fe28042cd8a0508aa1e1c05f8421140a0154310831f06d220b430d82f9056505ee50384ab140a280402a8787070a02340bd89ff0f0e20b4208886905f21f04310864482f7044c4c7811d0236046408b827d080e0ddc42585ea829f28140be8a010216169c2d485491412166c3c38385010202fc22b8591076e25240a788d30b3227fc503862102f610940a685cf07760234218895910d105ee20889ff0c42) (ReplayFast.packedGroup 6 0x936129836b0dae0cac08c809704061344126860a84a71cfc353871f021624b431086010c260936310892d09561cfc1bb83fd100e14dc41c82950c8d082602a8a070112045c1a280770a421e7a068c73f14061a9c38f8a0502161884503824d01a2022417e8117068a094c1b140d1849a017c39f8a0d0c42282c496845f140a015450186a70e3e344c1bf8da3140e12ac2dd836b0dae0cac08c80f70406030c34684c7056e0f5c29a80c5034a097406a80d1041216122ddc6e10e7e28343108a0b125a117c502805514061a9c38f837f140e12ac15e85bb06d61b5c08c868c8b7724b4310891305a60af439f8a0d1416117c085837f140e12ac42f886908ae0edc2e785bb13de04dc3a846e18e7e28343108a0b125a117c5028a030d4e1c7c504810b06fe281c25588690c021d841a289ef0c260154505820301860ddc26881570dc20f8c04b82e90655184e00181190c2603ac3b4c4f705851d860468a068ea31cec0618b3d06ed1cee08088f88b77023450342578f561e5446e424d8e7e280c353871f140a042c5058621140e283425585bb04ae022417e8117068a09341b1425780be28245028d791a26042c6d18a0b140e283425585bb1a52317c5c9823114061a4c2188b7f0b4637d44648e171aca378c39d82a707ba095c22483970f0a1e343f985df0ea202345034751868a18343f78c0107391cee2128a0c86c701dc1b187368d1b282c06182f507c6055c1bb8a5b02b5183630d8d1b0c5a34c43f687ab0ace142429d867f1c1e292c3ca88190c1a36446c188590d191ce629b84e48e2b19ec29d45218bfa078439b449193fe14842ea849101ad199e6f18667111a19fc29d8509095e1c0e3d7868f0dbf168c6f946cd9bce199a1bcc33106f10d566c78d9106060d541a687c68d531b342cb43ff9b2e0ffa34fcc1d14e51a5e3b08e0c8d1f267c3d64667933e37fa324cd891b3918b66c387a08c1b361c6ce443188621de22ecc7730ef116c621887768017002c3bb45778ee61dda2bace410ed1147e720851e8acf390c3b4454f9c861db229dce430a3d0bae42f82eb10c1141e1b581e10d1d13563048648896f18342a7448b9422283223ec6a70e7510be1c2869e884b1aa45034331866227fa1fcc4eb096d064e170819287230e4450543e9884a0aa61e483e884df27fc1ad853713fe0df46c78d91047a0d6c181884f018609bc1548647029624bc2c241e983d20f921cdc92d0e7e15d219dc119008e0892101ca0b08b6199a0bec1630349034602f8a0b0b460dfc6458a030d262e4c118843118be1de42cf86a71c2e23246b28de313fe300439f8621043e040c36b8c150892034408d811d15da07ec23e86bb1562390c24d85df088e2a744e98d1b093e080c2818b7f02fa188439f86a7042610bc2d882d116310aa66c78d910d9e215c316425789aa2aba068ca0b07ea116c068815702c908ae5058395102507a62688b2b05fd07662bb87e682cf169405f88b4827316943ac87e8811f131c13e83f880bf27fc39f85d90c42247c504853b045624dc02f808f13fe1cfc02f85d90456282409c8105147a09e4310879101ae28140368a0708aa247c27b853b03ba01542d9881d07361b1424583730a520a8415482c108ae174c42f408f8d9224543c182a314c2023c50584630d62169c2b38399099607640b38428827327fc02f8a0500da281c3dd853a80bf27fc39f85d90c42247c11582571412280c3538a0500aa023c22a805f113e1b7c08289c50676200422b857710be119439c88830efe174202fca051416116c4ff8a0300aa282439f86210d4e1e442ec80d7126e095c2838a051416116c4ff8a0300aa282439f86210d4e1e4449b85d9051e035c12b81e10ea21d6c59c813913fe280c02f8a0500aa282c0f087e30e7e176431080d7167201b45038a090a760e3c48f84f7103a116c35387910ede15ac21b84390ba61c340f441398b5a211c09c86a10c621c0c38a45078e6e0c6c13b85990d2e220c4378868811f1cfc31086a70f221e0c3f285a70a0e103c04782650a491c5650c854510de21a22e9c36b04890aa602a848b0f2211542e982a902c60624418871501ba0dda2a7c1a90a9e058c0f088da8d2f280c4ff85ad08d21fec350869702c618c41c488db13861bf2381ca0313621c0a40ec055031a0b8401b47bb94160c4c3dd47fb93fe14dc3fd47bb8b66077436c41e9811a18d40f487f08db723245c985030f4e322a29fca0302c214fa36cca0b0f76204c1b94167940620dc41e825d02cd14b636c86db0dc114065018c5f0d2614b225bc43f096e0d7c28044bd854e10041e040b1941628e425e80b0873b2e4c5768c1482870e740a141b586ea1f9c29981ed036a191a40bc8c917261642312c625148d15d643f8574902b223c1e147f590e6289c3fa46539152194a39dc73b167d20461bb8b030de90a2601180210c6d098e131826f13f90a0e141828913f9202600c801b0c6d200e0f088028a772834359853a900709dc47947f5942a0f723f7ca9d13a6073c645425b839202fc12d883c8fcb188441e85a70f05095e43b82568f1f11243c787848bf72a742fd8c148fbf10fc326470194061a9c2b987010ba11936494822486770cec32643059552116440183050692140a2d0ce430b411f6e1cc88a708511f5e22c8d6c8f87211c1bc427384e6))) (q (q (ReplayFast.packedGroup 6 0x94208acc010552274c6b2876b1406305462f8d1b1a620c146b68d830c921e546f1862d0fda103402a8a0d140e28240e681150cce109c6f98de7011e0f6c34481ad060606cc0d841db940e03141bb82a702b619e40bb8421078107366b28a030d2608c462f84310b3e126c2ef8c01081a1cfc5038de30552274c30d8d1b0c5a34c43f683051ada360c32487950cce379c3448d8f04de37cc30640d18c4203420d8c6c100060d5208dc2df11310346506802f140e03443dd8a0481a3282c50180d102362814503802f141a0c5418b82930d4e11340a3c055022e281c04483c7141a12ac39f871f008224b408586d7012e01dc1b5882d02120cf407588470f0e13dc3e68647052a0b5208dc02f1416281c5068a0500aa034418a83170526280c353844d0e7e1c7c085811b06520cb415380ff0a6a0ddc02086d701d61f640848039035e0574294411b805e282c02f8a07141a12ac5028d1318be2e4c1188a030d2610c450488c904a611240fd878d02162dfc496873f00aa034418a8317052635e422685a31bea0e146d18d651bc6300415485010236126c30d8d1b0bbe18b43f687ab028e09dc42382c70c322c0440c87951496383c2a784fd0a7619ec1588de70d12360c6b68aa91a6234a20a3c92d14061a9c39f871f00aa0c5418b8293141611341c284ab0e6e078427182f9058e14a436283310b2a051a0d0c92d14161cfc0618739028d046e4e987a7191504563168d830fda192412b40d194061a9c39f871f140a034408b82090dae0dac38640d1940a280c353873f0e3e00bc5038a0d03420454153811b1416017c50186a7070a1cfc59383f10982131c41680d0823714d441686d6822b017c50684ab06ba046c50587a510f624b402a8a030d4e1cfc38f8385092a06c413b8115028d06c602f8a0d09561cfc496887b092a0d7408d805514061a9c38f83850e6e07840a38119105a1b5a0d0c02f140a282c02f8a07141a12ac6898c5f172608c4501869308622324504810b16fe094c22483970f1a24b439f86a700aa35e438f85a31bea368c6b28de303420a9415383dd01fe14d41bb86d70082042408a8c8b182a1f8c0d880030e7e363c36783370baa1cea0d8c5fb13a62ac42508d1b0c36177c31688190fda1e543d58a4b1c1e153c27e853b0cf60ac46f386891b0635b45728c010a0506862128a0c828f282c2268a0904060ddc51c84d1000a108c38087c282370154505844d070a2c9c12884c1084620fc1634115941a13c40c9845281ff24b402a805f14061a9c39f871f141611341c28b2702ae0fc426084c707c603441b382e9022a020c08d814d0c8a13dc07580ff0d85046e2c28423107e223c0d881ae822b055c226829309f61cdc13b81470bca097c0d8888e81a3015436b832b023a046c07b888f0b0a1b0a017c02f0b4a2824445885e805f1b2401740418c421c7c2908114805f00bc5068a0b140e010418a86210e7e034404981db039903465068a0b005e132c0b0837f0c4224b422f89c10c3a0fc429a80c3008e0344310892d08be058439f879110621b2c32540d18bc220b4504805f140e2834020802f0216282c1bf8621125a117c30e80c307e218dc265816113822e4c11888c916fe094c22485b10a6a35e42d18df51c2e368c6b28de31a52034460082a914a6068426d87f30bbe1e743f687ab0ace13f429d867f1c1e292c3ca881915d6344c51f41db817602fc05e82130add073606e8a0483432ac42a58c8a805f281439f8a030d4e1c7c5038621125a042c10f802f078e022408b86d706d620b442f80eb09ee191416186470b9e115c16982d10c021f3416e8672805f188450280551416116c02f873f14061a9c38f8041141a0dfc50384ab03b60d7c1ae8329105a1b5c195811b0232025c07b82030186158c26886bb077607340d085b7096e15f4017852883b72e4c1188a090216094c22481fb125a317c50186930862017c39f86a70e3e281c0208d791416168c6fa86211c2e368c6b28de31a52344c3c681db0036202408c86ff0bbe03443ce87ed0f56159c27e853b0cfe383c525879510322bac51f8ab10a96322a0edcb9304622324504810b16fe094c22481fb18be280c3498431140e017c5068a0b06fe01045028d130f1a34a402a845b1af20c5418b85a31bea385c6d18d651bc6080c26884790c76126c51f85df03b60c8c1538d8f07ba1e743f685a115d61b4438b8701030e322c2fd89d283b7017c5058a03140e1cfc50684ab0c420dfc353871f0186076c0468a0683b713941dd81f30a490346001873f1b1e1b3c19285d5020203aa020ca0d14160dfc3108a0709561cfc496810b08be281406881610bc6177413c87070452187411581db04b622d406188c5008220a4105836906ce25e2068c621140a1cfc50186a70e3e03441868117105a1b5a186c0d10e7e18845028a030d4e1c7c1868119105a1b5a186c621125a2814501873f141a282c22f86a7140e12ac068835d06be1c7c1bf82030982131c416824c84bb280c504830d0e4e181c2fe42539802040a126c20300aa282c36b832b151e1a3407b82b707ae1adc1bb40d18e7e28343108a0b125a117c502805514061a9c50384ab0e3e082406886790702244c1bf8a09049a0234503424d868a093402a8621141624b422f810b0e7e0af4169841910be115c1db85cf0ea1) (ReplayFast.packedGroup 6 0x58c020803304ba0aba020c62106ee0a9c0d0400980b600bc5018043140a1cfc0208009005e010c0318a068083200c496805508aa16b408b8a09140626ec02a86b30e7e188438f80410622025c1b585d105ae0cc43ff405b805e280c39f8803005e280c0218a0b1412281c50280551376002403186b3085e1f8c2d6808300b6207429480890da9020e5018a0913761acc101848101121b52031ca03141226ec359818d030a14a404486d4801300bc501873f1006280c0178a0900862814503805f0d6610bc505811b0c06015422a87e3135200241b5810f1286046434680c3056e243429a86c308461612004ca070086282401786b3085e282c502811b00aa1f8c4d4873f001218843868208801334a4501802f1412010c5028a0b0d6610bc02a87e31af226ec22a870d10d221bc0048043141628240178a071406180c502810b0d6610bc08d829301060cfc3c382930106280c359873f06361d6c0c7847d1412017c4dd8455085e24b404484230daa261c48e80ff097202c4177861711f100262d685db0e0224b4062806302c61c5c02f8a0b0b46378c6fa8da3191623245c98a03005e28240858b7f04a6305428689d31aca08c422481fb0a021dac0218d131a3634c45548d6d1b0619243ca8a4b1c1e05c425085df0c5a1fb43d589bb18be1534359873f0c42160c044847d0eb61b544c3891d131a12e431582ed0c2218643448de7056219ec25784fd001227843ab8a5918021b6a04fc08106e10226359877501e6169c2204063941628240178a071406180c4dd8c27078a1fd41ee80c30e02056c0a9819b07c5010e01786b30e7e1b24310892d0e3e282c11a845f0c1e0e6445f845701e60f3c0218161140a015445a82af09b2206c3e981a50266061c09282b905fd010e310892d005e1acc11a88bf0c1e115c1e780f307321b24505845f0e7e1c7c5048a071406180c5028055055e136408c8117131e080c0318a05022e0464101811d00aa282c2418481098e1304346824d056e0f5c15c804304cd018e0318055056e0f5c15c80431219018e4fc868d00d204f418c80a10131010e0d28187075a06d2017ca090582281402a806304f200bc0498167131e0dac42f402f8086029435886af0392022402f8a070e7e28340178a0500c607741c284ab0e0e02dc11d84e704f2015422a8a070d72031417c84690d8a0884496809f00020a840da409f9352027c13c85ed097a048a052c043005e28341c28089140a1154503806303ba015413c86b90d8a24b4234816305f2031439f84ab0e0e13c40688a090c421c7c41e85d30cf227641bb8555049e10440f64043941a281c18a808900be00bc502806303ba09e402a8455070a12ac35c80c50a521b144d4881d008613dc1bb82a7125a0be402a873f0c42191c32284e50c5206e40a6840506d20d9c2f5409f8d8a281c4d48373103a010c27b8377054e056c0bb834f06960eec447814d0372057a044c05f140e28340178a0500c6077413c8385095606340c282930a522a4436282a508360a841288089005e063c39f805f140e283403181dd05260a941c284ab031a0614548841b0772053406b8251140a14a436282a10a6a1ef413c805508aa06f404f81c9047620c411085ed131e032c146409f831e1e442f688310442085a044c3770112059c4ac886080c7281439f8a030d4e018c1b5809f022e197c05281e10c421cda052ca03140a018c1b5809f00aa1a9c39f871f1285027e50186a70e7e027c0f082770c421cda04fca07141a029418b805f1406281402a802f08aa018c04f836b0d4e0e14255873f0cca1b142db871f0842243415383b8814b280c353873f014a078413b86210e6d029602f8a03140a0154017845500c6027c1b58a0d070a281c25586a70e7e1c7c0ed801d1219027e50186a7140a0154017845501a228341c28a0709561cfc0c784650f221a9c39f831b03c2017c5048439084602944ec85d304a21e1c12740639406018c39f8a0d005e2814353809f08aa18840a3409f822e281c255818d030a063c18d85290f2207843cf80e3030a008400f80190f320a4a031ca030d4e1cfc03181e104ee188439b406380c600bc0688a05141a281c18b83151412280c42f86a7013e1cb42e686fb10d20e24437887713b2190c40086fc813f0a4c5018a0905f2217c2d385a9138a1a9c39f8621125a02944ec838b08fa1cdc4348801049e1e5c3ad852d10de21dc50c84110c020bc419082c30662155a031ca030d4e1cfc03181e104ee188439b406381a2280c5028055005e115404f80a900c610dc017406385f2018c50489c50d4e1cfc21a871f163a0cea054c02f141a027c502805508aa017c1c28a07095602a40178437013d02a60628377054e056c0bb815302e60f04054409f940603443538a0500aa00bc22a8a0d140e12ac39f85cb0be2045400d8119015e281c0c2818f0f221b5c3cf836900ce026414986c5013e0a941c084d7068e07bc26940af94061a9c39f804100ce026423483d5013a02bc1114115940a015402f8a07005e115450683850956076c02f8a0d005e344c5048a05140e17c46bc85cb14061a4c353845501a22e4c11888c9070a368c255873f1aca06240c786ab06361194645877518022dfc3ad85a702e2040c154878f13a612842ef8d29022a23fc2118609014a19e412783770f0e)) (q (ReplayFast.packedGroup 6 0x3540e5433784ca0cda1a7c9bb14110d2e4dd8a088677017403087708673035c4ff433784da160c4ff433390f20212198c1030e85072e07d81f48237072c52e40d798962c4408d80d6865f021c08b80e8843703bc33741b3837606ca0bcc1ef043605e2196c3850a61095e5258256865709ec389432195360c82192c76b1a510c86689822286232394126430d89da1144544427f8b4e16a422b86690efa1c1212bc27f10ce095a041c3ff01050b4e13f825784ae0b4a058ca0b1bea168c05842db958235e46c142a1954e0b6a12fcd830d121b34381875713c209d4150825f09f90b4e29d84fc84c7344c163409f947e282c2d18df510fa027c13182d2813f28fc6b28a0b0b4637d43b5809e83db2a9c5758310813f21f4128830d0fda20240f6809e863720942c641a1834228320dbc819036e0ac20bcc179142d0c463f688190f2a027e5058df50b46027a186caeb06190b4e3d1818305620b4a058c86704fe095c05842d19b461e4c3b5825110321fb4168430d83062a540c982d2860b0024500430195da143c28e42f18a6a089a0d9c1b306ed0a363cb822484bf14ec12f828c85df0a2414182dd0c490bb654a82dd148d0bae51b881f05c5002e236800a85d3052429442e38e96198c2a4847285bb0a24404880c856320640c986910561085e10b81931b060d8202bc0570eae0f14513835b13c10b6e40c82d28107148c04142d5873e094c2248c0104550b463d5879505a10b4e3f68795013d0b465258267007a02c629d84fc810702c404142c78b7a1f5a041cde30105097e70586df0d2d027e525868f013d020e366870304ce020c27e409f84be00f404f40838a7600f404185a31be6219a158cd6515290aa63108a3a84af382c14641839af2095a058c5190f5e099c27e853b016200f207fc36b01fd0296500818301490a86708854e81073844041428d9c2219ea13fce0f0a9d00f67078082807700f401d42759bce1d8a137cd1d093d099e70b856684bf385c2ba425d961218b212bc4a90c5909462ef862c849f2c243ce424d89521e72115c2a914a5088e22c84f8842f2aa46b7421184da0994398405f80be28120a1c28509a9005e00b814283db07b43ca420b86fe080a104ca0304ea282c500881b112e14fc0c186d883f7116c388402f941637d42d187ab149635e401741f3941a229c36a41ed86b620620f4c2db0fd503465c983c501a1076e52c819a839b1f1448a41b784c61b3a0dac4a509821d020d8c8ab0c65068625284c30475066e3ae85be83272b3c32441878422317a0b8c70f10c5049e0938a08823723d408d415b980227fc6898a8514b20e9c4398b00828f312c6008c5f080e280c4ff88210dd904f627486ba826706ec235412793761022092c0c305c60dda091c93d065d047e6258c010792314c4ff83e909ea28dc47a8c4b0b8628dc08dc52f0fe904560e481c70cd5044e0e481c10c2901c648b8071022501d60a982f480e301d403881f481ff241429386a281ef0c042a240f38b022832071caeb0da20a24404880d146d036e1e883d3077d035e58885b9092d034609380da815f383c05740cb8d761d4a05bc8c7118502c62d18654815f1a3c19940a9972623241f440a584ee1d2204fc51f09f9022604287ca8107385c33f402f9c1e360c2a786890a12379c0174063925a1622021c4f70f9100ce1a5834f142d00264ff8033001201b450240339412002443580090066281402180dd017e2aca021ca05001227fc39f8033022e280c353871f0c421b5c1b58a76806700240198a0d0ab2156c45e84b28083078413b8736806727fc3648a050012282c46080330bba08a41bb8a7706d6254405f8ab2806728144ff86210e7e282450186a70f22282c22d80091182015453b836b0dae0cac08c811f012e03dc10180c304fe134450186a7141627fc310873f141221c4496839b122a00cc44484910c160af41f1849502c6055c408403385ae1b8c0208491034a0ce40674009801227fa017c2b10e29002600482c11411002601786b31412281c0218a050012018c01980bd04f2062422a859900aa1154246866b03ba020436285d310bd00ce359827900aa115450487750066119426c848d131e024c04a805a80c700bc0048a03141224b42a686b30c4222c43358801123a02044a3858f05d60e4a02fc48d00b71b14332404190da0de2019c5a7013d0026502805500861154504802f0d6610bc39f8a071416002413c816106b21e44019818907f21a942af805b12a206dc384836b06ce025c40281e88067010c0178a050012017c39f8a090d6610bc22a805514160d6413c8791116a05843ba853d0b4e0104019829280bf282c40d405b916a1f4c50580550406030c1bb84d1098a0bfc0d982bd0c990106505816100020ae41ba82ff0b9e030c06b883080671acc5048a0b08aa10bc3e985f307e2022428a40099416281402a804308aa00bc359873f1412280c4dd8009031202f413b87010066045c4a185fd055e0dac04b872d0e4e033c2c681af125a0cc2019c043005e281c02f8a0500120104021800900be00bc5038033140901065048a030c061acc217862104ee02f40c48a09140626ec505805508aa1acc39f85990fc616b402081bd0e12064c06b80970a521aa42e840339412280c30186b3085e09dc05e81891416015422a85690b32) (ReplayFast.packedGroup 6 0x12c4046806d0a4e14d435f87a70272022400a813f02a202fc1e7885f131e24143a682f3026a0d0427989d5013202740b5816903590546157808114161d32044ca01140a001c50180d508aa015429385350d7e1e9c09c89a9055e043c407859b03c2188439b808904da0a4c048815106ed02265008a05000e280c35f87a7027226a406a845500aa149c29a82af0102282c08781e1069e203c04b82bf0b3624b40b789a900aa0f1c4688091011a0dcc37284f7066e02220b7c33706ee054619d85c481ef14d41bb803901d5021e21e86b480bf24ac155405182a60cf2003ca0902a2282c04089b910be0dac5028007031e280422a805504f2263c049809500bd001e07b84ad038e0544505808100a227fc003808702de12044ac8860800f001c50285b2800f0e1402889ff000e28240a88a0b0102217c1b58a05065626e42568305071a071c500845500aa09e4036898f140e025404686c512e2149c0248377027e0c1c18584a3084a0d7c28b4051941226e418281511416020442f836b095a0e340c4816d140a28042d9845500aa09e42f980510d8a2cca0c4ca0902a2282c040885f140a0dac4dc8a010b66015413c892312e103de07b8189140103de00386d2809326a4024855d05ce03da0cac17714bd05be343865882a328140a88a070aa60c5c09f8a010b6609e417b4151940a27fc0368a0081ef03dc2f0414f90fa087209ec2650501049e5c98252818300644d585c10a8500160028a0080c705bc212402185561092005c00906d6222c38c8a04800b03044ff8063141a00144588621046900165048063141a34a40a8813d1aca0024625846d024e2e4c2c9852b13fe00843fa852f05120f141d383031af2368c060800b000a07240e08a0318be0d2c3fe81f31622378c26d86ff03da344c51f4005940a282c1e281510042030c0318a0d0012030409e8a07011a27fc3fa800514120994513862103fe05c40a783990469053e50582b708b609040fd83e31406058c3e04063940a054409e8a070012030413289ff00421fd40028a09144e0f140e78ae702e2053c3108062829f282c10480c308b60adc1bf8573029e18fc17f81630de504f60938a0500aa04f45068a09018202f44ff815100421fd40028c2718521a841d3892d14ee1b24438836b1112282c113845b056e13fc3fb87d10c72073411a84330732259412081fb0cee0744501413d941227fc5138c29184e1cd42a080c1024e02f40a880210fea09940dc8447078a073c3108a050332065c1b58227023a24b4364891314160e6406182b7040604f40ca41998ae61b2410441978a161bac3718a0b057a13440618196824f27fc0a880210fea309c6148a270e6a0f140938a04832f0dfc3274127941215c40108127141215c444585410af2179c37182bd14161344061845b04060f7c1bf8161032d049e0cc8a07054e12ec0468a090ae2222c0ce8a09141a222c093870d06690676501870d11e20cd40a981770bce1b8c50584d10ce9066650384bb011a282444580210e1a0cd42f386e3141613441054197941a0d2c5014151801227fc5138c29184e1cd41d383dd069220d45018151001228342568265039e01e43af8a09140a02f413b879f1116169442f415186960a4413b80bd022e2814113805506d605420cac19904c206540cb83e2833306640ce83e28483282c22d87d283a313744754151941218c416b40f78a4e14d2060c7a70182309c61489ff0d42289c39a869b074e2814132815103121b4c506834b08aa28240c480bd11de1afc2cb88bf117a1fe413b805508ae0c9c31885d101ee217a0a8ca03038209ca060c0c106d628142788a0d09de13ac0c489ff144e00246148c270e6a06e422383a704ca02f413b80550ad20d9c504862702c6285c0368a07011a2204501863105ae1b8c52b82990dea1cac42f40c1886a281420a82bd09e22834215843500120e9c0608a09057a28344ff88b103a226dc1f984bf048200840a887f5120a0a5a060ca0b07060adc15c80c107ba20d4501834b063e0bc2120c00904ca27fc1e283dd0692090438c829114050876625821c84e7062413942ab8686016405188f684b3186c57582dd15a108de505837f060a030c1f182b714920ddc0a588e0843b2a54177826282e308dc0b88a0284231d2c06b40839b060b6c04141f1825607c410e8a1682af040c3fe8ad1080e1d9c5bf4129940618146308c4b04621174116833081df035450040b5819a02d40fa40d580120354077846308b60aac50540ef8d7e002406a89ff0c4203bc12c821081df015400480d513fe188435f84bb011a24ac0e580ef034a07840948156855722c448d89fe84b318842d385a9088208d20abc621046903be05a80ee825322c445e88bf1416115c0ab82550e5e09640d740ef8012033425d81f481ab115402a86bf011a0d64258800701aa115402a80bf06c227fa06ac9ff06c2166c0408a0b02ae0e3c047835504da09ac13480ef090603541b140ef94160e3c0ab84b108aa0e4424380ef02520fec1fb83f5055619443c580e700522a7a1aac36506aa05921acc08d0d7e0d3c1ac835b097e154206ac0d501f619421b1c94f035a188c020435b88aa015435f89ff079e0d6a1b0c6bf079e0d6e0df80c50c4608421acc34f0d7e169c2d484410da907e60fc821086ab11c4241892a8397)))) (q (q (ReplayFast.packedGroup 6 0xb1c2de819303061e5404f40a193ce00f2048c1511415018e048806308ae006204fc511033101a65008a0500d10266594833d00eb05cc03a409588c6115448a892d13fd01a602a8067003227fc034845500da0252034c9ff00ce00643648068812b16cc50381dd0d8a149c1b5885e80d3282c1bf822880cf2814500805504ce006418281c7095a019c58b826d04ca0ddc29a87330126141c42f4067838e1b7202dca050a6a1dec35e401980322802024cb93119205d200cca0500aa282400c8c0108ee27fc1828c4b08ba16c43108da31a5228140248a0318be15ec09e829d1136067c6f184bf141637d42d1805b11d224b44d9810b10be21845038d6517262c2c5bf836b0f6603bc46480f50c6a0fa420382d503da263c26d87f300ce344c51f825900d200ac09b837301661d22034ca0508b624140608d7906060a8202dc87b10c10126024887b10c1012650289ff060a006402d80490c42133408981151416058422d88e91366217c11a8861140e0dac1cc87b3097618d44c78241034a17dc04981cb06ed012602d804906d6217a024c9ff060a181400c8c0108ee312c22e85b10092378c034857b10be3184116888b172623240948d7909b61fcc4ff8305189630046d18d291a2623a43648157013d01a600c89ff060a188450281f90cd6282c47489b3021608d44308a07131e0e6443d87b309761e0452e82bb012a090407b8373026e1d3202dc0f513fd0126310816e803328144ff806d140e12ec4ff830500b615ec504885f1116281403680190392113c503840f01ea280c1b5898f012a1e04503808d140a11540e186c500920bcc152813b067d016e504866b141627fc1828a0500da281c25d81f90032023422a89b30216217c2278861081e0dac07a8635131e016c1b5898f140a11540b0809503861b1406382930092072c0d7405b940603bc01d8067052601a40ae805a80d302640508293063206bc4f7846080cf281c04680b900d2019c02f403b940a0b7c3a64019803227fc502806d140e02343108a090bde113c085886110be103c1b5811701ea043c08680b90176024c03b8a03027a12ec31a899b067a00ec152831d0631099e31089fe84c31694399425f938a2102059c0b314b9030600d80c080bf017c19f425786de0db45a040f7817603da0a2c265060a051211dc26d0b6a03a2113c4d109961bda0adc15b14090856004871883fb00240fe4211914a17e2105c27b0619046e182811a84130ac4504407f80fe1ba2044c08907d9000e0e3800314f907ee18284de83e7073c001883a83db002419c41a7860a069a0e8cc4b04210666525803d8f56066401e81d109f905ee500800902f507a65008009189611b20e8c51f000614ea022c003008903be0778a0c8107000c04141cd8006095a0dcc34f141906b6001825e8163000c05841a380060b4a0d0c00305a1067600181a08333000c133402f800600ba079c00301e5065e1518a0c832b000c245418f8006208a0c4c003047505fe00182b282df1f74506416b800614c20b4c003085105460018564827f000c233413580062a42084ca1f141903e600187f081eb0f3c50640d5800610b2051c0030be10276001849c812322f4506408991722832040c0030ad901fe45d8a0c80c722fc5064045865a2832010c92b1619001e503808d0041000e1828003000e281c04684ad008a0eb40ea831713fe188411a892d0b3a25ec2d4840f03f21f3c1a2801312561e1c0518377034602e402c4045800601142d385a90b3a27fa022c0630392071c50181f903a6124c0038a07011a12b42078045084a004c4d4878700fe03bc502407f8a6a03a419986ad13fd018e1828003000e281c04684ad13fe1b2431082350f360a8c1cc897b117a22fc2318457081e07e40fb8a5d125605342b58045140e023431a8a0b095a0dcc4d48039065e1ad41bb80c3075e004c478848102a60f9a022ca07027e0a942124007800623a42d385a90882087c4ff4003940a28040018a0700da27fa001ca010f4e001c50186bf140a015422a84b10006074c4ff804501020f3c2db80f510790116500800308ea282a009c0630685000e4ff8a05140202340038a0301aa12c435f87a700aa11541a7806d027201141708b2505be1b1429489a900261d9c03f80970006001c5018a0514021e9c3b38013164a1afc09c808d01aa12c402a845506d60d9c341882d01f20424434808101d603a44f78a0b04d609a428d87530196254c31783cb0b0e107c2354003813a14d41bb810f055e000c0f0827d0102282c253808906760174185826b02fd022609a885d05f60af4305858b112607a2022ca05011213640408a0b008a04fc1c04045800e280c5008a05141201b404484d9125a18842d385a90b3602fc1b3836906d601140a880910025054608b892d011a1afc02a829306e61b94220870d09ee247443489830eca21bc193866104d60cdc40186470b5a1d6c5968214808b280450284d90102282c1c780bf06d602340038a0301aa12c40228a01140a136405f836b000e280c06a84b108aa0d3c18b8013012e03e43718151011a12c441680030b3602fc1a180e911f2201c136876882a30ddc33c404585260dcc022870d06ee21a415b89ef09020654327413594060d3c18d409d96520d040b9815305f502265008a05000e280c06a845500aa) (q (ReplayFast.packedGroup 6 0x2c1c2813f012a05ac25680a1140e0294132830513fe18840058385089624b4136816b012a04fc04f80bf1462169408e803d0c8a05341b38de31b4630042cd8b7f189611dc22e88c9172608ac58580a901ae322c2d88d130b3e047c250826904d61ec424c80350fda03cc62f84071af212b45038d65062a1c9419288190f2a00bc1638a01148e11d402a81fd0f52065429380f6814b0c54447868111aa052437781948143002c4ff806d1401027e13289ff0c4203cc1408a0281330764140409589da131c0bf40919896164408f887d05da098a030c04b05ea0174187806105ca039a045c2750345020e0a0816d05f500a63ca8029039900f627b853901d5008662582e3029d002e4ff803d00160084505400598022bb462f8c4b13fe291c0a3869d16fe00144f9403d800e00f432e8a08807b00f40414035941235e401a408385160ab449689fe80f327a44f885131462145a034c279041a263a024c5a5003100f600385a71565008600380211566169c2d48669043e27fa010ca09140227fc01e80210d92001c50283050092042c4358ab316fe2e4c4648069017e116c256837f04ca073c39587270cbe28cc10a8119012e080c11384d1019e08da034cc8b023d00f600383051896042c4358b7f17260e7c22e82530a562ac4645800503a211bc60a402193fe34a43648df51bc612b42d18c01182a368c6898a3f000e28243488d79060a312c23b845d0aee0c0434f852b0f1a126c18887ed10fa008401e8a4b0f2a206428287a31ac60a24404828305ba0d24085886b16fe23245c98c4b0dda17d46458c5f04ca073c0a2808a8043126c24c887d04460934010405987d61aea024c36b14ed010e3d182090f2900d6127825d0d221ee2016cd651af20942011ca0318c21b1a003ca0513fe001c005c063043d001e60a8a0113fe24b4600847700d2312c22e80071bc63594024863d043e042c5058df507322dfc2d183c90a3a14ac0058c8b04862ac40168023051209045048d791406317c18187fd05d60684694402d941227fc0348da3009224b431e8a0b1bea30040858b7f0792305428e800b191600b4090823d180211dc4ff8069189611740858b7f079214ac0058c8b1562090c003892d0c7a282c2d18df51b46378c6b28d7905822e4c08f84a1154e0c94010402d901a300423b8c4b08ba14ac5588243000e168c50384bb1bc635941ee837705c60e342508c5f1a261a7430d8499148e027a010c7ed0141002e4ff892d140e042c0248a0100d212ec04681cf04ca051405e8a09001627fc496863d141628240d3814d017a023401684bb03f6099410f83990c422454231810b04820fbc15b83e302c6008450187270e421cac147841307110086430887b066627bc01a80e4801700841bb80790016016407680850f0e010a02cca0709760234386833c8093042c60a8c0108ee0f143c48a0700d202346258b7f0a3a0164171804919161cf42d2826502320214430405993fe24b4503808d0106322c39e862104ca069c0a680590faa1c840804083982a27fc4968069010618844ff4083855a344c50480071416168c6fa8c0108ee312c22e83c50f1214ac2bb89ff16fe14740e884db0942368c6f18d650c36126404f82c1032101a60048a00805b099408d4007800e065c4ff4029960218643db400793fe281c01481a7029a01a42b58029140e069c0a6814504ca073c0168a01001212c404689ff0c42249c00380e9074203943228a050e4200d415680a5141501a6310892710f6194c0d8845710c100d60e780090962099403c81450a52014c015885f012a03fa014c9ff006a18840168927055a2ab448981b1073222a422b89ff0c42280409e8463141608e450384b1011a218443d808501ca00a442f836b140a015402d4029940e280400484b1011a072c1b280b5125618fc1f281d503a6095423f81ab084a00a4590405980b221ec430403593fe01a44ff86c913fe29845018a0102c2132c0048a07005a28140e384b1073222a445580910fb6059411484571412086c0398377006a217a034c6c9141500d61b5888b12a100b650289ff005a1b24505402d815a02fc016887b10c100b65038a01001212c4046802d062a01a449581f7006a02f44ff82a903c2020a01acb7f006a02640964035940e28040048069096202340fb802d062a116c39e80bd017e27fc01a8745015600b40348a010012281c258808d03ee0c5404c8021076a0cf2056c1d3017e281c258808d13520c5443082a512b102ae4d48635015602b44af40999402116c503808d00aa020c0838098810728044d48055015a1a6201aca0714020024573808d096224ac4ff86210e66084c0f08a03057600d2034c73d017a02fc50089ff0c4209b406980c905021ccc5bf8ba71406078426581611206196c5698035806a00740344035940200240f4822d156205ec26d8a030c0a312c60083c918c21ff451b84a10c6e058460a851d1af2282422d89ff0c42249c6b2865707ba012c38581a504de06f4575864b04a2175c30c88191402002462583c90ffa28dc60a8d130dce0b041638d291bea2e4c2708082805b280422d80bd017e281c258808d13fe188400980b904da0a043998a0303c205442658161006a0e5401640b9940200242128a07011a12c41da81f681230e6444f809081670dac42f409f9aca) (ReplayFast.packedGroup 6 0x1c0468021060a2a7c37781d3000612b4160885f04aa28141b58a0105f226a40278b2508aa072c1224021862a00143a28007070a0c140468003095a297449580f910be28141b589a9009e218420780850a6a1dec041805105f500165008005060a023400184ad03fe001c1c28023060a0234001800514ba12b40fb814d0041008e0f9818914120b0442f836b140a01540348a030c42084a010c315011a000c49686210c8a103c4d48524800b07240e7883c80070c146008477189611742d882651916000c0f18c75038e317c3aa8ab109b6280c0e4800b13fe378c6d18139140230545c9839d1a262324081849b0ffa0bac24c80430fda099c405800516fe16f404a806f03261e5401e8d29004201e46f18da304ca0c144ff8c8b1896300423b845d0006078c63a81c718be1d545588a010b62136c689849b1406072409c839d1726040c3fe82eb00861fb424c88c9182a099c00285bd012a002c03781930f2a00f44058b7f004634a401082cf0d9a1c0c5028d8f1b2208f45048d7910b21c5c1628057011501e66bc81ac8047281403c8a071b460c141328c8b13fe344c6258c0108ee117400181e318ea071c62f87551562280c0e48139073a2e4c08187fd05d612644648c1504ce00142de80950016280403781930f2a378c2d884db0936010c3f6802303ce09a413584ad141600bc04787250e9e223c340407993fe002c500806d140900f64ff803d140101be68982c71aca01b4502404380863594192802c8087002c0368a04807b002c6b2806d1409008e1328c8b060a312c600847708ba000c0f18c75038e317c3aa8ab1140627fc0e4826d02720e745c981030ffa0bac60a88c900462dfc0a3826f0b62136c2508a010912002c27681e704d209ac2568de31b4628146948b2508aa01b402a8a9b0642359433c821d005a056c0c9819b0fda1e5436687030162099c12d841d086e0104486846906ce036c20180359be60732011c59b10f22182001ca0504ca322c1828d291412008c03c82c11726000c46480350b362dfc60a802998be00a201ac26513fe027c31082808053051c010400384ca27fc04f80a11b46008c0148a071aca34a4689826519160c144ff8c010006282401e8ab1147e010c57581930f2a378c0058477189611742d8859f093600d43f68d791b0601e452c84ad071a13b4134826b04da02fc2cd8b7f1402015413c80dd04ce24b403786890d9a1c0c60a856101a237cc20681cc81431884140409f804601e41328c8b060a30046258d131a52280c630860500862964523809f0582282204fcb931192101c0858b7e804700a46b28a091a52099468983051802322c62580231a260c1460089ff04ca322c2568c4b013e18844ff409f847204f45bf80bf0b4a0f240548a4505d6027c43e8c5f152a28041c680dd0c6d008e5018043152a21f4011810305822e4a021c305095a0e340148a070016000c276826b0085027e62587fd05d6053a03cca09058201e462f8029140e368c6b2826519160c146008477189611742d88d130b3e27fc0018a09007a2ac424d8d29147e002c276838504d209ac13684ad1bc62e4c08187fd01c600b40c987ed0f2a099c20e892d0c82280402a806f1af206b2037c7250e9e0c0c30c8a17061604640dd806f058501e60148d65140e2824694800b000613b4182826b095a0e3402183050c0a344c1328c8b180200f45588a3f08ee312c22e85b10b3e09b43c9807910fa28dc133810b16fe0f2405480230eb2098203ccd791b46066c00584ed04d209ac6f18aeb006a085c3f686cd083a06b43818d8f0e4a100c0e68df3031e201419185c6808718dc03c8353049500f61828c4b08ee1174295810305822e4a014c00b13fe01b450040219a26312c52c82dd02b5000e694803d04ca0c1450482c10006002c1c28305095a19040a584170846194407d80cd129d000e6f18da3013e30045c98c4b08ee1174464810b16fe08ac58589ff07d2035c64585b11a26167c08f84a11aca0c9401687ed1be635e443e80a10f5600a44398de31b46027c1828c0104ca002c1c28a0905822e4c625847708ba23240858b7f04562c2c4ff83e901ae322c2d88d130b3e047c2508d6509320c9401687ed007a37cc05087ab10fa24b413384ad013a13446bc826b04da00a41618533059a000c1338a0b13fe04f42f485a70de21e5c22b85c90285000e5018043060a3004132800b070a28241608b930206042c585809f1aca12b404e8d1313fe322c1358c4b1b46280c630870b0006132403c802103b5010e00184c900f2010c0e640299b4606dc01440a184ca322c1828a09058223245c9810b16fe3004585811f1a2621f46f18da3013e312c23b845d045627fc1f480d70b62167c2508d65064a00b43f6803d141635e42568e051c0e086c47e88fb08162c0430c81b706922a543ca81ad14b2064460a409f801627fc0368a00812b312c3d182ef044500f600589ff007a01b4500403d80160e14503816b095a027401e83cd013e002c1c2816b140e0c5c18a84ad013a00f41ed83d9027e112c04a8269111e0d9c2ae800b070a108c480409f862e0e142c287bf070a23542c286ef05d100f6134800b070a04fc04a816b007a002c170809f001627fc0368a00813f281c2948475140100f601e80a1140e1e2c194843d07d60ef201ec26904d6))) (q (q (ReplayFast.packedGroup 6 0x2804016800708aa13dc5038305011a12b4000887b01c224ac386868b120a00fc2e04013805a001c0188a01031a13dc0128039005600f40e481c708f6280c009887b140200b40038a07011a27fc0008937070a12b431085ab0fc220e405b886105b2235c22b815f13f603f414a81810405004e4ff802d000e00c42788a01031a00ac01c8025004e281c0078455007a07240e38a03027211ec27b808d095a000419f8343002618843c3802f0b56007c08b8077009e01043cf403d940200b40038455140e0c1404684ad000200f4500802d000e281c182808d000212b407081f715ce24ac1da809b068e0ddc0a981730b5d00f619f834300260ed4336865106ee00d607d80cd035100c60008a01005a001c22a8385031a00ac21d83b1004e281c0468025095a0b0401a802d000e28040c6802b004a009c1c28a0708aa00f40e38a03000210ec1d883a50766042c4ff8621011a00e41bd84ad08fe077c018802d000e0c141608a0108aa12b4070882d0a4e01c40174031867a00c400083b1005a001c21f8a07011a12b419e8173005e121413482fc8063241442f85a7000a00c201ec001140200b40038455070a10ec1d8843f076624c44ff862109ee281c182808d126e12b441389690ca204bc0b480e10c8a0cf446b866d02f21f343148971061207c201ac347067e03540f7835d105a20fc33c890c80630f9c0e38a03005a281c15e81530c020d5c017c1c7140607244ff802d000e0e14500800103d60ddc0828211018a115c12a402d93fe2804005806d140900a609e80671405008613284f1070a0082011c5ff07850086182808d14ba03e2002c00115c21ca2001ca59059d00064ff8001140e002c502806d140100065028001001601b45004001941200142cd8305017e001c1c2808d000612b400081ff03ee24ac0a68021008a062402f84e709a221ec1ae8023140600a45058621125a10744de853501da13dc3e487cb05b2057c3228787052a1c7438d809b077a158c0b8805900621be437b812b056a18c2014c0231406000418284ad0006001405f808d0b36008402f835d000e0624268804509ce07dc0a6892b03fe16942d385a9070a1074215843513b2050c5008a050cf21e5c16480550a6a0894386878703e224140eb83bc804700142cd85a5060a0004001808d03fe001c2568021031202fc02f835d008a139c2768a5d03ba08341028a0f140a1e7c22186c501b219e2010c0050b362dfc1cf85a5024e11242d88305189614ac0008c01161602a406b84db011a000c52e84ad125607fc4648b93000e35946f18da3062a0c5c2948d790e46344c181849b154e1fb40108d830d12008c11980f1081a322c08f861b10321e5434781cd062637ca011c003060a023425680011256001452e85290e460c0c6d18d790042378c2cd8b7f073e169409384490b62312c2958c01161602a406b84db1a26126c6b28aa70fda23245c98023000e1e9c50040239916047c30d88190f2a06b40144021800e008464587a71401008600285a50b360c1404680031a2629742948723000e3004256892b03fe23245c98b7f017e0e146b28c4b023e0b1c01084ed09ce28040268023023e0b1c30281471829008e523840718c2317c11784b5041e238c2f682a7023a100444783c080430c1408f82c71802312c04e8021080e291c3028147182900860c38c60800300142cd8b7f073e169409384490b620c14625852b11922e4c6b2808d0006378c6d181cf038e074c3c28c8b18be123c08f8001094214a46bc87231a26186c01687ed00460c0c40c87950042024469440218b4a23245c9859b16fe378c1828da3005206b2000c0050b3602fc0468003095a00044f780850a6a008a000c0050b4a28040118021084a0d741af808d095a0d0405f8007070a000463a8c770492079411f83b90776111401e8a0480030c144968621000a166c5bf85a51726344c6f18da3024e312c1cf84490a561e1450081cf191616c4247849b038e317c3fe8c15102e11cc02187ed180235944648147058e186c0c9879500460084212835d06be023425683411406072405f8007070a000c00081770a6a03b427b82d9069201ac16786cd0e0602c44ec8a05024615fc48e894704ae00f41dc814d0c8a1d1c0888d7903590006182842506ba023425683411b46166c5bf85a5024e312c1cf84490a561e146b28d13039e322c0e38c5f0ffa280440b84730c36064c3ca8a030b4e16a400383851c0a0eec1e0814d083a108c20b80a303de35e441f8d830002378c3478a01011a000c6d18723009a0c0c234802f0d120f6c01a4001953e00040a18a0b0f4a2812014cc151a5200a201eca0100aa08040bb8305011a000c256843d083a108c1d1883f014624342d681f5026205e2011ca01060a07540038385011a000c256814b016a072c1b2803d059616145168293082e06a2010c0050b3602fc04680030f0e0a9c29a80ed09ee24b43e440058046074c25680070042001454c808d04aa00f4430804f8f6a25644f782a50a6a26a411d403d94020e14182808d000612b40a58365037e0b2c0268a9e80470c142568021000a1d14001808d14ba21843da895900be0a944d44021860a001c0468003095a0c5418b8021091201cc52e892b0a52217c3778a0506d61b144d4804f0b2a0ddc21585268043282418a80051532) (ReplayFast.packedGroup 5 0x4031401f800206e200bc001015d005600082868027000403f401180020222007c0010cd5003600086d4800f000408440058af600065028001001a00b40038a07039e0082000ca01005a001c22a8a07060a02340068385095a003c05f85a500aa004c294801f001a00b4503800f0026169c2d48007070a004400a8195086a27fc500800f060a00b4003800d140e004c29485a90b4e00440e28a09000a282c1c28015032a13b427380bf00f6025c0ea807d00aa115404684ad0002005c1d882a7076a0ea4328812f004604cc1bb84370069008e0168a07000e27fc0028a0b036a02342568a0101961e2c1b38343031625c200bc02d140e001c0da8385060a12b404084d11402015422a808d000210941ae801702960eac1d98023003a04cc06580df157a09c40be86f280472804016800708aa12b41bb8678803f280c0e38135162e037410581dd033a020427383730d8a0a9414f842506ee14d41ae85ed0a2e08840dd8828802f04bc4028814802300340168a070a5227fc00383730d8a0a940088a09000a282a009c02d000e000450083b708ea115c50581051411003e085802d140e02340068007095a2804009800f001a00b4503800714020614294808d095a005c54f82a512b2218200bc00f001a00b45038007140206141c2843701f1004e50181c30a5207741b982a512b22182007c01313fe000449b8a01005a001c22a8a07060a02340068385095a003c59282df002e00b40038013001e2c9450389ff0536099c10940178a521b1404083ad1412005c4308adb0ca221ec4ac899b13de04f401a87870cda187c1bb8005135202cc47c8a0b00c20f5c4af401380aa2802007c02d140e0c14046800d13fe12b40098529001e005c56d86210279005e2568001076a25644304013940200b40038a07060a02344ff8385095a074c0a48475002e240414d8a5d0ca2282c0b182130c3e2824500802d000e11544ff8001020a02644e282850d0a174405981e1048e1992007c02d140e023400684ad0a520dcc152895910c10036016800714022814029818d0026003400786c5006d004e5048a05005a001c1c28305140e02340128039005628041bd89ff095a000422a803109ce13b4009848908f2007c01183b3076210f4328812f067a00cc3368207014e080c447895d000a0d344828b1d04bd008e0168007140200ac0138305140e11540188013003e11e424484f7011a00e44ff84ad00021884085802f005a281c182808d13fe000449b8007070a12b41368645029a0d441f08023054e0ea4014845712b609fa017c1f712560cbc07483b506ee1dec19e86708047008c19e401f8912)) (q (ReplayFast.packedGroup 4 0x340028a03140a0074503808d097627fc00380031be6058400d800b06fa115400f8125099e13141bb8a090026008c02a8279017e16a42d384570e521e5c4de80870fbd003626c800d0cfa016a007ca0b00ca05841be80c30cae0ddc10183e302962c5c26284cf057207d40ac8219135209ac0d98a8c800f2824009800b08aa0014501800902aa052c58b86950392070400884570a79000e5048013140a007c00e8a0700aa002c22a801b06ee0a9c0018de3002a0414003845710f6136403a88f0800734a400d8a09060635e468980051726002400e8c01025228fc6b28a05003e18dc57588191b461e545258d79003a3594689800518c200246258a030c0a17645c9823108ba08b43c68c010252126c00d8a0906062a9c6d187ed140a09e446480190216003c0b3815716fe1cac31b840d10fa101c6458017152a291c0018866803f01540028a0304f2024c0b38024803b2814005806d13fd006e5048a050096006c50580051406008c00989b904f2046400c80bf051a115a00dc001000a280c00581c3003a006c08c8047001a0dac50284d90be602fc2cd801f03862814362844d007201741c382b91299007e38680e6801b0014501800b0bc226a401d4005800a007c010800c804b13644c7400180020122011c0010a8d006600080188043) (ReplayFast.packedGroup 1 0x28040008005140609e400d80090016070c5028455003a281c04684bb003e003c502801d140e001450184bb13fe023402a800b08aa070c00380031be6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080464000800400000000000000000200440100000201000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080464000800400000000000000000200440100000201000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080464000800400000000000000000200440100000201000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 76, 86, 90, 101, 174, 187, 202, 205, 206, 210, 219, 235, 250] 0x4000800080464000800400000000000000000200440100000201000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
