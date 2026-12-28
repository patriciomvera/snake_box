import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19231c44849)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x110a1f)) (.fork (leaf 0x10f19b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14624c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ca38c32863)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1f23846c8d7)) (.fork (leaf 0xfe1dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f418821) (leaf 0x60040)) (.fork (leaf 0x1622a453829) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1e234464851)) (.fork (leaf 0xe21b434831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15229451885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17e2dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ae2644b817) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xca58d240)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e23c44887) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x1762cc51893) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f236464859)) (.fork (leaf 0x1f21e434859) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x10a20c02803)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15369f53c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788e1)) (.fork (leaf 0x15229c51887) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19a27446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb8569236)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219424829) (leaf 0xd159b244)) (leaf 0x3883906a0cc18a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1da1f43886d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411822042804) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29446885)) (.fork (leaf 0x1762d459893) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc3a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7c078)) (.fork (leaf 0x1622a444829) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc057923a)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ae35469853)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19626c4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb55632c4)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x820f41081d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1f23d46c879)) (.fork (leaf 0x13225c4a819) (leaf 0x124641274))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xcdd94242)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c2344678c9)) (.fork (leaf 0x108a0f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a454869)) (.fork (leaf 0x15226444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1847012aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11d633270))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc6d8630a)) (leaf 0x1fe2fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1be35c698c7)) (.fork (leaf 0x10a175) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2a453887) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1622444788d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbad6e238)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf21a42c849)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x123896)) (leaf 0x1ae32463887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 3 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1d234464849)) (.fork (leaf 0xfa1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13a26c4681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1de39c718c7)) (.fork (leaf 0x12a22442883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23646b899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x6604c)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe57523a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x10e1d1)) (.fork (leaf 0x1e21c428831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c4688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb3d60234)) (.fork (leaf 0x16e29c4b837) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13225c0c817)) (.fork (leaf 0x1622b45588d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1c43782f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15222443885) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023fc708df)) (.fork (leaf 0x1ea2d459835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x9a11406805)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744a885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15e2a453827) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c2d6)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xa213424845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xd259d338)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc59833) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11e88c)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1e43a855) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ca2b452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a24446885) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11b806)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x122814)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc34831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226448889) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x112a23)) (.fork (leaf 0x16e27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19431825) (leaf 0x120810)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x42004)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23b468871)) (.fork (leaf 0x340580a012223044010) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b454891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17626c4981b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246)) (leaf 0x19231c43847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1a232462889)) (.fork (leaf 0xfa1c43686b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1161fb)) (.fork (leaf 0x11519b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1d239c718a7)) (.fork (leaf 0x14621c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1e2304588a9) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xc3)) (.fork (leaf 0x15229c44829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e238468851)) (.fork (leaf 0xe21a428831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a29451885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x111189) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a804)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1322540c815)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e25c49817) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 3 1 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1c437867) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d2394648a9)) (.fork (leaf 0x14e25c47887) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x10d1b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9211404805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a2344280d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb8d6a2d2)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128649490))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xd1d9c336)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a87d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c236464899)) (.fork (leaf 0xf21dc34859) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22a444829) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc157b2f4)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2b452885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xb65652c8)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1da2b45288d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023e46c879)) (.fork (leaf 0x13225c44819) (leaf 0x124e42482))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xced96242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc36831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1922a444885) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x119882)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423807) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x10d1f7)) (.fork (leaf 0x10e195) (leaf 0x11de34466))) (.fork (.fork (leaf 0xda19431825) (leaf 0xc7d8830e)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1e43b857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e4708c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23bc68871)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbb56f2dc)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe21b42884d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd45a1246)) (leaf 0x1ce32463887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 3 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x18a25446885) (leaf 0x130830))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19231444885)) (.fork (leaf 0x16e2d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23846c8d5)) (.fork (leaf 0x10c177) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x73)) (.fork (leaf 0x1d22a452829) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1121d1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb45612c0)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1151df)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xccd92242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1922a444887) (leaf 0x106605408))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a25442815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc5d84306)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x15e27c4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11c808)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x19231c24847)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b494))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xd2d9e33a)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1a23346588d)) (.fork (leaf 0x1de1c43786b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1f23c4748e5)) (.fork (leaf 0x11e22443883) (leaf 0x131832))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16e2cc51833) (leaf 0x17d6f32a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e43a869) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10815f) (leaf 0xc257d23c)) (leaf 0x1fe3045f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215424819) (leaf 0xb7567236)) (.fork (leaf 0x17e2ec5989b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x16e2cc1b833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a819) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd0599244)) (leaf 0x1aa33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 89, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1c234464891)) (.fork (leaf 0xe21bc28831) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a44c889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ee2dc59897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1181f7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc958b240)) (leaf 0x2023045f841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e234458871)) (.fork (leaf 0x1a626c4a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23643c859)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246)) (leaf 0x1a232463849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d2344648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141fb)) (.fork (leaf 0x11419b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c718c7)) (.fork (leaf 0x14621441803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ce38c33863)) (.fork (leaf 0x1e22c456831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x43)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a626c4b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1e238468891)) (.fork (leaf 0x1e21c436831) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb355f2bc)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x420740c815)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e25c49887) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcad8e240)) (leaf 0x400608be1782c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1c2364688c9)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x3205404805)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc3d8023c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d432855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc708c1)) (.fork (leaf 0x15229c51827) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19a2b446885) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb85692d0)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x820fc1e83b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xd1d9c244)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 2 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1da1c43684d) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3105209411821441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1d232454889)) (.fork (leaf 0x1762d459833) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225449885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1b635469853)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15229442825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15a2744688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb5d642c6)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023e474879)) (.fork (leaf 0x1b22644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xce595242)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e2384688cf)) (.fork (leaf 0xe21bc36851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19226444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x119802)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc758730c)) (leaf 0x37c3f85f8ba16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1e43b867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229c43827) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x114a27)) (.fork (leaf 0x1a22444788d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbb56f238)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19a32c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd3da0246)) (leaf 0x1ae32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 3 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1a232444849)) (.fork (leaf 0xfa1c436865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023f47d87d)) (.fork (leaf 0x13a2544681d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23444885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15229444885)) (.fork (leaf 0x16e2d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x108177) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x70060)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbed7623a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1101d1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15623c4688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb4561234)) (.fork (leaf 0x1ee2dc53837) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a879)) (.fork (leaf 0x16e25c43817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x121892)) (leaf 0x400608be1782e0580a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 100 [104, 68, 36] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1be33c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15226444887) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023e4788e9)) (.fork (leaf 0x1ea2d452895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b634c6589b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x6a0940a805)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744a885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1942a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e2a453887) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x13e2444780f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xba56d2d8)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xd2d9e244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 2 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105209411822042882) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2cc51893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23846c859)) (.fork (leaf 0xf21d434859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a25449885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc1d7c23c)) (leaf 0x1fe3045f8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1e43a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29442825) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b886)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x13225444819) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x122894)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c437869) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb155b2b4)) (.fork (leaf 0x16e2cc53837) (leaf 0x188709610))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1141f7)) (.fork (leaf 0x16e2644b887) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x120890)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc33837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x4e01c)) (.fork (leaf 0x1d22a4538a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1e23a468871)) (.fork (leaf 0x1a625c4a893) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbc571238)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd4da2342)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x11a22442883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf21d434865)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1b235c64899)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x18210418821) (leaf 0x64048)) (.fork (leaf 0x1d22a453829) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a62cc4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x113189) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11a884)) (.fork (leaf 0x1ee2dc53897) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3846f85f)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a2540e815)) (.fork (leaf 0x1131ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xcbd90240)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1c43784f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e4708d9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x180efa2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11221404805)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc458123c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb956b2d4)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13a26c4988b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xd259d244)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 2 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c43786b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47687d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c236464859)) (.fork (leaf 0x1f21e43b869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1161f5)) (.fork (leaf 0x13a25449885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e80c)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1e43a865) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb6d662ca)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfa1d43685d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe21a418829)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23a46c879)) (.fork (leaf 0x1b22644b819) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xcf597242)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e2384688cd)) (.fork (leaf 0x1e21c43786d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15222442809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb0559232)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1111f7)) (.fork (leaf 0x16e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc8589310)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1e43b837) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x2023c4708c1)) (.fork (leaf 0x1ce2dc53887) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c476871)) (.fork (leaf 0x1a22c44888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbbd70238)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd45a1340)) (leaf 0x1ce32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1c43684d) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a2944a885) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a25446885)) (.fork (leaf 0x1762d4598a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc3a869) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x115623444))) (.fork (.fork (leaf 0x10915d) (leaf 0xbfd7823a)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1131d1)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15626c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4d622c2)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec3685d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d474879)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 4 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1fc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a464869)) (.fork (leaf 0x15224444885) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0xb21240c809)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc6585308)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b235c69897)) (.fork (leaf 0x108175) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f4708c1)) (.fork (leaf 0x16e2a453827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe3bc738af)) (.fork (leaf 0x12223c46889) (leaf 0x110619268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11c888)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe21a428849)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x123816)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e23c44887) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107151) (leaf 0x2023fc608bf)) (.fork (leaf 0x16e2cc49833) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1f236464899)) (.fork (leaf 0x1f21e43a859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1b235469895)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3b46686d)) (.fork (leaf 0x15a27446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b226444819) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244)) (leaf 0x19a31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1c234464851)) (.fork (leaf 0x1e21c437831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb255d2b8)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa212423845) (leaf 0x3205c0a813)) (.fork (leaf 0x1762ac5188b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e2644b817) (leaf 0x139842))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc9d8c240)) (leaf 0x400608bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5d03a)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a625449883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1e2304588ad) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10f1fb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xd55a3344)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49605181259832049661b8125984604966108125974204965d98125978604965e9812597d20496601812597c604965f2812597b204965ed812597a204965e08125976204965cf8125972e04965cc8125824a092e3038a7a8147005c051c23f01470924051c2430147091c051c24101470914051c0270147028c125c0e104972f9c125cb7704973004125cb8d0497306c125cba104972ff4125cbb304972f8c125cbc317a5005e00b824b848a2f5200bc017049709045e24017848e005e00b8bb4848f090c123c2471749090e121824b84922e3a121c23f0487090c5be423f847a08fe11f8b60847b2d6411ec1ef16b503860708c08802b005411ec245047b090411ec017047b091c11ec249047b090c11ecc1d047b307c11ecc09047b009c11ecc01047b028c11ecbe7047b2f5411ecbc5047b2ed411ecba5047b2e3c11ecb7b01c32db4070cab116dd028e60480a397b2028e5628bda804f3024013cbef004f2b245f84015804e00561238015802e00561228015848200561248015847e00566028015980e00565f7801597e200560518015971e00565d28015976a00565e2801597aa00565f3801597d200565ec801597a600565e18015976600565d08015971a005600a80e196c203865bb80e181c22db200acb59002b00545ad40a38486028e11f80a396f6028e5be80a396de028e5b080a381462d6a013c23d004f0914013c241004f005c013c247004f0924013c243004f08fc013c23b004f2fac013cbed004f2f64013cbd5004f2f14013cbb5004f2e8c013cba5004f2e5c013cb8f004f2dec013cb7d004f2db4013cb63004f009c125cb451695091e1248247848e2e42124cb85049307c45c3423d848a08f611e8bd6848b2f24122c003179508f6120823d847a2f1a120cbb9048307d45dd423d802e08f611e8bb6802f092c00bc247002f2e9c00bcba9002f2e5c00bcb91002f2e1400bc017170d08f611e824184962eaa11ec241047b08f45ca4241848a09061208b82848b0924122c24516d5092612a824984922d5a12acf5b04ab3d645a1424b847a092e1238b92847b090411ec23d17010906122824184822da2122c249048b09145aa42499eb209267ab8b40848f08f4123c24316fd08f6120823d847a2d9a120c245048309045a942459eae09167aa8b3e848708f4121c23f16c908f6120823d847a2d42120cf5504833d4c59e423f847a08fe11d8b4e847b3d4c11ecf51167508ee7a8823b9e9e2ce211ac2351e1908e611a8f0a846f3c2411aca8d1e0d002e0058dca8467002c6e442318016371a117c00b1b8908b60058dc284573704005ca831b7d0026004800b960a002a114c00904532c0c00540078012001e580800a800b0014003cafb000d089e002822795f2001a112c005044b2bdc00342178012085e569800a80070014001cac1000d00060008003957a000a107c001041f2aec00142038002080e55c800283eb00040facab7000507c600081f19566000a0f7c00103df2ab400141ed951e07b65428a9e83d72a340f5ca83153907a654281e9951e2a6a0f3ca8303cf2a3454c41df927e002a0edc93b0015075649b800a83a724d400541cb9222002a0e4c90f0015071e486800a8387242c00541c19212002a0dfc907001506de482800a8363240400541af91f2002a0d4c8f70015069e478800a834b23bc00541a38016068e47680088343002c0d0c8eb0011067e005819f91d200220cec00b033b239c004419b8016066e4728008833322b400341979156001a0c9c8a9000d06464538006831b21ec003418b90ee001a0c4c875000d061e4398006830b21c4003417b90de001a0bac86d000d05c6435800682df21a4003415f90ca001a0adc863000d0566430800682af21740034155800e055642d800482a7001c0a9c85900090546003815190ae00120a7c007029f2154002414d800e053642980048297001c0a5c851000905264168002828720a4001413f904e000a09ec825000504ee378800282731bbc00141338dda000a096c6eb0005049e3748002824718e400541218c6e002a08fc63100150476317800a823718a400541178c4a000a08ac6230005044630f8002821b1874001410b8b1a001a084c58b000d04162c4800681f7161c00340f58b0a001a077c583000d03a62c0800681bf15fc00340dd8afa001a06dc57b000d03662bb800281af15cc00140cf8ae2000a066c551000503262a780028177152400140b98a42000a051c51f0005026e1fe800881330fe4004409787ee002204ac3c70011024e1e2800881230f04004408f877e0022046c3af0011022e004808b8756002a044c00901130e8c00540878012021e1d0800a810b0dec002408386f20012040c377000901e61ba800480e70dcc002407186e20012037c36f000901b61b6800480d70dac002406986d20012033c351000901961a5800480c70d14002405d8686001202dc33f00090166196800480af001402bc329000d013e002804f864a001a026c005009b0c8c003404b800a012e1908006808f06a4000404583460002021c15b001101060ab8008807f0554004403d829a002201dc149001100e609e8000805b026c002402b81320012014c095000900960498004804702440024021811e001200fc08b0009005e0338000802b0114000401180820002007c0390001) (ReplayFast.packedGroup 6 0x27c08344378fd210de3f883ee886b221c21ac89103d110be545842f91b610be0b788d6883f107c217c9af14f90bce1798a8882ff05fc0f5442d8c2e29ea212c35f03cd108e04f84218162079a20fc47f152104d609a8a7a882b016420a441d81fe10765518102843b087453e441b894a2a4220cc6470dad10565448415854a0bca200ca9308030984200c477063d0ffe44583ff90fe07a21feca7b07fb184c1fecb0f0c2104ae545812b9076235a055c12b14f50276055809d813a079a1fdca7d07f71c1c1fdc7a50ea90fe602a80fc87ef09841fbc26307ef2a4c1fbca7f07ef27ac52743f595020fd60d5828e87e7235c545421b843629f21f8c96d07e325c40f643ef8bc60fbe2f68a9687d729ec1f5c38d07d707a41f5c5e90c250cee32f833a87c304441f0c8b9152d0f762a983dd8ab62a5a1edc56707b7257436b43d590760f5641f844a87a72a041e9c6ff0f7d0f4654588d6879b06d41e6c6f705110f2e188844a879309a41e4c38f07931c1c53f43c7872211421e2ca8b078b20bc1e2c8b911bd0c7653e831d863a1d521e1c44f07870dcc1e1c1b50d2d086610c8a7c87830e44229403394f200ce5548033806629e21d8c3b11ce10efe1d88e6e875f0ebc76643bd875e3b3a1ddc3b11ce50ee61d88e74876f0ebc76843b594f60ece2f88610876339ac1d8c2271cd90ebe76483af84523b2a1d6ca7d075b098410c434f8d660d3a1d5c261075729f41d5c261075709a41d5ca7f07571c1c3a9436d86da3a221d4c36d1d0d0e9e1b68e8a874b0db474643a39de20e8e2158ef287431e241d0c78f07431e441d0ca7d07432a4c1d0c47704310e7e53d839f8c1a0e7e308839f82be0e7e06e81e8873b29ec1cec38d073b07a41cec5e90c1d0e6e00383bc8723107c1c8c41703d50e3e3c08a7e871b16641c6c5af03d108861108a7c86fb08941bec45906790dee36b837b8dc20dee0ea834e86f3116c0f9436b95260dae27a836b86d60de620f81ea86ef17cc53f43758c2229ea1b9c45306e72b5c22742cb85962a1a1b8c83511ad0d7636b835d8dc20d760ea835d92b607b21aac35d06ab0d540f3436f8f2e1f1a0e7ca7f039f29f40e7c719039d05f6337817d82fa29f21b6ce8306db0014742436b89ea0dae04b84f886d3103c179436592ba286a1abc8bf03d10d465268a92869f1aac0f6434d8ac2207a02ac055069b14dc53c434b92be0d2e2098a88869311441a4caf508990d1e0c4834581b607a21a1ca7d06871d541a1c74f06871c2c1a0c18903d10cfe45981e8863b0c7419dc66d03d90ce635683398d6e07b219bc83f15150cd61c5833591ae0cd641a8a88866702a40f9433187ca0cc61f3832f8a7a1a5a196c56715110cae05780fc8653236454543278c960c9e31e81ec864b12dc192c9f915250c8e53f832393e20c8e2fe8780864313ec549431f89f22a4a18eca7d063b197c18ec7090ea90c563df8a8086271efc540430f95020c3e0d6828e86173d347ae400180023912184c0011c850c1e0008e40860b000471f4303800238f2051c0a31a150c060518d0885ff028c68342fb8146341217ac0a31a050bc60518d00802b005464d4247848e320a175c24719010b8e1238c7e85bb091c63e42d3848e31ea101c20318c10b3e1018c5e859b080c62e42c98406316a163c20318b1005e00b8c4e858b005c6264243848630c2161c243185d08fe11f8bfa858308fc5fc40b381662f7a15fc0b317b909161228bce857b09145e6424184822efa15dc241177904960928bae84ab09545ce42b984aa2e6a124c24917150ad61248b88847b08f45af42b3847a2d7211dc23b16990ac611d8b4a855f3d3c59b42ad951e27ea154ca8f13290a7e54287e2853b2a3424441cf951a073a14ac7c7150100de01b8a78843f087c53e42918cba0a4633381ec84ff2a0413fc24d051909c60688271815209c61ac810284df29fc137c5f104df27c43be426d950a09b653c826d951209b615587e084d7198c135c67503d9099645f887c84bf0a64162425d93d6287a12dc41d04b710940f540019c7200060008e3a814733f4051c20f19fd005e1218017986a005e00b80a284b3034c12cc0d504b329f412cc1e704b3173412bc22503d1090e11f82438486095a00bc243002f005c601423f816608fe11f8be0848708fc121c24317c902ce5ec80b397b602b605680b394f602ce2d680b3816629e212bcbff04af305412bcc1704af009c5fc423f847e095e1228bd0847f08fc12bc241178108fe092823f847e2ec2092c255024b04945cf4255972e09565cc807f80fe09562b48a7a80ff01fc12ac56514f100561238015802a3212123cc77048f085c63c4015802a091e6338c74802b080c00ac01518c5080e62a82038406315a00ac015048f090c123c017048f3144123cc53048f30ec123cc3d048f091c12acbe304ab300c12ac0a304ab30cc125cc2104972b3c61140a381463062123cc3d048f30ec123cbd9048f2b1c5ed40178486005e00b8be88487090c123c24517a5090e121824784822f0a121c23f0487091c5d94015824a005211fc125047f090c5d04125824a08fe1248b8c824b08fc092c23d024b08ec092cb77024b2de4092cb6d024b2dbc092cb5f024b2d2c092cb45024b2a9c5a34015802a04961218125848e049600b8125848a049612081259872)) (q (ReplayFast.packedGroup 6 0xacc15e4125824a0902159c2bb05672eb4159c2b905672dc415a42af85660abe1578b488d0314bc543467786be19de53e86778bfe19de1ac867783ce19de0dd8677892a0872339cf470ce73d24185451d8a3a29ea300c53d0c01124e112849288c7159c231452b8a7a14aa20cc1b5083109963df8a80806f089c1324033806600da201c009080513d627a8a928cd31e1453f46678f8a2a02107c20f0de519763e18a808caf1df453f46558efe29fa17cc2f91511128e2518a908ca7184c53d4031806229e2321c74f14f918fe3c18a7e8c771d3453e46398eae29f231bc75514f918d63a88a7c8c1f183c53d463391be2a2a318c8db151518be4708a8a8c5b2374545429d883e0a72315c2170c75163e001858e84b3031412c46298452244a313c22710f9149e4088a8683df07bc29344f789ee2a4a27ec4fd1525001e00388fc85170a2c540428f851e2a02256c4ad152112ae2558a9085130a24540428d851a2a02308c61114f518363068a7a8a33146453c45178a2e29e2097c12f14f504c60988a7a85ef0bdc544433d844a0cf22bcc8d7151500d601a8a78805f00bc53c41f583ea15e2312c80f150d188e4098a868c432034543461f837a187e38c8a7c8c3b29fc30ec11d0c3b047c3c1461b811a07aa30cc81f1511185e057861580a603f2302c83b12fd0c961928a7e8c072494301c91b03d9180602a86018a6a180604f8a788bff030c2ffc0d103cd17ee112886684bf2a1c12fc36104bf0c4412fc05304bd17e613085f994fe17e64f58a9280e301a4038c07105f917de54885f7952617de23b85f7864217de21c84aa8beb09842faca7f0beb097454945ef952217be23b84a888f30cec34f441f88f2107a101c20316e917ae1018b7289f313e468845e789f2344a2f2c4f91a29177e6b48d6c8baf35a46b745d59ad235aa2e9cd911b29172e6c88d968b9336446c944f389e636922e3c4f31b4d16fe2798da289df13bc73245bb89de398a2dace8f1d2516ce7478e9089af135c76145ad89ae3b1226ac4d51dad164e26a8ed889a31344770458d89a23b8a264c4c91e25162e2648f148943128478e458989423c7a267c4cf1e61161e2678f328b0b13e468b458389f234622c0cd691ae115fe6b48d728afb35a46ba457b9b2236622bbcd911b3515d66c88d9c8ae713cc6d4457189e636aa2b7c4ef1ccd15b62778e688ad73a3c74a45699d1e3a5a2b2c4d71d8d158626a8eda8ab31344772455789f2346a2aac4f31b5915462678f34802f005c64b454f89923c5a2a6c4a11e41152e00b8c98802b005465945498dfe1526380844a8a8f1aec2a3c6af03d91516033854580ba040a23cc4791521150e297854387ce148a29bca8b0a6f2c8c29bc3ff0a1f2a2c2874533952614ce0b7853382ea2932254c4a9152114be44b8a8a8a5714d4295c5410a5729e4295c0a701f9149634c852582361a5a291c4a315211486382869688c729ec231c07f08c7158c23141c3838607b228fc0b503cd1476545851d91b6146e306851b8c22146e0c9838c8a2b04740f6451386761a82288c5f1071d143e45988da83b7076c0f6450d81d20e3a07dc0ef01f703ec1c745018c9214062af86d686f30de4280c03d03f113ee2f484fb8be207a216cc7070e650b4613182d18f6229f2162ca91058b0fb425142b18c9a0ac632381f284ab2a2412ac38104ab0bf4124c2d104930b6454a424784a20f4a11ec6ab0dbd08ee19d875481c303846084015802a005e1238017802e08ee6338c7281c3038411dc02704770b0460940e181c208ee101823b96e608ee124823b84aa08ee092823b848208ee122823b816608ee0138bf4840708f4101c23b04070abc101cb3504072ccc101c2b104072d14101caa1168d005e1018017802e0b1616182c598460b1661082c5858a13ee61d84fb959e30f227ccd0f09f31bf468644f394fe13ce27984f9952613e66d084f98f56367a279cda109e709a46cf44ef9cbe13be1128e6089af3afc26bc0071d81135676a84d587ce3b4a268cedd09a3002476f44cf9e5a133e79784cb93e629fa264cf0f09932a44264c4611e21128678c84a19e361286250841f883e2a4a250c4a11521131e2c981e8898b0e4419044c39b9a130e3e98dce8027377c009cde100271fe4009c7ed152d003601a800d802600360068a94897b14b454b43cd879a12f2260c6470d2d12f637b8a808977191c19844b78ea629f225aca7f096b17e425ac711071d129e37b8418894b00140f444a19e32128623c8f1a893f3d0c7a2449d88ee12aa24cc02b03cd125e0f78a96811f113c047c08f0895124e05e833c89133274244c66f193d121e3358a9687cf0f9c548448595121216411848596422082241c51114f112065498481883e11c223fc24904a911c65278a9288df3734237c7df1b9d11b62db846d8b7a07a2235ca51152511a65258a9288c702ac22cc0b714f1115e22784578896115e04b8457811e07aa22ac46108ab116c51044499076235a17eca8905fb0bdc17ecaa905f910463c78a7e865b103c196c411065b0cb436b44218842112606880fe88872a2c221c8310887230446d443f814207e2198c3e306630cc4543417782ee10fe0b981ea88431074210c0fd08432afc210443d88ee1292139c79114fd09a6134827384e610f6540843d8f3229f204fc0c3013f) (ReplayFast.packedGroup 6 0x134677984d187e23bc2197c603065d0b760f682dd8e1e0b76355863e84070eec101c20305bb0b3416ec2e305bb324416ec2dd09a30914268ccbd09a313e4268c2b909a316d4268c2eb09a3324c268ccab09a3330c268c01709a30b3c268ccb109a33314268c0a309a3337c268c4ef09a3171c268c4d10a9b336c2a6c4d70a9b34c42a6cd2d0a9b1534349cd470d27350c349cd3f0d2715cc349c5650d271564349c4d50d27002c349c5710d2715bc349c56d0d271724349c2330d2708c4349c22f0d27376c349cdd90d27375c349cdef0d2737ac349cde70d273814349ce010d2737f4349c57f0d273874349ce190d251ab6153839a8d531fd4354c7eb152d1a8e35981ec8d2b37c434acded0d2b174c34ace050d2b380434ace1b0d2b385c349c57d0d2315ec348ce510d23393c348c5d50d230db4348ceb30b051a3e3c48a7e8d1b2a4c346c78f14fd025604a81ea8d1711f4254468986c62a42342c3d506370c6c54343038606392a2f5cdfb1c2917966fd8e108aab374c6f142d39ba637a2115c2d304550b1e163822a89ab34ec2aa42bf89aa0afa2bacd3b057d0ad615a8d2285670acc691454d856a34a2264c4c919a5147665c8cd289f332e466c42c9991a328a122cc8d195109061648244845b090412241258aea0496092822d845a0b4e16984f38a9a135627c84d189e60ad615a84d189aa132626883bb87761322250c42f0a390eee25082dd85ba0b2611f82c88407080c2f240b3877602ca160c3bb058103861dd80e08bcf0eec2f24575877615d2092c3bb024908b61dd822c85a70eec169454d8776153227cc3bb09f113ce1dd84f2856b0eec15a44d587761352268c3bb09a113261dd84c889430eec25042dd87760b72164c3bb05910ef61dd83bc877f0eec1df423f877608fa246c8cf0fcd10c64dc87e484eb28044ff424384ea12320c1c4310305038607082428bcb038461542c1858217921dec3bd184d0efe1df8c26816702cc61345e5816630b211fc0b3047d15462a88f3e8bbf154479e42359df608d22ebcef90469161677d85848b273be42c243b187623bba2c1c5831ddd0e961d285928b0316042c945d5874a3a9a000ce21000115fe710857e8ba7387c2bf45cb9bea38222e4cdf31c1115ae6fa8e0a8017002c6ee42ff8ad60bfa2b9c56b0ae515a62b485728b8f34d46a545bf9a66352a2ddcd351a9911fe6998d4c8147338c0514015802a332a167c01519910b0e16182ce8487090c23f45b5858611fa1dec3bd181902ce0598c0c877f02cc1df45b39e823d12157cb45055d16b65a382ae876f2d141db458b968e0eda1d7c3af1dd90ea61d48eea874f0e9c2c54593874e3aa21b6c3a71d450c061b683008b1b0db474f458b86da3a92180c3011d4116261808e9c816702cc5fa40e1816603821dec0b30779154679585508b0f3ca42c344cf9e4e133a11acf0504691616781823484733c0411c42379dfe08da1d8ceb70761160e75a83b0874b39541d245819ca60e92000ce37000115fe71a8000861338cc184457d9c620c22183ce2f060d15ee7168306860b38ac18245779c520c12181ce27060515d62ba8de4824b04946ea4575824a3742005cdbd001508ce6dd8232846336e4118422f9b6e08ba116c575045908ae6d9822c824b04941154575824a36d217fcd8f05fd15ce6c682fe85f7362c17d45719b120bea17acd8705e915be6c282f485e3360c178456d9b020bc2169c56d05a50b1e6be82d2824b0494163456d824a35fa2b5cd670af915a66b2857c8acb358c2bf45619ac215fa2accd5f0b01155e6ae85808aab356c2eb454f9ab2175a2a6c54d0bbd0afe6aa85de824b049415f454d9aae04960928d3889f334f4092c1251a4113ce0928d24814733e405142bd99ee0af2277ccf505790aee67982ba89af33c415d42b999da0ae215ac4d705690ace67482b4824b049415944d799d604960928cd089ab3354092c125196d134665d8125824a3282264cca5024b049464544a1824a323a175cc7105d50b8e63782e285bb128416e424598d60b72092c125048912860928c6c859f312c167447f98920b3a166cc4505990b2623f82c88483310416441258482049223fcc4304830904612423f848230a2070c23f01c10b0616080e08483090460543bf981e09061208bf2877b09045fb4203840611fa1ddc5eb08fd0c2e7a4830a87733d2c18542af96660aba1dbcb35055d08d611a854c847308e42c44237846e128211ac2350a9d08e611c858a846f08dc26443b1876215621d7c3af0b190ea61d484d087630ec42b043af875e164a1d4c3a909a90ec61dc83b6875f0ec41de43a987520eba1dccebd0ac90ec675d85ac87533ae426b43a5874a15a21d3c3a70ad50db61b685b486030c042d943a587720e921d3c3bb074d0db61d8836c86030c041d443b987723a021ddc3bb1cfd0ec61d88e7c86030c0473d43b989f20ee21ddc4f307750ec627783b086030c041df44f99cba15b2279ce5b0add13be72c84ee8603395c2dd422b9b6208aa17fc5750aa90bee2bb857085eb15ec2b942f18b96171a169c5d309e50b1e2df82c79af6172215fcd530ba9028e0518556857b0c042c142bb85fe161215cc2fb0bc90ad617a85e6856713e4159cce705e1091663482d2824b30fc16340b3824a02ca120c241057d049609282448483))) (q (q (ReplayFast.packedGroup 6 0x1906054864183f219060a28641887e190632087518de600923a7c1450e9f01fc3a7c07d0e9f0dec3a7ca790e9f246c3a7c7430d2d12660de863e88c72a2c231ca8908c720d42bc43c18e4e0f0636b83c187b60f0609a83c18932118a087c1f3021f1934087c145021f03f4087c523021f0154087c3e70d2d003e0078a1a80731f3430c400f9502003e3a3800f9522003e4ae800f9512003e4a9800e804b02ac012cacf026d003e510800f9292003e4ac800f8bf2003e53e800f8676003e1a5800f836a003e054800f828a003e007802586b200961b0802586be00965438025804a00e60f9803983f200e639a8039807a00e601c810f9526043e134810f94fe043e30f810f8232043e02a810f8a6a043e083810f94f2043e014810f82d6043e03e810f8de6043e0f3810f8722043e055810f826e043e567810f80f2043e041810f8cd2043e27e810f8d6a043e239810f880607aa01cc9eb14fd00961b08025950e00961af802586ce00961ac8025929200964ac80258bf2009653e8025867600961a58025815200960a2802588ba009624d80258922009601c802595260096134802594fe0096012810f83fa043e30f810f80ee043e08c810f8d9e043e324810f8cd2043e53c810f80fa043e08783c1826e0f0637983c18af20f060e283c186320f02087cacf021d046653f81198d3a0466301811992360466355811986f60466334811980fe04663048113826a043e055810f80561bca03bca9300ef015403bc53500ef041c03bc03300ef29e403bc02900ef010c03bc07d00ef1bcc03bc1e700ef0e4403bc13700ef01e427e402594fe009619d8025815200963268025804a01de34e80778c0601de48d80778d5601de38a807786f601de334807780fe01de3048077826a01de0558077821e1bca012ca93004b02a4012c055004b14d4012c107004b29e4012c161004b01f4012c391004b114c012c4fd004b0c64012c62f004b0e4c012c1e7004b008c012c02500ef04dc03bc2e9006900e64f58a7e801f2524007c959001f17e4007ca7d001f0cec007c1b5001f02a4007c145001f03f4007c055001f003c01cc52300731cd401cc3e70d39003e0a2800f8152003e081800f81fa003e007803980aa00e601c80778bf201de53e807792b201de4a48077836601de1a58077808a01de0da807788be01de3a78077952601de134807794fe01de03b81138c9a044e36781138c92044e0fe811394f2044e01481138c3e044e03e81138cd2044e0898119826e0466379811988ea046603281198836046621c84fc82272a4c089c1190227044c3a8c1e70ea32a543a8c4750ea301943a8c42709f901de53f807784d201de19d80778d3a01de1f38077883601de275807788a601de1888077861a01de5438077952a01de03b87518c061d4648d87518d561d4638a875186f61d4633487518c121d4608981348e9f27ac53f474d826a1d3655a81308e8f2a043a3c1450511126603784988e8b0d8454347438a6a1d0e02a8743950e1cf61b080fc8de70e04379c38703cd1af64f78a7e8c8317e4320c2630de5070e30e81c28a5317fc08342df9c1e0b7e16f8e0c8a1317fc08145078cc2141e33881ec87c306141f0c18707c329ec1f0c5ed07c3178c1f0c62907c307b41f0c64107c31af41f0c69d07c314a41f0c3e10a0f083c283c75d0a0f18ac283c5070a131424306473997de1ce62e28bf082cf059c39cc1630e7329e439cc55f0e731ce41fe470d95121c3641a870c887f06ec21f417f84d605fe004817e8e171c2c5b6469185a61a4670186919c3a1a462be86918aaa1a466ff86919c321a4238ec1670e3b058c38ec71d0dad1ce63ba86d886e725741b9c96106e72a241b9c31906e50fa61f483ca80f71f5c2fd407780ee01ee03d8a948e6f3a6439bc8c71d351cd632487358dba0ac2393c07f0dad1c964a98a1a8e47101c0f547198e321842390ca7b0e4302b4390c0af0e43183438ec55f14f11c6636886568e0b0d3c382c7150c7d0bce19f835084932a24124c07f0493157c124c2f304930bdc124ca7904930a94124c2490e091c4e5408713828a09fa373c9490dcf25640f646bf85a22a4a252c5cd094b12940f342db9c1e0b6e16d8e0c8b2f165c35fc5ab03d11af632086bd823a1af635f86bd8d7a1b9e373869c8e0b1c140f3432b8dd60cae34c832b94f20cae02a832a8683064c1a0470d8fa21862385c05516dd1c260f387098bfe1c160dd821c8e0727ac51046fd837a195a379c1bd071d09260658249818e092612485fe8de317e451046ef82061bbe55781068ddb13ec53f46eb8d3e1bae58586988dd30ae469346e78a522a5a372cdcd0dcb0a6c6e740ef944203be4f880ef83d203be06d80ef8b8a03be07786e58ca61b960a286e58152040a371c4fb14fd1b760578a788d8f064c0f444878cca121a361c6650d8719ac1f74297852e0e6a360c6c30d831b040f646c586320fca35dca8b0d770cfc31646b994f61ae62af86b98b3a1832242ca8b090b0cfc3164197832e121235bca930d6f09a427a4547999e151e2a38ccc8d5f0a1c18946a381e607ca349cef30d27096c7784179993e05e60bc8c9c867f22ec19f417f82fa05fa1f8c21707e1171e04981ea8b6b1b7c2dac23d0d450d0607783408b4b252c2d2c6b30db5131e2d284c68a9b0f3c2a6c3d903d5) (ReplayFast.packedGroup 6 0x29f403ac48900eb32bc03accc500eb29ec03ac37700eb0b3403ac2e300eb325403accab00eb330403acce100eb13bc03ac2cf00eb028c03acd7700eb29fc03acd4f00eb099c03ac3b900eb127c03ac04500eb36bc03acf3700eb1d4403acd2f00eb16ec03ac56900eb03bc03ac35900eb0d8403ac36700eb0d7c03aceab00eb37dc03ace7900eb0edc03ac64700eb193403ac32700eb1b3c03ac73500eb192403acd3700eb321c03ac91b00eb333c03ac49b00eb29e403acd4700eb324403accdb00eb3c9403ac75b00eb02bc03ac56100eb329c03ac4d700eb177c03ac00b00eb1a9403ac1fd00eb15c403accbd00eb34ac03ac59300eb08cc03acd4300eb376c03ac55700eb172c03ac56f00eb08c403acdd900eb151c03ace9900eb3a6c03ac61d00eb13c403ac39700eb00a403ac02d00eb114c03ac10700eb0c6403ac05500eb012403ac62100eb2a5403ac2ab00eb01d401840ef952203be54080ef84c603be3b480ef851a03be2ea80ef952603be3a980ef94fa03be4a980ef929203be4ac80ef867603be4b080ef92ba03be54480ef8eaa03be07786dd864e1b7648d832a81df29f4077c33b01df29fc077c26901df1a5c077c3e701df180c077c77301df106c077c71501df1184077c41f01df13ac077c63b01df114c077c31901df10bc077c0ef0dbb2a2c36ec88b0af117562ea86dd84ba29fa2eac00f0bab25242eac9590bab2a442eaca810bab29ec2eac2d10bab1da42eac2630bab1b742eaca7d0bab17541db46a585aa1a9606086a58092041a2eac7350bab11842eac70314fd0fc677983f187e23bc22a3cdf10a8f38142a3ce1b0a8f15f42a3c57f0a8f39442a3c5d50a8f1a542a3c5830a8f375c2a3ceb30a8f08bc2a3c36d0a8f15b42a3ce4f0a8f153c2a3c57b0a8f34fc2a3ce170a8f349c2a3ce010a8f0ae42a3cdeb0a8f335c2a3cde10a8f377c2a3c7f70a8d030616d80c185aa030606081e68673256419cc6e706730ce4352c6a5152d1b764ac86dd92921b762fc86dd94fe1b7622a86dd8e6a1b760e186dd8ef61b761f386dd92361b7625586dd85ba1b761bd86dd840a1b762af86dd8dba07e23bdc5f90ef711543bdc7350d3d070e2fc81c28ef3191c1db47778eaa1dde39a86968ee70f9c29147719c921dc619b8e468ed32a443b4c2630ed3003c3b4ca7b0ed32a1c3b4c3610ed31da43b8ca930ee31dc43b9c5010ee7185c53c4771851a1dc6543877186c21dc64ae877192a61dc64b0877195121dc61f1877186221dc6229877189d6106a12fca8704bf0f8c12f476995221da6543876986c21da61f1876989461da623087698e0629fa1f8c3f104b51d964c883b68e1b1c34545475d9bc21d765768dde8eb737343adc2ab1b9d1d6627d860e8eaf15d4163475580aa1d5629a87558dba03f23a9ca810ea7098414647519a3a1d4630f8d1e86ef179c1bbcc2306ed17ce61185f38be63082374c56d0dd3335c374c6e90a9d1d3e64f874f82fe32723a3cd1d0e8f06f468f46e98dd234fa30ece990c3b3a6c1fbc39507ef0e4c0f3411983e6046625181198c9a04620e1c1c307ef18741fbc3f70e8f07240f640d397de034e0698bf08e7b383c39ecaf31c191c3646286308c830cfc31843778bce0dde61083768a070a44107400f801e140e5408503835a140e5408503828a0a22245c16303e5118e54484638ac61c320c1cdcd03071f646e74181853a06060c081838306122a170ca8b05c30cfc170c3ff0c5d0b5670782d59c1a0b5617082d585aa2a521ebc3d703d5017e02f873c837f06fc23442dd85ba29fa0dfc1bf06a10fe623e821c878324541e0c91f03d90ade64f82b784d63272109cde104270adc6ef400f9502003e0a2800f9522003e054800f801e084e10983c18c8e0f0613183c194360f0650f83c193220f0614683c18bf20f0635e83c194fa0f061db83c186760f0654383c18d420f061b083f884c72a04131c1b50511096619d8a7c8427003c109c0a904272a04109c14504272a44109c95d04272a24109c64704272524109c95904270a34109c289042706d4109c21304b30d6412cc36104b32a1c12cc3b704b329f412cc5f904b3098c12cc259078329fc1e0c72907831d3c1e0c38f078318fc1e0c02507831aac1e0c6f30783180c1e0c6010d2d0ede23c83b786760abe58986a084272564109c9490427191c109c103042703f4109c05504270abc109c3e70427106c109c213076f144c53e42af8c8e1a5a12cc5f91441003e540800f828a003e007828c82330f9c34b410f8b8a0962041c3b70107140c157400f9502003e548800f8e8e003e0078083828a020e054808388c2020e0f9808383f2020e0da8083821e020e1b08083950e020e1af808386ce020e1ac80838c9a020e23180838232020e3938083943e020e1e080838d7a020e53f80838c9a020e0548083807a020e11e808393d6020e30180839526020e34b808380aa020e29a8083820e020e53c80838052020e0b5808383ce020e37980838722020e09b808380f2020e041864189fa19062bc864188e6190618c864183d6190620382fc8233118408cca0d023306a408cc949023329fc08cc0a9023307cc08cc64d023307e408cc1450233187c08cc74f0233190408cca7d02331e9408cc33b02330e3c08cc1190ea300943a8c0550ea31bcc3a8c029020d)) (q (ReplayFast.packedGroup 6 0x1cdc0adca8102b70a3c0adc1b502b729ec0adc3b902b736bc0adcf3702b729f40adcd5102b71d1c0adc6ed02b715840adcd2b02b7308c0adc61302b70bfc0adcd4302b7179c0adc0db02b7037c0adc00b02b7155c0adc2cd02b72fc40adc58b02b70bec0adc2e302b713cc0adc22b02b708cc0adcc9102b7376c0adcca702b732f40adccd702b70ae40adcd2702b734fc0adc54f02b70bd40adc2f102b708c40adc22f02b737640adcdd702b737c40adcded02b715ac0adce0702b715fc0adc0e502b728c40adca3302b728d40adcef302b716cc0adc5df02b7164c0adc69102b7140c00940e588aa039637e81f880832a04020c27b0083254c020c77100832584020cee700832564020c94900830adc020cefd00832574020ce2500832a24020ca7b00832a2c020ceab0083051c020c14100830ee4020cdaf00833cdc020c5c300832c8c020c337008320c4020c83d00830f54020ce79008318b4020c44f00830f9c020c3d900830f8c020c047008337dc020c2d100832a4c020c49f008309a4020c3a300830984020c391008310ac020c4f10083109c020ca7f008335dc020ca7d0083085c020ce99008317cc020c33b00831b9c020c15b00830394020c779008103961fe80e587c2126a020cd3700830f9c020c7210083319c020c70b008332d4020cc3b00833024020ca7900831d6c020c1610083321c020c1fd00830104072c04301cb3334072c03301cb16b4072cf2501cb0154072c0e503e301240f8c5df03e31a740f8cbef03e32a540f8c59303e31b540f8c6cf03e307c4101cce504071844101c20f0407080c24bc1110025056e53d815b8dea056e369815b8c1a056e308815b8baa056e1da815b87de056e296815b8fea056e293815b8c52056e0ad8497936207a2168c96105a32a04168c3d505a30f9c168c95905a32524168c2d1092f22cc24bc8bb092f125c36ec6dd0e13191c384c7790e1329f4384c1c30d3d1b7654086dd85a21b7639086dd8dba1c260fc870994fe1c264f587098e061c2630f8709873e1c26368863e8dbb118436ec70314fd1a9634b86a58a5a0f722e2c9490b8b25642e2c33b0b8b1a5c2e2c6e10b8b14b42e2c7fb0b8b18a419c44978da6125e1cf84978e0629fa066ce0f019b0b54066c0cd092d170e53d85c39516170e2bc85c38c62170e21785c39116170e2e185c59526171613485c594fe171627d85c58c22171632985c58da2171632a85c58cd217160c885c581d20ffa2e1ca8b0b8729ec2e1c5790b87222c2e1c3670b8710bc2e1c6310b871c842e1c9590b8725242e1c4430b870b442e1c70d0b87143c2e1c5370b8717542e1c6d10b871b542e1c6d30b87170c2e2c5c50d4b0fac53f45c58952171620f85c583f2171610285c594fa171619d85c58232171638f85c580aa171631d85c58b8a04022e1c2d10b8711842e1c4550b871bc42e1ca2b0b8728c42e1ca7d0b870cec2e1c20f0b870f742e1c52d0b87170c352c69d0d4b18ec352c71b0c05175630685d581ba184224dca7b0937157c24dc3fd0937183424dc1930b2d100e00183fe85af183416bc61105af037416bc19307fd099e00782679502099e548826784ce0b5a1e5c50114f50e5e53d83978abe0e5e2d4860c85af2a1c16bca1b05af118416bc36105af0f8c251426794f6099e543826786c2099e4ae826792a6099e4b082679512099e1f1826784be099e188826794f2099e22582678c92099e2af826787fa099e0da82678dc2099e251826788aa099e3ba8a7e84c729f4131c39504c70e4c384412b88e6106a077c57901df10bc077c15709f501d61f183ca808b2a04022ca91008b098c022c769008b0a34022c5d5008b2a4c022ca7f008b01d4022c00f008b29ec022ca1f008b27bc022ca1b008b1184022c501008b29e4022cee9008b3394022ccb5008b30ec022c70b008b0384022cc65008b0bac022c54b008b1d4c022ca7d008b1224022ccaf008b3314022c377008b0b34022c2e3008b3254022ccab008b3304022cce1008b13bc022c2cf008b028c022cd77008b353c022c267008b0ee4022c49f008b0a24022c04501df36bc077cf3701df1d44077c0af01df1cd4077cd2f01df3224077c3db01df1b7c077c23d01df16ec077cc9101df2a24077ce2501df1ad4077c60301df15a4077cca701df1d6c077cccd01df1ddc077c69701df32f4077c00b01df336c077c35901df0d84077c36701df0d7c077c05501df335c077c4d701df3aac077cdf701df39e4077c10701df0ae4077cd2b01df349c077cd4901df06cc077c77101df0e8c077cd4501df1584077c6a501df155c077c57101df15bc077c23301df08c4077cddb01df3764077c5cb01df03bc095c991025734dc095c1f902573c94095cd3f025700a4095c5df0257153c095c61d025715b4095c22f0257375c095c6950257164c095c12b1df903be36f80ef8d6a03be2da80ef8ef203be11480ef83f203be0f980ef805203be0b080ef82d603be0f380ef83d603be1c880ef85ae03be203840280eb2a0403aca9100eb098c03ac76900eb0a3403ac5d500eb2a4c03ac95300eb0e8c03ac77100eb0a2403ac1b300eb258403acee700eb3bf403ac95d00eb389403aca8900eb256403ac94900eb339403accb500eb003c03acc3b00eb1c2c03ac0e100eb319403ac2eb00eb152c03ac75300eb) (ReplayFast.packedGroup 6 0x114c12bc257077322fc1dcc3e7077307e41dcc4fb07731a5c1dcc61f077320141dcc63f077328342fd42d18abe0b4653c82d180fe0b4654982d194fe0b4616883b986720ee61ee83b98f420ee646483b98cd20ee627b83b98c3e0ee60fc83b983fa0ee622e83b982c20e4219cca79067314b419cc69d06730f9c19cc6030673114c19cc21706731c5419cc62b06730e4419cc50506730a9c19cc16b00610b4653f82d195260b463cf82d1841e0b4633482d188560b4630f82d184ae07e2157ca93055f11dc157c321055f17dc157c45d055f056c157c39104c705840fe4249855e1a7a090ca93024329f4090c401024311dc090c39502430e4c090c3210243098c090c249024310e4090c0590243117c25740cd8026033654980cd801e033654080cd808a033654580cd8e42033613380cd8276033659180cd8c5a033641e80cd906203364a980cd866e03364ac80cd9292033654880cd8082033614780cd836a03364ae80cd951203364b080cd8c2203362ea80cd8326033608880cd819a048619d812185a204863678121877204860c48121917e04860c28121830e048627b8121885604862e281218c060486589812192360486090833983de0ce21dcc6110773064c1dcc39f077328841dcc77514fd0b463bc82d186760b4654982d18dc20b4632682d1864e0b4639a82d18c920b460fe82d192360b4622e82d184ae0b461c882d180860b4601982d180aa1a6212bc32104af123c229415b9526056e23b815b83721312066ca93019b29f4066c401019b11dc066c8bf019b095c1314013801e004e5408013808a004e13380138276004e54880138082004e0a380138282004e00980cd819a056e3d18a7e819b03340adc9eb14fd033653f80cd801e033654080cd808a033613380cd8276033654880cd8082033614780cd836a03364a480cd92b203360a080cd828e033600980cd8ef2033639080cd88aa03360fc80cd819a056e368815b8c3e18fa072c3590201033654580cd9646033631680cd9166033645d80cd873e03363818a7e802729ec009ca8b00272c8c009c62d002722ec009c8c5002722cc009c721002720c4009ca8100270a3c009c1b50027254c009cce500270fd4009c95900272524009c2b700272574009ce2500272a24009c96100271c2c009cdaf002729f4009cd510027056c009c6d100271b54009c1f10027004c066c38d019b184c066c6ed019b264c066c5fb019b200c066c8050d39004e53d80139516004e59180138c5a004e45d80138936004e53c80138eb6004e3a38013996a004e61d801381c2004e633801385d6004e2a58013995e004e6628013999e004e66f801389de004e69780139912004e64980139956004e660801399b6004e26b80139a56004e6a48013859e004e05180138b76004e2b0801385fe004e00580138aa6004e46280138e6e004e73c8013907a004e41880138ee2004e77380139dfa004e75580138772004e79b80139a6e004e6a180138aae004e17d80138466004e6ed801385a2004e22a801381ca004e0f9801383f2004e792801382d6004e0b08013837a004e349801394fe004e6bb80138c7e004e2f980138f4e004e2b78013948a004e2f3801387ba004e00980cd819a0f8611883e18b660f8616683e18a5a0f866f783e19bb20f862ef83e185c60f8634e83e18ad60f862c983e199220f8640483e1994e0f866fb83e1997a151a168c9eb14fd07c64ac81f1929207c614881f187ba07c633081f18ce21b9a0adc39f02b71c0c53f413b801e04ee540813b808a04ee545813b84ce04ee2bc813b8c6204ee16b813b952204ee1b3813b885e04ee020813b851e04ee0da813b82b604ee549813b83e204ee101813b883e04ee23b813b82760b461ff82d183220b4645b82d188aa0b4627b82d18872148a09dc88b027729ec09dc13b05a3184c371413b929204ee4ac813b867604ee36a813b8da204ee06d813b81be04ee074813b8c7604ee315813b822e04ee301813b8dce04ee34b813b8a5a04ee3ff813b8c5204ee0a4813b82760f72101c321040710e420d41f1952607c653e81f18bee07c620081f188ee07c622f826282b7003c0adca7b02b701140adca8b02b71c840adca9102b715e40adc36702b739dc0adc63102b710bc0adc49b02b7099c0adc88b02b701040adceab02b7319c0adc70b02b730240adc44302b71c340adc50f02b714dc0adc5d502b7056c0f8c38d03e31bb4309415b8daa056e644815b94f6056e2ad815b8aa6056e368815b92ba056e544815b94f2056e3ad815b9e4a056e445815b9502056e147815b836a056e4a9815b99ca056e3b8815b92c2056e773815b9dfa056e712815b92b2056e4a4815b996a056e0ad81f1867607c60f8820384060b4630986e284072524101c95904070cec101c0db0407037c101c0e9040718ac101c60304071b9c101c697040726ac101c7ff040718ec101ca3f0c5107c636a81f18da207c64a481f194f607c637681f18c2607c607281f181be07c607481f1945607c651881f1946607c631581f1841e07c630181f18dce07c61ee81f18fea18a20adcc3b02b703840adc2eb02b7152c0adc2b702b732bc0adccc502b7333c0adccdf02b713bc0adcc9302b732ac0adccc102b7336c0adc4d702b734c40adcd3702b7351c0adc2cf02b7028c0adc5bb02b7)))) (q (q (q (ReplayFast.packedGroup 6 0xc642bc4077834201de19c807794fe01de16e80778d5601de24c81f8801f170c007c0a9001f0b44007c1ad001f06d4007c1a3001f2a44007c949001f2564007c6e7001f1154007c00f00ef246c03bc1b700ef097c03bca7900ef1d0c03bc6490d41003e22d800f849a003e265800f801e01de13e807788ba01de22f8077815201de0d68077836a01de213807783ba01de0f1807794fa01de19d8077865601de34c807786c201de248807786b201de3e58077950e01de3cb8076884f06b4213c1b5084f1494213c69f084f19b421345258c9a149632381fc884f1a5c213c69f084f0154213c675084f03f4213c491043d078e22e81e383c6109e0ee84278996109e0fe842794fe109e4f5815a855f030c10e41a38b86068e0d182af88b62a420d1c2d1034706b40d1c63d0347068c157c1a1055f0674157c0a9055f06d4157c24d055f2a44157c461055f1154157c4cb055f003c157c27d055f1494157c3e7055f109c157c5ed055f0abc314c3810c531bcc314c6290c7729f431dc33b0c77092431dc6a10c77097c31dc74314f118a622f86298bfe18a60dd86298dde18a60818629950e18a62488629849218a632f821c855f01fc157c0ab055f182c157c7cb055f29fc157c75f055f1e24157c733055f0abc53e45259522149622f85258c7a14960d18525833a149605485258a4a18a634f862987c218a602a86298cbe18a63318629823a18a61c0862981fa18a653e86298dc218a62488629855e18a60f1821e855f01fc157c4cb055f2a44157c0ab055f157c157ca79055f29fc157c9eb055d17b61bd8a7e8b8b1e243e545c392ba2a222ddca910b770f9c2ddc91b0a971d14251453781fa14de083853780c614a601481e68a2f047437044c5898a2a4a287c51d0565141605b81f28a0714f4281ca870a0714c4281ca790a0702dc281c53f0a0714c4281ca7909ef0a6401744978a2e125e06f848282cf059c225448f913a123e44a848f8946123e1f18a8682171954085c1090c7d0416082810b82160e3a14bc16b052d10ae1fa8a7e884f2a44213c545084f0d6420d43f5869e18fa1f4c95907d30dec1f4c6450dcd0f8634f83e18d2e0f8619d83e180aa0f862948a7c85a30934168c29305a30ce4168c2d107c31bdc3e543d792b20f5e4a483d7868609620dec1bd07af1ca40fc43b987162a221a1c339068725240e1433984d21afa168c24d05110a6e29a862084cf0a6c54342578706095e1c485fe83030cd454341679516059e34285788277058409dc1b903ed048636c8121962e1b6a066ca8b019b20c4066c8c10c5d004e3658013869e004e35880138d4e004e34e80138ce22a5a008ca810023004c008c1ad0021011e1b082c480232a44008c00f0023004c008c011008f29fc023ca81008f0a3c023c047019b2a1c066c041019b0974066ca93019b287c066c9f1019b286c066c461019b1c84066c0cd024307cc090c99302430fac090c18901df061c1d540cd82ce29ea023ca1b008f1184023c361058901161ef83d68023004c008c00f00232a04008ca91002306b4008c95d0023254c008c96100232a24008c28f00232a2c008c3e900230f94008ca8700231144008c04100230f54008c047002315e4008c42f00230d9c008c2d70023126c008c4a30023106c008c461002313ac008c09300231bc4008ca930023110c008c8c5002329e4008c05100232574008ca89002329ec008c7210023058c008c101002300cc008c1f100230654008c011008b019c022c03f0301004e5488013801e004e022801384ce004e00980cd819a03be54080ef951603be50d80ef88c203be50f80ef808203be39080ef8e6a03be0778121851e04860da81218796048653c812194fe048653d81218dbe04860ef81218dae0486549812188c2048611e81218eea048635381218c06048630981218e6204860fc812183e6048601e812182d604861c8812189ee0486461812191921a92077c01301df097453f40cd9502033653d80cd9516033602080cd943e03360c880cd9436033623080cd84f603362fa80cd8242033639080cd83f203360f980cd807a033609d80cd9526033613480cd94fe033606680ef8c3e03be2af80ef8ace03be53c80ef951203be0b580ef81de095e41d8257907e095e1c88257889a095e2278257879e1c8a077ca8b01df29ec077c57901df03bc12bc36704af0ffc12bc65304af12a412bc0db04af107c25b413b84ba29fa090ca1f02430644090ca1b0243264c090c991024317d4090c6bd024329f4090c33b0243048409dca93027709a409dca7f02770d0c09dc18707d504860c88121945604865198342819b29f4066c041019b0644066ca8b019b29ec066c60d019b1844066c39f019b057c066c111019b03bc066c341019b17b4066c76f019b061c066c8b9019b20f4066c4870c75010654580418c620106591862c80272a04009c0450027003c009ca7b00272a2c009c267002704ec009cb23002718b4009c83d002720c4009c95300270cdc009ca9100270104009c28f002706d4009c3f500272574009ca8900272564009c96100272524009c14700271c84009c013019b2a4c066c0cd024301fc090c55f02431b44090c6d50243048412bc33b04af1de412bca7f04af0b4412bc33904af181c12bc3ef04af1e7c12bc20f04af10ac12bc4f704af) (ReplayFast.packedGroup 6 0xe9e16e83a686030b7418042cb85ba1622092c2cb024b018409243bb85960eee03084f281470b2c051c0610775005600a80a28167018405942c180c20b021dec06107790bae03083be847f018411f424585960912120c0610481038607082ea8b0301842f3454b85ba16021d2c2dd07490ec616883b085930b2c164453f85a2160a1d7c2d1075d0ea616883a886db0b741b6452585ba1632264c06109930b2c26442bf85960afe03082be84570184115c2cb04550ad603082b585960ad228cc2cb1921145e1658c92802f005c658437186720dc619d8371838629f21b1c3630d010c361b88a8a85db118454842e984d20ba654982e98f1e29fa04bc0970b8d003653c800d861a0036174800d85da0032281c3e30a45131e0da86de85372a1c14dc7d10535126619c849987f6126631c8499871e12660c684fa892329ec248c4fb0ca504c61268131815204c2241ca8b090720d431944598d6211663538a96884f01f4213c38b01550ee603f83b98ac60ee61dc80aa88270f9c209c97b02cd03d653c80f5916603d645d80f5898e03d628c80f5890603d62f080f58fba03d607a833e87c31214549438794fe0e1e32a83879632195a1c0ca810703051414441158312045608a838183d20e064588a9686cf15dc1b3c30506a70d0c2f2434187ca112a150ca9105430b14150c35b05410b3e4f88a1e8587194c161c3410c59092e30f8a7e802b005c00ac2cf002b32d400ac01504973274125cad5193d038603080e181c2092e61e824b9876092e12582c28687388c1a1c73d1c490b7673b82dd85ba0d0e54383439cf21a2216ece7705bb14bc73c42d19dd20b461a58ee6802f005c165cc8705971934644406196de018603082cb950e0b2e2a08b6c80c32dbc030c06116d9005665780148587179c16141838dca060e0c18a86855f0d8420d42598a62096214bc949052f1b9c14bc3270a2d0966324869684430d7c110c45f0bdd078629a848283431e3c3e5400f92a6003a04acaf1095500c60dd82ae801f0b44007c24d001f06b4007c1b5001f003c018c031012b0d2c04ac949012b256404ac1a1012b257404ac1e1012b29f404ac33b012b09c404ac0951521078626581e18bf207862fb81e193d629fa0d0c24d03430b440d0c03103430d2c0d0c959034325240d0c00f034306b40d0c1b503432a440d0c271034306840f0ca7d03c30cec0f0c95d0129068612c81a18062068654881a185a206860da81a1849a06860d681a184e2068600781a18662068625181a18956068602e81a1869606864ac81a1929206864ae81a19512068604a81a18d0606860db81a18676068613581a1868606860f681a1823a068637081a1834207862478a8a834301fc0d0c1a103c30784110c6090443182c110c5e104431bf4110cac90441078612681e1815202aa0d0c38703431bcc0d0c1e10341025654480958662025604a829784920a5e3508297950e0a5e2988297852e29e212cc24d04b30b4412cc1ad04b300c412cc27104b3256412cc94904b306d412cc69f04b30964165c03105970d2c165c2d1059706d4165ca9105970934165c1ad059709c4165c00f05970cc4165c697059714f4165ca87059714c4165ca790597078c165c4ab059711ec165c95d05972a24165c07d05970a64165c3110597140c165c2f90597114c165c16101310a8e0b081fe85430d4c0f342718c9209c622c82b084ab373412ac2a31b9d078e15081a382d60e6a018c00f00630b44018c1ad006306d4018c24d00632a44018c45b00631184018c45d00632884018c96100632524018c95900632574018ca890063068c018ca7d00630cec018c1e300630254018c3e700631934018c649006318f4018c327006329e4018c603006308a4018c0b7006301f4018ca8700631494018c31100630a64018c453006300c412ac2f904ab010c04cc09903d5068e22e81a3835a068e0da81a3849a068e2fc81a384aa068e03b81a38196068e04a81a38c92068a04aca89012b0cc404ac249012b1a8404aca87012b14fc04ac531012b0c4404aca79012b114c04ac07d012b0a6404ac2f9012b140c04ac2cb012b026404ac1610129032e19d80ca83c71a7c0f1c69903c71bac0f1c64d03c5095623b8255952609564f58a7e83c729e40f1c07d0a0507861c085fe83471164292411f8e96032e0bf821e80ef07840f1400f85a2003e0d6800f836a003e126800f8b86003e00780778e6a01de4a4807792b201de548807780ee032e26580cb9422032e00880cb84fa032e08f80cb94fa032e19d80ca823f132c08fc5f7023f27ac53f4077952201de1688077849a01de4ac8077929201de0d680778e6a01de0da807780ee047e53e811f8676032e34f80cb8492032e1f3854a818f0d842514077952201de1688077849a01de209807792ba01de4ac8077929201de0d680778e6a01de0548077836a01de0d58077836601de03b80c78dce031e2dd80c680ef2a4403bc27100ef093403bc73500ef02a403bc0770197031c065c3e70197128c065c36101970d7c065ca8701970924065c65f0197047c065c66301970474065c6e1019701fc065c0cb03470e040d1c6f3034717fc0d0c1bb0441032e0128656818f1a5c063c055018f1d0c063c0fd018f041c063ca79018f0d9c063c35f018f032c063c0c703430f840d0c2550343)) (q (ReplayFast.packedGroup 6 0x3b635f824881cb118425540cb86d6032e03984c480cb2a4c032c47700cb06ec032c1b900cb1ddc032c1e700cb016c1b5403794fa00de5498037844200de01b806594fa0196549806588ee0196130806592a601964ae8065951201964b0806592b201964a48065819601962ff80658432019610e806584d601960dd8065837201960f3806586b2019603280e594fa039623b80e584c203963c280e5872203961d880e5950e039629a80e581ca03b61f3841a81cb192434d40cb94fa032e54980cb88ee032e13080cb92a6032e4a480cb92b2032e4b080cb806e032e06580e58c92039603980e58642039653e80e59526039623b80e584c2039607280ed8eee1dea072ca7d01cb11dc072c26101cb087c072c26b01cb1dec072ca7d01cb11dc072c26101cb1e14072c39101cb085c072c0e501db2a1c15740e58a6a056a065c649019729f4065ca93019711dc065c26101971004065c4cb01970394065c455019704c4065c78501970dac065c7770197032c076c21701db0874076c4a901db0d84076c0e701db038c076c0ed02fb2a1c0bec74302b7180c34d413188ee1dea072ca7d01cb2a4c072c47701cb17fc072c21d01cb06ec072c1b901cb079c072c36b01cb0d64032c3d900cb1174257403f94f600fe0a28130806f29e401bc037007f02bc01fc953007f257401fca89007f097c01fc961007f29f401fca93007f098401fc705007f1e1401fc477007f256401fc949007f00fc032c4c500cb0dac032c4cb00cb01cc032c06501cb0884072ca7d01cb17fc072c21901cb0874072c26b01cb06ec072c74501cb079c072c54101c9019653e806588ee01961f3806588aa12aa01fca79007f29f401fc217007f06e401fc161007f180c01fc0cb007f087c01fc745007f00fc032c541006500de4a9803792c200de53e8037952600de130803792ba00de544803794f200de382803788ee00de4ac8037929200de01b806580ca056e229815b8896056e1c8815b836a056e12f815b842e056e29e815b8c0605f2032ca7d00cb2a4c032c26100cb1c14032c78500cb11dc032c31100cb2a1c032c53d00cb01940adc21702b706e40adc60302b7032c3a2406594fa0196549806588ee019613080658e0a019626280658996019622a84aa806f254c01bc961006f29f401bca93006f098401bc95d006f2a2401bc705006f1e1401bc477006f256401bc949006f0f9c01bc3e3006f0f3c01bca87006f14f401bc745006f09ac01bc0cb006f0eb401bc1bb006f06e401bc777006f056c01bc36b006f0e4401bc1eb006f29fc01bc065006f026c01bc1e7006f089401bca8b006f225401bc03703930c642bc403780ca00de4ae8037951200de4b08037929200de4a98037878600de17e80378daa00de19380378de600de1ba8037839200de0e5803794f600de27d80378b8200da1d8c31107630f8c22943a58ba60e9670d83a58afa0e9672883a59c2e0e962bd83a59c9e0e961d283b19c260ec62bb83b19c9a0ec61d383b187621e1e7558eb28f0b29f43c2c4770f0b06b43c2c3e50f0b05dc2284493854a124a3c1c5f314fd1e060f58781879e1e0623984aa8a1f15b4287c2f10a1f35e4287c5750a1f1ad4287477f84721df67588519875e3bda00dca79003716b400dc01b0b1503165f780c5818a2fc2171c2e30a3104ae1e7812a8e0b0f64382c45d034519360a28610854f1c1453f406980da01a6034840083470a9c0d1439b8c9a0e6e324839b87361df61538a788ef70f643bdc45d09551dde0dc877795261dde23b877782b61dde039836a8ed31b441c3475f855629e23adc8310c650abe1f182ae8d6b333c35ac6b519991c7e728871f874a1c7e1b6871e882f105c6f047598a621d6629e875984be29e23a8c0810ea301b417e47478b4207a23a2c6990e8b2c5c34d47058e0a07b220bc7f71bbd05de53e8177882e05da39ec1630a0905de1c8817782ee1cf60dc821e8b2f29ec2cbc5970eb11c8e0a2800e83071d6c0c1c18314f1029605281e68e3f3acc29f471b95261c6e4f582f28e2b14bc20d470b999e1c2e666870b8d6a29fa1a0c1ad06811c2619d82488a0f2a4c283c2610bed0a4653f82918d3a0a4614885078026141e37085078cae141e05d85078a0e2a5a375c3cf08d311ec25541db837e076e0ed84688ceb20d433a46e587ca128a2c2ceb30b0b1614372ceb1075d1b8e77e86e38746164a36ec9250dbb264400340d99bc203663f98dde81af035c06cc0d90dad1afe34b86bf8dbe1afe49286bf92361afe0ef85148d4b0a3c352cad105151a5650f869594361a5635e869593220dc20cbc1970c211a462f486918be210d2342c2ed0d0b116c50d4675881e2a22330c2cf14fd18ee056863b8c9a18ee39681f28bcf1e242f3c78f0bcd18a653e86298f1229fa30fc0ad0c3f167c0fc45ed891629e22f3ca930bcf17bc53e417d94fa05f6045817d837205f610f817d82fa179e0bb86988bc31e242f0c78f0bc329f42f0c4771525171e20685c787b2112a2e1c72d03f916362c1858d879e16361ec858d83d616361c8858d880e113a2c4ca7d0b1306e42c4c1fd0b1300ec10f4583889a160e2258583881a0e422a3c34b089513ce1da84f394f613ce2cb860c86ef014c21042dd84d20b76130866680c301841bb42d185a20b7616e8694877f0b741dfc2d10a8d) (ReplayFast.packedGroup 6 0x319c17143a58fa20e92287c4550a1d0efe22a83bf8fa20efa092c455024b319c092c18302490eee22a83bb98ce0eea051cc6701450c0e3e883028483319c120422d98ce08b22aac1830aa9152e3e8854a85a7060c16944c998ce132215fcc67057f115415f422b88aa08ae633822a8017060c00542b598ce0ad622a82b4856711541594015802a16fe22a85be88ff115423fc01508fd1fce22a8d268fdb060c6eb47eb8fa2393200bc01719bd03860708cac8fd3005c67047e788aa34aa3f2c4551a5d1ede0c18dd88e57060c6ed46598fa2393a320c7d11ca117f60708caa8bb32a2c2ecc8370c81130e70084c39bce130e70e84c2812b02542544521984617f2253c07f094d0b1654582c58cb20b1641b82c58b4e0b162ca82c58af20b1638f82c5912a0b1644e82c58bb20b1654382c5858a14864a88a26858b0bb4162c72b058b1ec4162c2c50a411c7e318871f885e1c7e0c881e88cb32a0432cc1450519190654586408a3f028428f46458cb2191632281ec85a31f44168cdf105a337b4168ce0705a3386c168c57d05a30004168c71f05a30b443dbce4f0f6f1dec3db47e388ee087a3f0cbef0fc32b2c5f844c39bfa0c663e8831886cf17ac1b343199c320c62237c953143d0c5e1bd8317962a1b7a11dc23b14f9095657f84fe802b005c00acce50029005e0708017802e0956655825584aa0c5e53e8317862e11be0bc8cb484ab038412ac01704ab122465541838986060e54381838306095612a8a8881c3319c070425588de095612a8a788fbf38043efcde70fbf38743efcdfd0fbf00041b147dd8dc6177a311ca7f0c471e8c31147db92921f664f78a1e8b5b29fc2d6c7070b5b13ec1c7401d8b5a007600e858a8fab3a643eac3571d3517f62fe8a7e8ebb37c43aece050ebb381c3aecdf70ebb1d746f5477d86da1df6292877d9d661df23e9ca8b0fa72254186479d93e229fa3afc0ad0f39102e3ec875e866f101419bc40b03d5022e19b8a7a8113022c044c0890fa716cc3e9c5df0fa71a4c2c947d19c921f4618d8e4686a30ce41a8c5f906a11f3e51387cf93d629fa3e4c2890f930a4c3e4c6f70f930ce43e547c78df61b5a3e2c6f70b891f0e14687c38f121cfa3e0c1ff0f491efe17687bf88b6286a3dec3e70e891eee18d83408f3b167c0f9464f883e193e1f384aa83a7286c0e9c1d31441166e327859b8b361e723dcc0af09151ede6f387b78af61ede7018e168f630f9c25146e994fe1ba66bb86e98d6a1ba23d7c33714f51eb6192838e8f5712c426247a98ace2a220eac6d703ab075437047a588b62a421eac67507a91abe38086ae8f3b1c44399473f8f961cfe333873f8e020a4a08fc11f0e7f1cfc53e4799828a0c52174c27d05d31c04174c2e905290f0e1e18a868f2f1d9c30843378ace183218dc33706351e5644e8a8a8f27160c3c9c3910f272bd42284791828a0a22224c449151504a603f81288c5306e4314478795161e1e2bc87878cea059a094c1290c191dee6fc877b8eba37da02cc05914fd0eb637f83ac8a2305f4543442b94fe10ae0cf80ff93de10aa05ec339051901be53f806f93e2144202cc9eb00b31e3c1c7402380de008e20980238046016602c80fc803f015400fc0ff003f1dec00fc01f01f9029605e80a48ef701543bdc0ff0ef703f43bdc0670a3d008e20980228eab11d425445458a8a1d561ac84a88d9f1b3c53e468d89661a32367c5cd096d0bde04082f68773157c1dc465b869e1b621fdc3fb0519145e0d682888047041c011c06300450d5604f835488270144209c0550d2d0ea61d48ef4877f130c1df43cb8e020f2a009c6cf00250ebe2098578846b0ebc11a4017802e331a18bc017198903860708516821f2fbc087cbf1021f034c087c10f14f905b632d816d82da29e2006c3170019047e20f811e83870ce40e14541849e15021dcc3b914f51d0e3bd8a908cc3093c33041bd85da06f2213c42714f50e0612983808e4314f43aa46dd81521c821b9c95306e519462988742808f011c548433d8ca21b7205ac0b506791c1620687048d4b1a9454047278e021c9a3a6c74d14f5020e0418a788f0b12e426f462393d60e3a1facdfd07eb37fc1fac3f51bf105c6311817182e218823bbc2ed09511b764ab86dd8f9e1b722a4cdeb0a93379c2a4ce010a9337f42a4ce1d06c50d5e45b83568987060c261c4c3151106d622581b58a9206d23b8c2ed0ee313343b8c4cb14451c0638081b5836a2a02372ca810dcb1e2433344bd8d3a12f629d84bc8d7f132c51045c18c7a1b9a2a0c70314fd0c7e549831f84d20c7a286c3651511140e2558503841207da1b4ca8906d30e141b444618e0211860d6831288ab347422ac24b1a3d018e07e806380c6041a19ec35f067b117c19e434582b60d161a2863887eb37dc1fac75d0aa90d8e70c836386120d8e08e83628787149c1e1cb210c490eb603f86d686d70cec3a243638dc60d8e3b883639c9e1c7a1a6c0dd0a190c6618483198e3e0c66727811d8af60476183811d8686384a08dc11b023b047436f42af94fe0abe4f5863e843329fc10cc9eb07e9072e54881cb86c6128a0e4ca8903931f441a641c78dca2a42011c02303cd07061578a90831b07040c6c1c708e105f6548817d86c2140a0adc63702b7063431c40ff80aa03fa02ec4a300bb017425541318a7a))) (q (q (ReplayFast.packedGroup 6 0xbaa2bfc5b514fd12363e1872a87f303441fc4343891a265a03dc88b00f500062bf800180020d0e1a18e1a8d4b2a24352ce250d490ca6545832991820ca641883288b9b1ce42e6c1e90b9b2fbc2e6c5cd17e10dbe1b78a808ff3335c15c457785a615de0c185779c0615de70c85779c2615de08e85778aee1df632c877d8fd61df2363c16d0d8f0ee436b436d8d8e0db670c836d86ce0db6320836d8af60db23f6c6db0fdb2c4436f431794fe0c5e6bb83178d820c5e2b683168f8715c411944a5894a153a3dac9e7143d14260258508852f1a5c14bc6a1052f06dc14b47b38dee1e622d1c06d0b47021401f446588ca07ca117c22d045f08bc2d1c2c90b471fb42d1c51d0b4737b42d1477f92561d3629a86968b4f003c50f406b9c4601ae03585a68d8f15f4363c3090d8f0d0c70b44f780a613da018c03114f914261ac85088d7727ac51342e391061212166c2cd05c50a9e4a482a7941a0a9a352c2db05a1176630e85d9844a1f52292c3a50a4b384c292c6e30a4b15dc292c5df0a4b1fac292c6730a4b127c292c3a70a4b3ce4292c7370a49037606e85d981d219a2231ca8908c7257423145a79c1a0b422d1c2ad1001149629285a38efe161a256c4ad0591129e2b684a7997a129e2a784a799ae129615c8d3e846b109c11a42ad894e0b1a06acbef01ab2fc406ac0d5094909d60ef82758ec609d60968275822e09d651982758f6609d6156827584ea1ed22caca8b0b2b0cfc0204585867e010226ec45109bb0d2c50d44a597de12965f884a58e72129606284a489b7187426dc0030fa9109e21382c6894f0acc2ba43c7866e0f1a213c6c70ae90d162bd865884d30f943fb4251845a0b22123c7df03d101f6548807d894e01f62d1807d94f201f6123807d8b3e01f6056807d84a201f603e8269951209a60a2842680fb01f4134ca9304d3169c134c59509b9094612684a680fb129c03ec5a300fb29e403ec24700fb2a2403ec07d04a3167c128c0ad04a3136c128c25104d30514055425189b609462538251848e09465448251871609460a28251894e0946128826994fe09a6130826994fa09a63838269867209a61238269951209a62cf82698b4e09a62ca8269815a09a63a68269864609a60f48269868a09a613485858d2a161632f86e689b70934253c251094f2a04253c2730ccd0df6152837c84a3129c128c5a304a329e4128c24704a32a24128c07d04a3167c128c0ad04a3136c128c38b04a309442c2c1450155136e25384db828a136e26d85858b0a176613f85d98e0217662e28a7e8b0b1a942c2c6f70b0b171453f44db894e136e0a284da89bb2a2c26ec48509bb220c26ec48f09bb07a426ec2ed09bb27a451044db894e136e00784db894e136e53e84db828a136e26e84db9526136a26ec27f09bb12ec26ec4551435136e12e8a7e85eb0bd411844a79502129e37b8312862f147418bc22f062f0acc18bc7ed062f15d418bcded062f0b1c4034247848e2a42162c34f062d091e2ec82478ff2091e12382c5835a0b1632382c594fe0b1616284a78d66129e38084a78d56129e19784a7950e129e22d817c848f1fe4123c145048f1764123c7f9048f0944123c247094f02b4253c59f094f02ac253c289094f257425342478ff2091e0a28246858b1c04162c7ff098d091e2ec824789b6091e2ca82478b4e091e12382c595160b1624782c595261aea123c5d9048f2a2c123c247058b116c247424789ba091e12382c58ff20b1640682c58e020b1632382c586620b1654582c58bb20b1612882c58b4e0b162ca82c58b0a0b1614682c5858a1f0e22d87c386361f0e41a87c388a61f0e54387c389d602522c2c5850f8729f43e1c7f90f8720343e1c5d90f8709443e1c27d0f8729fc3e147958f2a106a2c2c80d0b0b1c042c2c6470b0b0cc42c2c5d90b0b116c2c2c4770955137626e85d886db19641b6c7eb06db0db42c2c5250b0920362ec880d89b6203626e880d95162036123880d8fa62036543880d87c620362478166901708bc405c7ed101737b440048098ffe1b7a403ce0710030b4c400ce031003060c18cce1d0631007600e8a788633000418c477f9d661dfa3ffcb150dc11ff61f18a908ff32a043fcc6f706251fce2bb87ea8fbb1f7424f47b78ade08c611887b68d83333c360c6c119991f7e54387df9bee1f7e06c87de85730ae43f946e98ade1ba62b686e984621ba611786e98f6e1ba2256c0b304590c7e23984ac80f301e418fc085063d1fde23b841a8feb13143fac47303d51f4611787ec89771bdc25d46e98fda0b42290c52118411b1e28e82b28bb325742ecc731143516fe19d834488ab11dc072426994fa09a62368269936212da11ac2d3046b380c11ac183046b385c11ac11d046b384c11ac659046b15dc11ac36d046b1fac11aceb3046b149411aceb1046b08d4134c3a30a31091e1348247848e11565458455906e11562d384558b2a11564a884558e3e287a162c2c508ab18cc0c9c261032729f40c9c1930b7d0b1654582c583d20b161628455910618ca162c261058b29f4162c1e9058b11b40774269858a09a62d382698b2a09a62ec8269952609a6134845588aa199a2dfc191079111565458455906e11562d384558b2a1156130845594fa115638f84558c62115621784558d8e0f221fac4550dd1060e0c183f485c7) (ReplayFast.packedGroup 6 0x3d654980f58ac603d607a862c82bb011c0aec25302bb2a440aec45b02bb254c0aec73d02bb29e40aec3d302bb05140ae42d388121e1202fc05f05a70514169ca8105a7011c169ca9105a7116c169c3e505a712ac169ca7f05a7178432e405f808e017e548805f88b6017e129805f8152017e1bc805f8cb2017e39e805f94f2017e02f82d3950e0b4e169832587ca0c960e5832589560c9619a832582ba025e1a5809789be025e04b83258b4e114a169ca9105a702a4169c04705a7094c169c45b05a71cf4169ca7905a7254c0ae42958a8a2a4213fc473078d0906548824187ca09060b982418956090604b83488437090410dc42705a5084e02b82138c3a084a0c1c4f715110096129802583f2009612580258672009626f8025864a00960078025871e0096393802482ef161c2a84173871605ce20784de82bb1b1c0f9411386360f42075c30d151102de1698182808f02dc023ca91008f0f94023c27f008f1bdc023c04701d72a44075c0eb022712ac089ca7f022709fc089c5e102271c8c32e40eb81d6044e37b827e81d72a44075c17701d7044c075c04701d702dc075ca7f01d709fc075c95301d70a54075c4dd01d70574075c33301d729f4075c47701d71fdc075c1b901d705cc075c21b01d703ac0ca433394fe0cce26181778e46011a089c0b7022706b4089c70102272a44089ca7f022709fc089c11302ef12ac0bbc5e10cb9044e13f81138d5e044e548811388ba044e53f8113816e044e0238113835a044e380811384fe044e0898177815205de02f8177950e05de14a8177866605de23b81778e2a05de1d681778cba05de2bc817784e605de0bb8372875b02dc1d6c1ad075b29fc1d6c70109850cce53f83338e020cce05b8333835a0cce2618a7c852b2a4c14ac78f0cb9044e548811388ba044e05b8113808e044e0d681138e02044e53f811384fe044e37281138afa044e14a81139526044e2f0811384e6044e3ca811382ee044e1b98578808f09fc023c6f7008f02dc023ca91008f09fc023ca7f008f0f94023c113008f12ac023c5e1008f011c14a41138f7e2a42023c24d008f02dc023ca91008f29fc023c27f008f1414023c681008f1cf4023ca79008f02a4023c04702270514089c33302271964089ca870227118c089c3e50227044c1d6c25d1525044e0ae811382da044e0fc811380ba044e3c981138dfe044e1d681138e3a044a340c7bf152114160d680b684ff2a0413fc14504ff02dc13fca8104ff093413fc1ad051102de05b8a9083431f7454940b7816e06860d0827f950209fe13f8505828a003a13fca8104ff093413fc0b704ff29f413fca7f04ff051413fc75304ff097454942598d2609660f5825985a2164a05bc0b704b31bdc12cc0b704b31c0412cca8104b3093412cc145051102de53f80b7816e09663c487ca8047008c12cc603150d02de54080b7816e09660a2800e816f02dc12cca8104b3093412cc25904ff004413fc0a904ff1dc40f9425994fe096612682598f7e0966282825984e2096653c82598dbe09663598258816f2a0405bc24d016f02dc13fc01104ff132c50f40b782da02de54080b794fe02de16780b78dbe02de35980b784b202de53c80b7816e09fe198827f8f7e09fe0a2827f950209fe126827f83f209fe125827f84fe1a0619c8681840e1a0650d868189561a0620f86818e561a0625b8681931e11b212cc53104b30964340c6a10d030cec340c1a714350b9670782e585ca383232cc1650cb3117419944dd85da137622e84dd87221372132c26515010d4e1838353860a0d4e7598353874e0af63f982bd86a60af2132c6f704c9169e18d85788b131a24340454b87ee152e001835683431bdc0d0c0a903410e6e0f3839b8c3a1a920d0ca7f03432a440d0c54b0341019653e80659526019623b80658062019625480658e86019629f806580ca0e6e0f3839b83ee0e6e10f839b8076032a0d0c1a107370c4c1cdc7cb073700dc1cdc24d07370ce41cdc5e1073716241cdc39b0b4f0bb42d3c2b10b4f1b7c2d3c7630b4d152e0a283128a7f0d7c29fc45f09510e6e1b2839b94460e6e544839b89960e6e3b1839b898a0e6e36f839b87b20e6e206839b88ba0e6a27bc4f714f10c0e176830387ce12aa180c30306010b2e18182ca860b152c29f42bd860a1faa00bc017057919063f482bc89df005c27745fd8fd213ba070c0e119850b260708cc0848b17f4660422d845a0912120c24105910c261848640860f0c1c32c42bd857a1f92277c4ef0fc90aee15d87e689af135c3f34499893229fa39fc73f05190a9e224878683af2564153407783ae01da261c4c3150109d60c882748fef1fdc548435184c20d4212ac255064110ae0cd842a8a2f145c540422184422a423ffc31b108d025604a8a908f630bb43d8412b82562a42154c2ed05511fe6252857689871e2414a4213950e084e6fc82138426130a3e1cd3f0f8732f43fc477d91061df644781e88afb1e3c14a457b9c0a15ee3ae8df88a4b385c292c57b0a4b1964292ce1b0a4b15f4292c6410a4b0e8c292cefd0a491cae125872b840e08ea252c57d0c8108ce119872a863337f418c42d185be0b421b3ca8b06cf2254224411d823a0d9e1b3877c877b3a641dece9b077b23241dec8c3152d0c5e66b8317894a0c5a175c2510a39009e1de8027804e)) (q (ReplayFast.packedGroup 6 0xacc03cc30500f315d403cceb300f30b1c03cc079074d03ae05b80ea8263335c098c251197d0396267820a80c7018c54840c3831218d203cc7f300f302dc709406380c601e637b87ca80d30d8430a406380c601a63c48a7e80c729fc031c78f00c7018c034c07f00d31bdc034c01f00d3191c034c6d700d300dc189406394fe018e00f806381ca018e139806394fa018e03480638f66018e37b806387ca018e1f380638982018e1f18063950e018e2958063892a018e09880638152018e02a806380c601e61af807982fe01e60838079818601e63c7807980f204de09b8257849a0c4a034ca7f00d3095c034c7b300d31bdc034ca7d00d309cc034c0a900d304c4034c5e100d301a4132c50904cb05fc132c35f04cb117c25740698f1e01a62f0806980f201a61898069850601a6034813684af099453f40c381a2030e061825784ae0a76379850c84cb0394132c5e104cb1e3c132c41b04cb1bdc132c58904cb0d84132ca8704cb0c4c132c2a704cb00dc50d417f8062079a072c26501cb1c04072c7cb01cb03940bfc78914fd0396072817f87c605fe543817f84ca05fe380817f803e05fe1f2817f87ce05fe21c817f87b205fe174817f8d5e05fe53e817f82fe29fa072c0e514fd05fe4c8817f8bc205fe3c7817f8eee05fe35b817f864205fe1af817f86b205fe039817f8bfe05fe0f3817f874205fe300817f82fe1a62132c6f704cb1ecc132c7cb04cb0c4c132c27304cb0934149425393de094e4f885be8263007c098c4bb0263007c098c29d0263094c098c70102631abc098c46102630c4c098c6470263003c098c6850263289c098c13104cb2a1c0be425384ca094e3d98252853b1bdc14ec7cb053b29fc072c5e101c90a5e01b86de84eb132c13a427f8bc20c8207fca7f01ff1e2407fc70701fd09c62a7827189aa09c66a88271856609c624482ea84a709343e442438fa2090e65384a684830fe453e40f5951203d616d80f59c4a03d615c80f59a8a03d62ab80f585f603d611980f58b9603d669f80f58a9e03d62b780f58a1e03d611880f58fa203d63ae80f58d4a03d66f680f59c3603d62eb80f5894a03d615980f484173cec339401f803e2a2a0e8c31f03d502462518091812212a20e7c2970dad06860d0830a831f1494185408981120c2a0c0c49f061505962d9830a81eb1d5c2bb40eb9c32016204bccdb0c81023665380e0810f0d643aa40858f022a4202fc3610c2d01662f58352808f252c023c95b067500fe29e803f805600fe325803f8c7a00fe19d803f8c061d12015c697005708f430140258b12169a00fc047003f094c00fc01f004b1c04012c6f70109007e054801f803e0096023802584a60096548802588b60096012802b84e20cc200fca7f003f011c00fca91003f116c00fc253003f0de400fc025003f007c015c4050a99007e012801f9522007e00f802b95e200ae543802b86be00ae2c4802b808e00ae22d802b84a600ae1bc802b83f200ae02c802b84e200ae1f3802b80be00ae26f802b861a00ae544802b8a9a00ae04d802b897200ae015803f94f200fe36282fc803f009400fc047003f2a4400fc45b003f094c00fc1f3003f023400fc379003f016400fc3e7003f017c00fc4a9003f024400fc1eb003f0cdc00fc253003f116c00fc1f9003f09c400fc4df003f12c400fc4b9003f00fc00fca93003f29f400fc36f003f1a5c00fc145003d016602380599522016622d805984a601661388059804a01661f3805980be01661c180598712016602c80878952021e1f18087950e021e19a8087912a021e054808783f2021e34b808780aa021e080808780ce14a2042c791150101662c4805995e2060201fc20b007f040c01fc145007f2a0401fc5e10ccd00ae548802b805600fe0f3803f805200fe34b803f8a6a00fe02a803f950e00fe1b0810080570a54015c145062900960548025808e0096012802b8e0200ae37b8380804b0164012ca7d004b0594012c047004b2a44012c45b004b094c012c379004b07e4012c271004b03d4012c4a3004b1624012c05d004b12ac012c361004b0d7c012ca87004b03ac012c085004b00ac012ca7f004b1714012ca81004b1c4c012c381004b0514012c03f004b0cb401240858b1202160f38085896602160428087839e021e0e880878486021e14e8087810e025e04b818f8dae063e03f818f8f3204da075c17301d50166023805984a60166548805988b601660fc805989560166102805980b2063e380818f8dee0a3a02cc04700b3094c02cca9100b3116c02cc1f900b3059402cc37900b312ac02cc47b00b30cdc02cc4df00b311dc02cca9300b3081402cc1bb00b3092c02cc27100b3128c02cc05d00b30d7c02cc71300b3104402cc1e700b301640c7c65d031f168c0c7c723031f182436b4165808e0596548816588b6059625181658b12059619a816586c22a1a0aec53d02bb24ac34b40f5808e03d654880f588b603d625180f58b1203d654880f588b603d625180f586c203d62248a8680bf2a4402fc3e500bf02a402fc04700bf2a4402fc45b00bf094c02fc1f300bf063c02fc05f01eb1bdc1c0405f808e017e548805f88b6017e129805f83e6017e0b2805f831e017e0b6805f86f2017e255805f8396017e39e805f94f2017e02f80f58a6203d60ae80f5848203d613f80f59512) (ReplayFast.packedGroup 6 0x18c096ca7b025b157c096ca79025b0f6c096ca89025b156c096c553025b15e4096c62d025b045c096c13f025b1374096c12d052f2a5c14bc25f052f092414bc52d052f07c414bc0ed144d04b609682978f360a5a26ec55f09bb29e426ec55b09bb154c26ec48709bb092412f44d585d22a421fdc5e114fd0c8e052848a817b0a0c05eca91017b0ba439a40ab8f462a4a053ca110c7d00ae03e87328047018c011ca8100470934011c06300472a04011c023005705141444023803e008e53e802380c6008e540802394fe008e3808023835a008e011802b929200ae4ac802b8ef200ae19d802b950e00ae0a2802b87f60702011c06300472a04011c1ad00471c04011c01f004729f4011c4d5004729fc011c7270047131c011c6b30047008c015c2ed00571d94015c17d150d008e380802380c6008e540802389aa008e53f8023847a008e36b8023835a008e00f802394fa008e54880238e0e008e3998023815a008e03e80238c16008e0a28023817a008e0558023826a008e1918023804600ae53c802b8a1600ae2cd802b8b6200ae01580a783d2029e54380a78382029e37780a7883e1b3a011c0a700451356323801e880b37b420240bd8f1202f21fdc41f07f5066e53f819b8f460aba07dc59901f503fe0cd80fe899f14fc54842ab8996288214fc063053f184c53d426593d6099620782658696287a129ca8904a729e4129c2ab053d084e1298a7c80cb019454840a9815209920e4c349039103ee0a780fa833f012c10940ff833e03fa266c7f5152509fe3c7827e816302c453c443d887a2a42169c37f05a5132637b85c489872a44261c3610a4512ee244808c89730ce425cc78f051d01e6385807985be01e2257c5d10ca501be19c806e80fb167c03ec07d14f512b61f184ad8636129e4bc85468263155c098c55902633544098cd3f02631224098c1310571029e0538068893f025424fc4a9093f2a1c24fc52f08911276116849d8f8609c223dca8108f7098414744738abe11ce32286d887430e8400844698dee11a63e58469952211a6174846987ca11a625584698bc229fa228c6e708a31ed40f640dd8d920372226c2c7089b08ac226c5f31af1090e6fb8243802a090e2b482438016090e1648243812e090e6a382438ac2090e2b882438466090e2e5824399b6090e26b82439a86090e2ab82438ade090e118824385b6090e000824383da090e15b824384860b120cbca7b032f0d2c0cbc3b3032f103c0cb41c9889a072622881c9863607261a581c888c329ec230c3dd0c19109e01b8a1a883725ac24342d195120b4671282d0862f29fc18bc74f062f1b0418bc251062d02c615280b1816200ba18ccdef0633379c18cce0506311026548840988ee10262258409804a106a202ce03080b3804202c77b1bcd0fe654583f994f60fe641a83f98ace12821f6c42f092101165488045808a0fb623481ea87a72a2c1e9c88b089101ae1bf806a878f0dfc26f433395220cce1ac868a84cb29ec132c0ad04cb02bc1994105889204163dd857881f729fc07dc10501f703ec132c4fb04c908be53f822f8be608be35a822e8767103c3d443ad870a079a1aec24b03f50b1654382c59bee0b1620b8548826f160409bc2cd026f0b2409bccdb026f135c09bcca7026f32f409bccd7026f0ae409bcd45026f155c09bc559026f353c09bcd41026f0acc09bc0d3026d08be6bb822f8b0208be166822f859208be04b822f99b608be26b822f9a9208be653822f997a08be66b822f857208be6a2822f8aca08be2b8822f846608be23f822f8ae608be005822f9a7e08be2ac822f8ade08be118822f9be208be2b5822f85b608be53e822f9aa208be069822f87ea08be059822e84c7079c131c0a504c506762d2819d864e0676162819d833a0d72131c1c504c50e961d281a087430bb41d0c4cd0d7d0e2e163838b85e2202a1c4c5910e8d0d0e1a18a7a8703092c1c0c70703ed0d0e27d861085530d0c154436b8f1e1f2a0eac64b06d506960db81a58dae069637081a583aa06960d2851486e72aac0fc401380260dce296845886df147c1b7c1e706df07140fb435389c2114a19ac16d066b02b42e1433394f20cce2af860c864b29ec192c5a10c190c861d98a7a80f716ac03d431f8a8e009210ec0e304390c5653d8315829e0c560a983158b221242134c58104d30b34134c08d04d3025c134cd4704d3336c134cca704d302cc134c25104d332fc134ccd704d30aec134cd4304d31594134c57104d308cc134c01504d30bfc134c00b04d30ae4134cd3f04d31564134c56f04d308c4134cdf104d315ac134c2db04d31324134c2b304d31354134c56d04d31f44134cded04d32004134c2c704d315d4134c3bb04d3353c134c26919690ba617483158dee0c5618a831f88b60c7e176831f86260c7e01b8a1a862b116c18ac2ed062b29fc381430d94fe0c3643f830d87fe0c36445830d81ba124213fc27304fd0c2e4ae830b8ace1b6a182ca7f060b13ec182c1e9060b27c432a42eb8fc202ca174c7c514fd0b6e6f8857a854f1f8c53e40c79522031e1f680c6811f023c153c099089d0a8e4a987c6853b1e3c3e542658e22163a12bca9304af068412bc4db1001082e18d820b9076112a0cac3e5093906260b1819482ff07141514137895a147203cce1700f3147403cc34500f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70413ec41f04fb05f413ec16704fb06b413ec70104fb176c13ec5d104fb167413ec0ad04fb092c13ec1fd04fb079413eca7f04fb060c13ecb1904fb184413ec1cf04fb190c13ec76f04fb19ec13ec1d504fb252450e41fd826a07f603e81fd82ce07f61b081fd82fa07f622e81fd825607f638081fd8b3a07f653c81fd815a07f60fe827d866a09f6392827d82c209f61ed827d872209f60f5827d951209f620383b082cf17740b3c3e302cf09f40b3ca1b02cf0d2c0b34183826a060e03f81838ace060a0c4c1ad03110cae3ea8a8a861706ec0fc42f38b120bce17682f387ca128a126c589049b0bb4126c41f095107d626f81f5878e0eb20edc9f70ca9070e38381f882e70ba40ff4145801e30ea09ac00f14f502762c58026806b0a6401a40639072018e2ae80638df207d2011c83d004720c41f7401f89da007e53f801f84ba2a4a007c063001f008c007ca81001f0514007c32b001f0a24007c701001f0a34007c01f001f003c04ec4cb013b17e404ec6bd013b004404eca7d013b027409ac13502e706b40b9c173038705f40e1ca8903872a1c0e1c33d076d04d6548813580c604d6011813586560c2a04ec647003d003e04e800f801e289a011c023026b027409ac00f144d008e00f80238c8e008e04e802380fa008e399802394fe008e03180239502008e1268023801e008e4f580238eda008e5498023804604d6263847a813b0274011412f95260bca04ec063013b2a0404ec331013b0274097c1450ea50276545809d80c60276540809d828a0276549809d86620276031809d9502027600f809d952202764c9809d801e0276144809d851a027653f809d867202762fc809d8386027620f809d88fa02761a8809d8e36027645d809d81f6027625a809d803e027620c809d80fe0276097809d826a027604e81db8706287a0e1c06303872a040e1c01f03870cc40e1c28d038717e40e1c33903870a240e1c701038729fc0e1ca93038726440e1c2ed0387003c0e1c09503870c0c0e1ca87038706b40e1c647038703840e1c4c7038716d40e1c6b103871a9c0e1c6b30387076c0e1c2a50387070c1b5c8c509790cc60318331849a2a02007c063001f2a04007c145001f018c007c00f15010cae031832b849a2a02054c0a903e50c2e22d83a0854b2a4c152c8c1037d0a7637b836a852f0aec14bc6b519ad099605b836c8417082c1324293997e0a4e2448250850f2a2c143c83507a106a636b81a983520dea142c701050b1bdc145423d80fa08f600f823d94f608f6056823d8b3a17b2070c63d0479028e27780a38b02028e16680a38166028e11680a381c2028e66d80a389ae028e6a480a381460a1665f828599ae0a1615c82859a8a0a162b282858ae20a16119828588fe0a162b9828580160a1628e828585660a166a082858ab20a162b7828584620a166f882858ad60a1616d8285893a0a161c5828381460a0e28e828385660a0e2ba828387760a0e2448d5084ff246c2e040b1815a02c654980b188ee02c637b80b1849a02c653d80b194fe02c612780b1850a02c626480b18f9602c601b80b18f1602c63c680b184fe02c60b680b18e5a02c60fb80b1837602c650f80b1899602c64f780b18ec602c620080b1861602c636d80b18fda02c654480b180fe02c653c80b1943602c60af80b1860602c654580b1852e02c62bc80b18c5a02c609f80b186ae02c61fb80b187ba02c62c880b181620a0e1af828380a20a0e19582838ce20c9a13fc6df04ff1d8c50f427d92a6286a11fc23f04fb094413ec51d04fb0acc13ec575089904e6383835c825b2a44096c523025b12ac096c589025b11dc1f0412794fe049e4f5812784ba049e3688654822f17e414640fd852603f605c828c817b2a2c05ec2ed091d02e607e80b9817a02e638080b9850e02e626a80b9835a02e613e80b9850602e60be80b9950e02e605c81178b12045e2a181178e421a5a05cc2490173018c05cca7b01732a2c05cc73f017304e405cc0410173045c05cc579017320c405cc83d017302e4093c3dd024f07c4093c52d024f03b450f40b9849202e639f80b9827202e654580b98dc202e60d280b98172138207ec0fd024f1354093c0bd024f1c04093c7cb024f2a44093c331024f12ac093c5e114fd03f654880fd817a03f638080fd81fa049e196812780c629ea07ec0fd024f1354093c0bd024f0a1c093c283024f1c04093c063024f049c096ca190dad049e53d81278dba049e1dc81278ace049e53c81279512049e05a8127824e04b61e3812d8d1a1f2a05ac2a5016b0e1405a41278dba049e1dc812794f2049e14a812783ce049e0bf812794f6049e2b381279512049e3828127824e04b6549812d853a29fa093c391024f0214093c4b1024f29fc093c27f0f9503f654580fd952203f60d680fd817a03f613e80fd850e03f614180fd8e0203f609680fd8dae03f637080fd834a03f61fd80fd94f203f605780fd80aa03f626e80fd80d203f607e8127950e049e2c481278492049e29d81278a5a049e09384f7801e138639f84e18af2138630884e1821a138641884e181922a5a26ec5db09bb183400743fb8dba19420d2c697034b0694350412d952204b626a812d835a04b605e812d84fa04b6143812d850604b6380812c852f1624254412d8e7e04b609682978b120a5e25483fa825b) (ReplayFast.packedGroup 6 0x47e398811f8e5e047e176811f8a22047e08f812f94fa04be09781439526050e0a1819984c206662f7819988aa06662598676825f0e2c097c4b9025f1214097c589025f17bc299411f9326047e398811f8a22047e1c5811f817a047e507811f9516047e08f812f952604be3d1812f935a04ba08fc4c9023f02f408fca19023f0b8c08fc24f023f264408fc72f023f047c0ccc47b033309840ccc47703331c040ccc4c703330c3c0ccc30303331acc23c411f8992047e4c9811f8e62047e288811f817a047e50c811f85c6047e127811f86d6047e26e811f8e52047e397811f823e0666126819982f6066625b8199875606663b08552823f2a2c08fc2c3023f18b408fc8b9023f061c08fc4fb0c6902f64c880bd932602f639880bd86d602f617180bd8e5202f617680bd817a047e0ec811f94fe047e288811f87da047e3ed811f823e06663698199943e066612e8199899606663b381998286066653e81998676056a0a1ca9302872a2c0a1c401028717bc0a1c8bf02871624316411f94fe047e3ed811f8762047e4c8811f866a047e53c811f8e62047e1b5811f8a7e047e544811f85c6047e394811f8e5e047e0cc811f8696047e506811f92a6047e368811f8f76047e31f811f8e0a047e0ef811f8672047e08f81438676050e135814383e2050e1538143828609ce09f846a8333287c0ccc7750dbd03fe17180ff8dee03fe3e580ff853a03fe3c480ff8ece03fe01b8a1e817b264405ec0bd01ff1bdc07fc7cb01ff043407fc46901ff066407fc1df01ff29f407fc33b01fd066637b81998f9606661398199866a066653c81998e6206661b581998a7e0666544819985c60666397819988d2066612f819983be066602081998e8206660888199943e066613a86de822307c4088c443006d02f64c880bd932602f619a80bd94f202f639880bd86d602f629f80bd951202f617180bd8e5202f60cc80bd86ae02f623680bd861e02f60ef80bd817a044650f81119292044619d8111806e044612f8111808204462218111822207c205ec4cb017b004405ec0bd0a0911b619c846d8bea11b6130846d8da211b61578a9286af1c041abc6d306af17d414741df8e5e077e17681df8d3e077e12481df87ce077e2618a86833326440ccc99303331cc40ccc36b03330b8c0ccc72903331cbc0ccc2ed033329f40ccc19903bf287c0efc94903bf1b4c0efc33b03bf077c1abc2c306af16241abc2f306af1ec423c41df8c72077e31a81df8672077e32781df861e1a7a0ccca7d033326440ccc99303330b8c0ccc72f033328340ccc4cb033306640efc01103bf11b40efc35703bf1a540efc33b03bf0a3c0efc1df098d0d5e17183578e520d5e31c83578c6a0d5e19c8357883e0d5e07e835781f21dda171ca8105c71bdc18940bd82a602f654580bd85c602f605e835788020d5e1ab862c8aa7131c14744b98972154e3b084c68aa3098407e454983f615260fc85499556152627b8a78895f113453c42e395160b8e0a982e286e70bb41b9c729047f0d740a2c24b06e504d60a28135847e04d2011c0230269028e0a280a2850705141414293828a0a4a24ec1450939003e00784ae88c3003c230447388e604d2098c145026101be0378134832f003c0cb4317828a0c5a0e4c1c902690e261c4813487670ecc09a407b80f604d218ac00f06290c96007832484d30514134430d801e0c3207dc0fb02690d0e00783428643003c19043ed801e0fb209bc145026d0c1618281348923003c248422f828a08be117813487f3003c1fc4271828a09c2128c14504a108b60a2822c859b0514166408b801e022a2a3c5ad026915163af81348a7f003c3d74531801e1832297c00f0c1904a609481348a57003c3064529801e1ae2292c61f0269146e3c181348a2b003c2cb44f3801e13ca24cc4990269144600784908587003c161450f801e18320f8c1f10269018603081348a1b17cc09a450b801e1c6216bc00f05ad126e007849a8a13003c2ea43cb801e0f2a282c6ed0269140600786b889f71b0c09a4125828a049215fc145057d08ae0a2822a856b051415a44f78a0204d2250c00f0941138627d8134886f10dc09a43fd801e0ff2196c32d02690fae00783ea87df0fbc09a43dd87ba04d21edc3db02690ed600783b486eb003c1ba439f801e0e7a1cec00f07390e361c6813489bb156c09a44d58aa604d225ec00f0ca509be1378134896b003c307448f8ace04d2226c55f026910f62d08134885b16bc09a44198b3204d21fdc59102690f862d581348777167409a43b98b5204d21d8c5e302690eb63038134872f17c409a438b8bd204d21c1c00f08590db6007861086d7003c3064351826a0d4654583518b420d462c8835185c60e2219ec58909510cd6007839686631a4409a427d826a09f64aa827d8ace1b5a0fec00f03fb146c09a41c38496070a0f2c3ff0a21077612781dd8a82109a0b3c13502cf059c0eec1ad03bb1c040eec36103bb0f8c0eec5db03bb17440eec59d03bb02b40eec1c103bb05f40eec43d03bb107c0eeca7d03bb09f40eec4b703bb18d40eec65f03bb19b40eec6e703bb28740eec1e503bb07f40eec1dd0663060c198c1cf06630484198c67b0663077c0ea41e5801e07960f2833194fe0cc60c1879684fb04d413ec00f04fb0f8c13ec36104fb10f413eca7d04fb)) (q (ReplayFast.packedGroup 6 0x59e36881678d2e059e315860280bf0b6c02fca7900bf097c02fc70500bf02c402fca8100bf2a4c02fcefd00bf36bc02fc15300bf036402fc8bf00bf0cac02fcdeb00bf100402fcd4f00bf0fd402fc7d100bf096402fc7df00bf058402fc05f02cf060c0b3c1670a5509d622682758c9209d61fe82758eea1b82139ca8b04e7286c139c0b104e72a04139c03704e722ec139c35104e7141425e426792a6286a11dc5cd0477034c53e421f815a087e15886d683db102c13341cf85aa0e920dac311036906de2478342836335440d8c20d1a9d069e1bd8a7e833b123c0ce41a5855a02da088c48f06d9038653f80e1849e038608880e181c2069638081a5962e069637d81a587ce069650d81a5943e06960d381a593de06964f581a5952606962dd81a5869e06960f681a58cb6069623981a5842e069624781a594f2069654481a5869206962c181a58f26069621981a282230f9c088c34b02232574088c95302232a24088c1a502230c44088c1b50221046e295811b86ea046e1cb83508223046c08841a592a606961f381a5894606960d281b18e020c7a0d2c0e1034b25240d2ca87034b246c0d2c3270221038653f80e1849e038607081a582fa069654381a58fb2180a08dc649023729e408dc95d0237170408dca890237246c08dc25f1521044612781118236044650d811194fe044608881a5834a06c653c81b1823606c61f381b187b606c654481b1834606c603b81b1929206c64a981b1836206de54381b7849206de30181b7835a06de10b81b78f2606de2a08a9283632a440d8c3610945069622681a589ee06962dd83e88237069c08dc24f0237044408dc077023729fc08dc3e70237046c0d2c953034b128c0d2c1a503632a1c0d8c249036306b418f41a587ce069654881a586c2128a08dc3db02372a2408dca9102370b8c08dc6df0237038408dc5b502371acc08dc3c10237180c08dc1b102372a1c08dc0750237287c08dc2770237132c08dc76d023727ac08dc763023717dc11d411185c60446548811186960446088811b849e046e36f811b94fe046e359811b9436046e50f811b85da046e0d3811b8606046e3b6811b93d6046e3b1811b8c9e046e549811b88ee08ea088c32d02230d2c088ca9102230f9c088c1110237286c08dc12f0237128c08dc34b023713dc08dca79023701dc08dc7b90237092408dc361150d04461a581118d0a2a4203bc0ed00ef29f403bc1a500ef2a4403bc3e700ef06dc03bc66300ef044403bc4ab00ef0c0c03bca1b00ef02c403bca8100ef0f5c03bc21f00ef01dc5104111834a0446548811181da044653e811188ee044654981118222046e3818a7e8223046c088c67f02232a2c088c31302232a44088c0ed022319ec088c68302231a1c088c7b10223073c088c44d022329e4088c58902232574088ca89022318b4088c25f02232314088411b8cfe046e08d81b7952206de0d281b781da06de53e81b7836e09ce3738273943609ce0d38273860609ce23b827388a22a4a076c1a501db06dc076c65f01db1b9c076ca9101db19fc076c67b01db1a0c076c68701db0f9c076ca1f01db1a14076c4c301db03b4543426b87b62a220d2c1a504d72494135ca9104d72a1c135c45b02f9069654881a5834a09ae0db826b8cfe09ae33d826b87ce09ae22d826b895609ae23b826b94fa09ae32f826b8dce09ae2da8a7e834b2a440d2c45b034b0f9c0d2c1a504d72a4c135c1b704d719fc135c67b04d7130c135ca8704d72a44135c1df04d72a04135ca8b04d7128c135c58904d71374135c4d504d70f44135c83104d718b4135c8c504d7121c135c1110afd069633f81a58cf6069634181a58d0e069208aca8b022b199408ac487022b04543ad411f8e0e047e08f802a849b3a6c126ce99049b0e4c126ca8b049b1cdc549420394fe080e270820383d2080e1a684b483cb1dac1c141df81622a4202cceab00b106665448199891e06664ae861881a303440ccc5ff0333108c0ccc35f03330e141be4173952605ce23b820281ff191c1ed40bd93e2288205cc701089d02c605880b98dee1f2a058c0b9016302f4058c2e301630ba4058c24f01630664058ca7f01631e24058c0ff016329f4058c0b1053d02e638080b981720c4a05ec2e9017b1b7405ec0bd02e702a40b9c1f902e700f40b9c41102e7077c0b9ca8902e707940b9ca8702e5079654981e585d207960f2824d8b1209362f38a7e83cb15e40f2c44903cb0c6c2c641df9516077e24781df82e6077e54381df8082077e41a81df85ae15e20b9c2e902f902f637b80bd8c8e02f605e8173951205ce247817387f205ce36b8173894205ce2568a86817b11a405ec335017b29e405ec25f017b191c05ec173017b02f40efc2e303bf1bdc0efc1d303bf286c0efc19903bf109c0efc959076d07661cb81d9871607920ccc29d14fd05ce37b81738f9605ce36e817382e606660cc81d99526076614e8a7e82e70ba40b9c37902e70cd40b9ca7902e705840b9c62902e5066637b81998f9606660cc81d994fa1a3a0ccc477033307640ccc3e303330f640ccc54d03332a1c0ccc391033312c40cc41d985d212aa0ccc2dd033309540204143950e050e29681438fe20f0a097c0bd1521047e54880bd8e6202f625e80bd94fe02f605e811f9432047e171811f849e047e507811f9326) (ReplayFast.packedGroup 6 0x27e217809f8c62027e2bc809f8936027e44a809f85ae027e445809f87fe027e604809f89ba027e26a809f8daa027e368809f8476027e288809f87d6027e38b809f861a027e06f809f81b6027e69b809f8f42027e3cf809f8b16027e315809f84d2027e373809f877a027e354809f8a5a07ba034c31b00d30c44034ca8b00d32a1c034c8950af101860ef8a8080bf2a2c02fc05f00c3286c030c06100d30aac034ca9100d302c4034ca8100d30a04034c01100d30c94034c6d500d31374034c43d00d31404034c95900d3074c034ca2100d3099c034c1ad00d31c04034c36500d3223c034c5fb00d301a404fc037013f27ac53f406180be018650d806192b201860e9806194420186548806181620186540806184ce01860d680618e0201861b2806195160186030809f911e027e294809f887a027e192809f8bf6027e26e809f8daa027e034809f94fa027e0ee811680d31c24034c25300d318b4034c57900d310c4034c13f00d321343ff406195160186548806181620186540806184ce01866728061835a018665a806180be01860e98061943601864ac8061856e018612280618bfa018623f8061855601861128061829a01860a58061835601860d980619b5e0186792806186ca018671280619512018679b806198120186008806184ee01862a0806183ba018653f80619aee01865498061830201860d0806180c201a628680698d6a01a62ef8069859a01a666d8069826e01a6653806989ae01a62b78069997a01a66a48069846201a666b80698ae601a615c8069801601a66a280698aca01a62b88069846601a616d80699be201a62b58069800201a605f80699a6e01a6034809f9a9e027e069809f82e6027e2fb809f8802027e23b809f8166027e1ac809f86c2027e22e809f898a027e24e809f950e027e6fb809f9d56027e10b809f8ada027e03d809f8dce027e3e8809f94f2027e20b809f858a027e202809f8736027e6f3809f9d36027e04f80a19bfa02861cc80a18092073a034ca9100d302c4034ca8100d3099c034c05f00d3052c034c14d00d32a2c034c2ab00d30044034c1dd00d329fc034c0bf00d334dc034cdaf00d335dc034c50d00d306b4034ccb500d33024034c1d300d3286c034c95900d30adc034cce500d31ad4034c13700d315bc034c23100d30914034c5fd00d3336c034c4d700d33524034c06100d30b34034cca700d332f4034ccd700d30ae4034cd4500d31594034c57100d308cc034c2db00d311fc034c57300d3002c034cdf100d315ac034c00100d33c94034cf3700d31504034c18100d3177c034c1a100d32a4c034c27700d30894034c1ab00d306cc034c36500d33894034ca8900d33aac034c3f500d31f44034c40500d33874034c4a500d30284034c07b00d329e4034c70500d302bc034c06901d337dc074c0c101d30b44074c24301d3085c26640c1826e03062b780c18462030620280c1849a030630e80c1821e030600d80c18456030609280ea81432a44050c0b1014336bc050cd77014329fc050c50d01433024050c6b5014304dc050c56f014308c4050c3f501431f44050cded01430914050c5fd0143336c050c4d701433524050ccd701430ae4050cd4501431594050c571014308cc050c2db014311fc050c5730143002c050cdf1014315ac050c00101433c94050ca870143067c050c361014102fe32380bf871a0b62050cd7701430914050c5fd014329fc050c6b50143336c050c4d701433524050ccd701430ae4050cd4501431594050c571014308cc050c47f014315cc050c00b01431434050cc09014304dc050c56f014308c4050cdf1014315ac050c2db01433894050ca8901430fd4050c7d101431014050c39b01430314050c0a1017f02cc05fc103017f094405fc0bf01830304074c51d01d306940c7405f9522017e058805f9502017e0d6805f8e02017e1b2805f9512017e510805f8556017e50d805f83a6017e4ac805f80be03a614080e9802203a63ac80e98a0203a653c80e984be03a602080e9832203a613980e9867603a628980e984fe1d1202fceab00bf2a2c02fca9100bf02c402fca8100bf099c02fc1d300bf286c02fc95900bf0aac02fca2100bf06b402fccb500bf339402fcdaf00bf3c9402fc70100bf0d9402fca8900bf3cdc02fca7f00bf35dc02fc50d00bf1ad402fc9eb00bf09d402fc05f01d31604074ca9301d30604074c03701d329e4074c58901d30d7c074c36101d30b34074c5df01d3097c074c62d01d3136c074c54b01d31de4074c40101d334dc074cd4f01d3090c074c63d0e11017e755805f9516017e548805f8162017e540805f84ce017e672805f835a017e65a805f83a6017e50d805f92b2017e15b805f848a017e2fe805f88fe017e155805f9442017e36e805f9b5e017e792805f8e02017e1b2805f9c4a017e544805f9e6e017e286805f8d6a017e05e805f93d6017e13a805f8b02017e66d805f9526017e0c0805f806e017e53c805f859a017e26b805f8256017e2ef805f8676017e12f805f994e017e6a4805f9aee017e390805f8082017e3bc805f997a017e2b9805f9a6e017e66b805f8016017e6a1805f8572017e2b2805f9a7e017e2b8805f8ab2017e119805f8ade017e118805f9be2017e2b5805f80be03a628880e983d203a628480e981be03a607481678daa))) (q (q (ReplayFast.packedGroup 6 0x27c4046c46f011b3bf4046cf37011b1484046c581011b0b34046ca1f011b2564046c949011b1b44046c2b7011b0e1c046c6fd011b09bc046c08d013b329c04ecd51013b336c04ec561013b135c04ec571013b350c04ec233013b155c04ec069013b15bc04ec231013b02740c1cf250307177c0c1c22102c9049e0ef81279502049e05a8127800a049e0f381278306049e13081278672049e549812794fe049e1cb81278326049a0c1ca7f03072a440c1c397030727c40c1c183033f064c0cfc6d1033f0e1c0cfc6fd0481064e1cb836c83070b3c05aca91016b116c05aca7f016b0e5c05ac1df016b2a0405ac24f016b05cc05aca89016b061c05ac1bb016b001405ac183016b29e405ac0b503270ccc0f3419187b206461e7819183d60646549819188ee064613087aa8247077c091c4c71501027653c809d9be202760ef809d9b5e0276672809d9a6e02760b9809d9c4a0276544809d82aa02760a6809d86560276290809d9d560276057809d83ee027609d809d82d602760b1809d87e2027665a809d8b26027665e809d87ea02763e8809d84b20276114809d88a2027618b809d824602720c3c1f9030f07ec0c3c0ad030f2aac0c3c4af0969060e1cb83fc82f711340bcc3970969014e029817986aa0dda0b9c10314fd059e65a849c825732f4095ccbf025732d4095c17904a1045e11081e682070544081c14d036d03be32380ef8dee02fa03bc45b152100be41d83f2800f2a44003c42d000f001c017c38b005f2a2c017c33f005f116c017ca8b005f076431640078e0e001e07780078672001e0178007800e01de1308077952601de4f5838e805f1acc0814007822e001e383800781de001e19c8007805e001e0038668805f03bc017c3c9005f2a4c017c991005f256435d40078c8e001e04f80078772001e53c8007815a001e383800781de001e19c80078256001e0ad800780ee001e4c880078c46001e4ac800783be001e5498007800e00be144802f81d600be088802f951200be326802f83da00be03f802f8d9200be209802f805e059e0b181678982059e0a381679522059e3198167900a097a0a3c17b028f05d41d5412b813e04ae3ce838c822f191c08bc09f022f10b408bc707022f03bc08bc339022f0c7408bc11702570d3c095c9ab02572a4c095c2130791027e383809e822f1c1c08bc3390cd1040e19c866881df077c14740eb885a03ae0c980eb868e03ae077838c81d3162425140db825e34da061c1af01870aa413640bf8d4202fe03b84c0817b01dc35040b1997a3372050c64701431c3c04fc12f0e6501ee016807b804200ca034c56b00d3172c034c77b1bdd018616d8061880a018670e80619c4a01862528061951201866f680618e16018616f806185a208d202fc41300bf015402fc0ed0d41009650d8025804a2a2a024c33b009314f43a2402586ca0096544802580be00960308025952200961a5802592a6009603a8025950e00964a4802592b200960ef8025855600960128049952601262a08049851e0126008804986e2012603480498a7a01261a080498f7a112a012c959004b2524012c061004b2a44012c05f004b29fc012c703004b00dc012c33b004b02f4012c2ab004b0d94012ca89004b0d2c012c953004b01d4012ca87004b0094024c6f1009311dc024c40100931d0c024c4c500930104024c409009306e4024c8bf00930e4c024c39500930f9c024c3e50093126c024ca7900930584024c0a50093012403dc54b00f70fac03dc45f03ed01260208049917e012624d804994f20126112804987ee012600c80498066012602a8744804b3aac012c1df004b36bc012c061004b2a44012c05f004b35dc012cce5004b29fc012c6b5004b13bc012c47f004b2524012c959004b0adc012c50d004b1604012c2cd004b0234012ccdb004b135c012cd49004b15cc012c00b004b329c012cf25004b3cdc012c703004b0604012c5df004b0d94012ca89004b0d2c012c953004b01d4012cdf7004b2a1c012ce25004b353c012c561004b15c4012c233004b172c012c02500930d04024c5c70093113c024ccb5009310a4024c391009332f4024c2170093335c024c6e700930ae4024c41700933514024cdef0093155c024ce05009315bc024c001009308c4024cdeb00933804024c09f0093053c024c07b009329e4024c01d009302bc024c1610093009c024c25100931474024c2b300933504024c54f009315b4024c7d100930b14024cde700933a64024ce9b00931764024cdfd00930e64024c4f100930064024c3a500930a2c024c0330093051c024c04905a9027e792809f9e6e027e030809f9522027e0ef809f80be027e53f809f8e06027e0c0809f8bbe027e01b809f817a027e6bb809f86ca027e544809f8696027e4a9809f80ea027e4a4809f92b2027e6d7809f99ca027e6a7809f9d56027e19d809f8a1a027e2c0809f859a027e35a809f950e027e020809f813e028612180a19a6e02861f580a18e0e02860c380c2813f3a6404fc4db013f13a426740259d5600964ac8025929200960308025952200960ef802580be009653f80258e06009601b8025867600964a980259e4a009679b80258342009605e80258d6a009628680259aee00961b28025951200961a5802580ea00965438025856e00966d7802599ca009618d8025804a) (ReplayFast.packedGroup 6 0x128c13aca8704eb1624143427380ee071a137c25f095109b60ca81ea84d3052c134c15304d32a2c134c83b05c1099e23e8a9084bf11d4548425986b62a42129c3591521093624a8a9084870f7c548424188ee2a4211bc3cf152108d61f28a9084670d7c548423186c22a42115c3d91521084e380854880d70934035405f80a2017a0cac1b70329064e0db819283df1bac5484183870a060a017c02f1515030e0ac80c283cb06dc3e040638a72018a072cf2501cb161c07241779e4a05da005c17900170bfc00541e182f207862b9800a83bb05e40eec5690015039679280e5846e03920edc2c10599074e2c082cc820705e408141d182f212320e7c17905e907360bc87b6836f093c0b9402f805e02720a3c173028f09840a3c339028f1c1c0a3c4cb028f138c0a3c7ad028f12640a3c547028f02540a3c66b028f19940a3c147036f2a1c0dbc0230c6501b6038806d85fa01b603684fe83672a2c0d9c83b03670f4c1f641af8996287a0b7c18502df05bc1e141a5889a07820bdc50907fd05460a8817b829a05ee00c817b82f629f205fc647017d067e0bc86e8832b05ac232419382c2064e0dc87c0832325e42bc4087810e2a4208bc333022f10fc08b4187849a1a920c1c467092500c601881e682f729fc0bdc7a30a8d04ae116812a82f3077c6d7417383be2a020b4c42d02d3106419541679522059e2a681d082ab0d2c0aac3b302ab079436c402f87fe00ba096c9eb143d049e19f8127917604161a6851081f7054c07d410385f608ca058c2c9016317f4058cd4701631584058c56501633544058cd4301631224058c4d70163329c05840fd8da6289a077c6d506d5035654480d5878e03561bf82f68057191c01540d1849603463b58186816b0654548408d81a6023606a8a7c804f040c013c389004d014e22684f2804f123c29740198032009e0ef8a8080330064013c2ed004f1e940124019804e006600c8053825e009200cca91003302d400cc477003329fc00cc053003312ac00cc17300332a2400cc2610033009c00cc08d0033054400cc14d0033124400cc0ad003312a400cc0e7003303dc00cc3330033001400cc35f0033079c00cc01901a30704068ca8701a3064404e401994f200660e680198032034611180d1807600ca05aca7f016b2a4c05aca91016b009c05ac173016b2a2405ac08d016b29e405ac25f013b053404ec155013b1614545405394fe014e1cb8053804e014e002805380ea014e046805394f2014e029809d950e027653f809d813a02d64f880b5816a034650f80d18da20ed205ac14d016b054405ac155016b0b8c05ac0b501a30ce418240b5813a02d653f80b5804a02d654880b585c602d616780b5869602d605a80d185e6041205ac027016b027405aca7f016b009405aca91016b001405ac397016b01d405ac08d016b29e405ac2ed016b0ccc05ac0d1016b053405ac155016b02d4077c3e70259034602a80d18c0203462128420816b009c05ac285016b191c34b409d804e027653f809d872e027603a809d95220276046809d94f20276002809d82e60276544809d81a2027620e809d86b202761af809d83ce0276300809d88460276083809d80a20276077809d950202762c4809d829a02760aa809d813a02d614280b584c202d62428a92813b009c04eca7f013b0e5c04ec075013b2a4404ec08d013b29e404ec005013b05cc04eca89013b034404ec41d013b0d6404ec35f013b079c04ec601013b108c04ec107013b014404ec0ef013b2a0404ec09d016b249405ac91b016b0d3c05ac24f016b29fc05ac397016b154405ac0fd016b2a4c05ac33903b50276013809d94fe02761cb809d80ea0276548809d811a027653c809d800a02760b9809d95120276068809d883a02761ac809d88460276083809d8c8e104a046c3b902f501d603e84bc80af254c50f403782d21ab2013ca7f004f009c01bc0b5006f27c450f4027811a009e09380278376009e0ef80279502009e05a802793e2009e012802785da009e1cb8027804e00de1908037830e00de1408037952200de0b98037951200de0a6803782aa00de1a5803792a600de368803780ea00de1c38037950e00de2ca8036804f009c02bc0b500af27c423740279d56009e0b98027811a009e09380278376009e0ef80279502009e05a8027804a009e176802780ae009e04e802783ee009e1cb802787fa009e53c802782d6009e09d80279522009e375802783d6009e77e80279e4a009e6d780279aee009e69b802799ca009e35a802789de009e6a380278a42009e2c08027859a009e0b18027996a009e16480278036009e0138167845a059e095816799ba059e14b81679a86059e2b281678ae2059e11981678262059e2b781678462059e0b381798ada05e63e88179802a05e62b98179801605e6034817982da05e679b817982aa05e60a68179865605e61688179811205e623b817984c205e61818179812a05e61428179950e05e63008696813b001404ec0ad013b029404ec4af02f1023653f808d876a0236548808d816a02360ef808d9502023653f808d93e202361cb808d811a0276167809d8ed200da046c1df011b02d4046ca91011b117c046ca7f011b0e5c046c44d011b36bc046cd77011b34dc046c015011b3394046c6b5011b13bc046cd47011b15cc046c00b011b)) (q (ReplayFast.packedGroup 6 0x12e1da804b87f6012e3be804b849e012e03b804b809e012e544804b8096018e37d8063843e0642027ca8b009f143c027c24f009f0084027c6b3009f1a9c027c6ab009f01dc027c3b5009f0e24027c3fb009f1df4027c111009f018c027c3c5009f0fbc027c04f00eb05f4543404f8c06013e0be814280972a2c025c50f0097093c025c07d00970084025c6b300971aac025c3bb009729e4025c07700971514025c161009702b4025c19500970ed4025c3fb00971df4025c3890097009c025c36d00971d84025c7750097013c025ca87009714f4025c6030097012c03ac16f0905012e013804b80ee012e545804b8a1e012e03e804b8776012e53c804b815a012e0ca804b849e012e2a2804b82c2012e010804b86da012e3b0804b8eea012e027804b950e012e359804b8d4e012e355804b876a012e1c4804b87f6012e3be804b80960132027c095009f1ff4027c311009f107c027c453009f0e44027c25b08e1013601b804d80ee0136127804d8c76013629e804d8c061a5a025c70100971be4025c04b009b2a1c026c53d009b10dc026c603009b1894026c527009b0c6c026c0c3009b113c026c391009b03f4549404b8ffa06d201bc1b7006f01dc01bc075006f00dc025c04d0097013c025c2a100972a1c025c04b01430084050c5290143143c050ca7901431b24050c323014302fc1664037836e00de29f8037951200de0508036808b0354022c31b07a100de294803794f200de0b18037804200de013803780ee00de01b8045808a029e01581fa808b29f4022c1bb0089028603b80a1836e028601080a1847a028629480a18a1e028636e80a194f2028636680a1823e122a022c1b7008b29f4022c1b9008b0114050c2d30143079c050c23500b900de1218036804301dc010c021014301f4050c0a7014304e4050c1ad0143191c050c17d0143048c050ca870143028409fc949065d008605380218272008603b8021804204fe0b6813f828a04fe36f813f901204fe370813f942204fe226813f94f204fe0b1813f82c204fe0b5813f955604fe0fc813f849604fe32b813f872e04fe1d8813f871604fe09f815b82e6056a09fc953027f092c09fc44d027f29e409fc07f027f01dc09fc027027f2a2c09fc77d027f18b409fc579027f0c6c09fc13f02eb03540bac1f102eb1a7c0bac3e702eb128c0bac45302eb10540bac39102eb079c0baca9302eb06ec0bac19b14f905ce3d18173866629f2010c02102e70a1c0b9c0770d45056e549815b80ba056e12f815b84de056e02d815b88721ada010c0a700430aac010c0770043009c010c14500431514010c1f3004307ec010c35d004300840adc63f02b7022c0adc2af02b7132c0adca8902b72a4c0adc1f502b7097c0adc26f02b701740adc05b02b710e427e414580ee0516053814582da051609181459422051628081458c7e05160a28a78814f0a34053c2ab014f056c053c077014f05cc053c0a702eb14040baca7d02eb29e40bac26102eb2aac0baca9302eb07e40bac9eb02eb092c31f40a782da029e09c80a78a02029e53c80a79556029e36f80a78386029a0b9c15b02e701dc0b9c28d02e70aac0b9c02702e715140b9c1f302e707ec0b9c35d02e700840b9c63f02e7022c0b9c2af02e7132c0b9c17302eb2a240baca9302eb07d40bac25f093d056e0ad8175950e05d603b817c82b704e40adc289017f14f405fc0f9017f09cc05f413980ee04e6380813982b604e637d813982e604e638081398a0204e653c8139827205d654980fd81fa046a09cc28d02730aac09cc2d5027318fc09cca7d0273070c09ccaab027105ce1448173851a05ce013817393d605ce3ce8173862a05ce5498173951605ce3be81738af205ce18d8173889e05ce275817381f212a20adc70102b70a340adca0f02b714040adca7902ab0aac0aac3730c7d03b653f80ed8d4e03b63d3863e807300e45444075849e08f2013c4d9004f06dc013c02700eb29f403ac3b300eb143c03ac54500eb149403ac03d00eb0cdc0f7402b825e00ae01580758ed601d2013c02701db103c5444027836e009e26c80278e6a009e01380ed891e03b60db80ed89b203b619680ed8e0203b614680ed840e03b6292836a804f29fc013c1b7004f1364013c735004f0cb4013c701004f0a34013c02701db0aac076c5bd01db0554076c15b01db12dc076c0ed02e7011c0b9c41f02e7062c0b9c17502e702541e14155836e055626c815584960556292815481d703ac0b940c182f20302030c17900c1001e003817281c303840b941df83be0a2a0c4c18902e504d60bc8134814705e4051406f80de05ca03cc17900f10b660ef83a085ab077c23d422f82f208ba12bcf2504ad03d60bc80f483433c940d042d182f21f420c7cf25031d02267928088859f15040b942cd83be145a163c50702e50b0e3268172858319840b9424f849e05ca156c3d702e50aae19c8172855305e41df401183be0042153c5f902e504960bc8124853f3c942ef421b82f2086a14ec179058d06ae0d58172828305040b9427b84f605ca13cc27902e509861308172851f077c145428d83be0a3a144c1df05110a1e0ef828c835b06b40b94047891e011e02382878cfa0a1e33c86d685033a640cf40bd817a1a5a13fca8b04ff0ffc14342778b1209de1188277850e2a1a13ac4c304eb) (ReplayFast.packedGroup 6 0x3e08c800f912a003e34d800f883e003e106800f8496003e01e800f8cd6003e25b800f8042003e2e8800f801e012e2dc804b8b6e012e298804b8012012e05d804b819e012e19d804b931e0452024c00500930124025c2ed00490126002804994fe01265458049862a01262948049805a01265438049912a0126025804994fa012629e8049807e012601280498fb601263e980498c5a01260708049825e0126061804980920146293805192b201464c78051830a014616081e8809700b4025ca87009729fc025c005009700fc025c04b00a32a2c028c89500a30b3c028c12d00a30334028c2ed00a3046c028c62d00a30384028c6d500a31b4c028c8c500a307c434f404f8456013e20681a2809b2a1c026ca7f009b0db4026c331009b14f4026c95d009b0f0c026c121009b1a9c026c761009b0134027c203009f1fbc027c437009f1be40ce404d891e0c92025ca9300970904025c74300970014025c261009700b4025ca87009714f4025c03f00970094025c52900970bb4025c12f009729e4025c1ef009717bc025c4ab00970f9c025c0f90097077c025c43900970b1c025c4f5009701cc025c05b00970294025c13b009707ac025c00900970194025c1d50055011611581a2807f00fc022c077008b0bb4012403f835a00fe01f8045836e0116755804599ca011653f80458d6a0116277804588fe0116286804583a601166bb80459e6e01160638045950e01166fb8045846a01160e3804583960116255804580ba01161198045808a012e025804d84f2013607c804d81ee0136078804d81ce0136604804d97de0136059804d845a0136026804f889a013e029804f866a013e284804f8296013e06c804f9a6e013e242804f8656013e6a3804f9526013e0d0804f80ca013e0f0804f8482013e25d804f8526013e2e4804f9a9e013e66d804f852e013e1fa804f8ac2013e6a1804f85a2013e0e8804f8aae013e18c804f839a1012026ca7f009b1434026c1d3009b08b4026c1b7009b08d4026c4ab009b107c026c05d009b3394026c6b5009b13bc026c47f009b35dc026cf37009b29e4026c163009b0624026c04f009b29f4026cd4f009b0134028c4bb00a30a4c028c1dd00a31e8c028ccdb00a30a5c028ccd700a32a4c028c1a100a33524028c2b900a31584028cd4500a30744028c55700a301a4028c1cd00a30144031cd3700c707dc031c3f500c70b44031c06300eb257403ac48f00eb044403ac7610241018e544806380f60e6a028c12f0049013e11a804f816a013e281804f9526013e09782ce809b29e4026c189009b058c026ca7f009b29f4026c381009b19bc31b404b83be012e026804b809629e2026ca87009b2a2c026ca7f009b0724026c44d009b14d4026c463009b13ac026ca93009b082c026c62f009b0384026c621009b22cc026c8bb009b1f5c28a404b83be012e155804b883e012e53f804b82c6012e057804b80a2012e0c4804b8422012e53e804b8702012e3378636808b031c022ca87008b08d4022c1cb089100fe545803f835a00fe11a803f838e00fe144803f839600fe07c803f807e01161e88045863601162538045802201162658a1e807f05f401fca87007f06b401fc235007f072c01fc3d507a100de2268514806b29fc01ac38b006b1c5c311402d800a00b6016803585da0092016c231005b1ff4251402b8e0200ae29e80bc800b29fc00240278df613da010c4a30043024430d400580ee001601380058096001603f8005889a0016247800594f200165448005805a00160db8005862a00160028021804200ae0158035806a00de04a8037853200de3fe803783c600de188803786d200de02e803788a600de17c803784c600de0498098806b00dc01aca8b006b01dc01ac04b006b123c01ac1b7006b008401ac02b006b1b4401ac6c9006b1acc01ac6a7006b1aac01ac07f006b0c5401ac005006b113401aca79006b2a1c01ac53d006b180c01ac03f006b29f401ac019006b00d4022c4bd008b0114026c1e9009b0894026c333009b0294026c30b03cd01165438045912a011624780459512011626e804580fe011603b8045844e011621b80458a4e0116312804583da011618d8045887e01161b481e6806b012c01ac1b7006b008401ac6b3006b1b2401ac6ab009900b60db802d80ee00b6025802d80fe00b6247802d951200b618a802d800a00b601b802d8df600b6226802d94f200b6010802d8d5600b6359802d8d9a00b61e0802d805600b6027802d806a00b60f3802d814a00b601681f8806b00dc01ac021006b01dc01ac04b006b00d4022c4bd008b1dd4022c761008b0ec4022c6fb008b1b34022c6ab008b1acc022c3c1008b1a7c022c4dd008b1354022c49f008b107c022c25f008b099c022ca93008b11c4022c41b14f900d601b8035804200d635580358d6600d61e08035809600d6366803580ee00d603f8035891e00d65448035862a00d600280358df600d6226803594f200d6056803580fa00d6292803581a200d60278035805a00d60f38035844e00d61c48035803200d653e803582ba00d634b8035950e00d62e78035812a00d620f803584be00d605584b6800b2a2c002c027000b001401ac77d008900b653c802d805a00d60ae80358d2e00d6543803580aa00d2027c183009f0964027c367150d012e545804b8a1e)))) (q (q (q (ReplayFast.packedGroup 6 0xee012803b85da00ee545803b812a00ee3a1803b9d5600ee267803b94fe00ee35a803b99ca00ee01f803b996a00ee604803b8a1a00ee026803b891200ee09b803b81b600ee025803b839e00ee6bb803b8ada00ee168803b9bda00ee0e9803b816200ee0e8803b85b600ee277803b88fe00ee164803b99b600ee26b803b9a9200ee0f0803b80d200ee01a803b952600ee043803b80a200ee0dc803b836e00ee01a803b952600ee002803b804a00ee176803b810e00ee6bb803b99ca00ee53f803b8d6a00ee277803b88fe00ee01f803b996a00ee286803b83a600ee164803b99b600ee26b803b9a9200ee0f0803b81b600ee058803b83a200ee034803b981200ee026803b891200ee09b803b809600ee0e7803b85b600ee2b6803b85a200ee6f6803b812a00ee267803b951600ee755803b950e00ee3a1803b80a200ee130803b895200ee070803b825e00ee01d80578446015e071805781ce015e0fb80578276015e142805782da015e3a68a7880a32a4c028c26100a30064028c4db00a33cdc028c18100a30a7c028c4c500a3032c028c4cb00a3079c028c46f00a3000c123403b836e00ee012803b85da00ee097803b8076014636e81f6809b00d4026ca93009b0bb4026c087009b04bc026ca7d009b0904026c261009b17bc026c4ab009b00c4026c22b009b032c026c065009b06e410e404b83a6012e244804b994e012e65e804b99ae012e15c804b9a7e012e2a7804b84e2012e1758d4e808b29fc022c4e1008b1444022c1e9008b03741b64035836e00d6012803585da00d60be8035950e00d601a8045808a012e545804b809601365228040809729fc025c9eb00970974025c041009722cc025c8bb00970cfc025c20300971b44085404994fe01264f58049951601260208049948a049a022c035008b06dc022c025008b0bb4022ca7f008b27ac022c17d008b2a1c022c03f008b052c022c14d008b055c022c15f008b287c022c0e1008b03bc022c4bd008b0ca4022c041008b0e7c022c3b1008b2904022ca45008b1374022c6d3008b1b44022c1f1008b083c022c69d008b14b41f74035836e00d679b803582ca00d614f8035804a00d6176803594fe00d64f5803582fa00d65438035951600d650f803581c200d60228035806a01263d1804983ae01260c68049854a01264d58049837e012623880498e360126462804992de01260ab804982be01260ac80498a4e01262968460808b35dc022ca7f008b1434022c1d3008b3394022c03f008b32d4022c1b7008b0094022c0db008b02c4022c1d1008b1ad4022c005008b3024022ca8b008b1f6c022c9eb008b287c022c959008b0adc022c137008b0734022c2db008b329c022ccbd008b2574022ce25008b2a24022c737008b3aac022c2ed008b015c022c17d008b37dc022cefd008b29f4022cd51008b08bc022c0d3008b0fd4022c593008b0b44022c3f1008b1344022c405008b013c022c083008b3874022c135008b0494132403194fa00c61108031848200c2016c077005b06dc016c1e7005b147c0bf400f8cea2a2a002c005001f003c016c2ed0049003e024800f801e00b6146802d8e0200b6022802d805a012e543804b8a7a012e01f804b8c7602f2007c045001f0eec007ca79001f00b4007ca87001f003c025ca7d00970064025c3fb009710d4025c389009701f4025c0ad009714f4025c04900970014025c2ab00970a9c025c261009729fc025c02500972a4c025c2ed009706f4025c0ed009718ec025c155009710ac025c38f00971aac025c60300970eb4025c04d0097030c025c1710097149c025c43700971fbc025c6e701ad01160168045950e01160028045809601160228051804a01460248051850e0146007805194fa0146176805194fe01460028051825a0146549805181f217ba022c005008b0124022c04b008b1404022ca79008b0dac022c4dd008b022c022ce25008b2a24022c4bd008b0a34022c701008b0144022c02d008b37dc022c53d008b3394022c00f008b3544022ca7d008b3cdc022c03f008b32d4022c953008b2524022c959008b03bc022c6d1008b3bf4022c025008b0adc022cccf008b0bb4022c0db008b04bc022ca0d008b0dcc022c245008b13bc022c1ef008b011402dc01500b7030c02dc63f00b7336c02dcd4700b729fc02dcd7700b7077402dc10d00b7135c02dc56100b7143402dc33100b7350c02dc1d100b7074c02dc55700b701a402dcca700b7073402dccbd00b7016c02ec3e700bb180c02ec4ab00bb085c02eca8b00bb3aac02ec24100bb07ac02eca9300bb022402ec2df00bb1cdc154405b8c42016e293805b827a0a42025c00f009729f4025c04900970a9c025c04b00b7001402dc02500b70dac02dc50100b71b4402dc15514f1012e002804b801e012e53e804a80a3014402dc40d00b7022c544405186960146007805194fa01460248051800a014629f8051951201462038051805601460dc8051809601461468051804a01461768051825e084a025c2a7143d00ae0f5802b83de00ae1768024801f003c015c02d150d003e024800f801e00ae015804b85da1cd2015c0050049003e002800f804a003e024800f807e003e015800f851a003e155800f8512003e29e800f85da003e097800f8d46003e07c800f81e6003e545800f8ee6003e254800f83f2) (ReplayFast.packedGroup 6 0x1cd401dc03f007702b401dc0af0077009c01dca79007714d401dc6970077150c01dc80307a100de6a780379aa200de1448037851a00de10a8037840e00de254803781e207e201ac01d006b1cd401ac01f006b2a4c01acd51006b04bc01ac025006b00d401bc701006f29fc01bc09f000d00d66a78035803e00d65498035825e00d601f8035803a00d639a80359aa200d65458035803200d605e8035849200d639d80358e9600d63a480358e6600d61c68035917600d643f80358c4e00d63fd83d0803f353c00fc035003f007c54340358482070200fc01d003f353c00fc261003f0b5400fc701003f090400fc03f003f1b7400fc01f006b01dc01ac735006b12ac01ac33d006b0f9c01ac697006b14d401aca79006b064c015c077005712ac015c743005710e4015c085005712c4015c2550c59007e002801f803a007e16c801f803a007e6a7801f85aa007e380801f84c2007e120801f807e007e39a801f8956007e1ed801f87ce007e21c801f888a007e220801f8d2e007e29a801f94f2007e00f802b822e00ae0978024803f01b400fc071003f020427f401d836e0076012801d9d56007600e801f836e007e0af801f803e00ae543802b806a00ae79b802b8a7e00ae015803783420f4a015c1b70057007c015ca87005735dc015ca7f00571434015c1d300573394015c03f005732d4015c0db005702c4015c1d100571ad4015c00500573024015c04d00571224015c1370057012c015c1cf00570b6c015c56d00570b44015c405005713bc015c47f00570b24015ccdb0057135c015cd4900570784015c06900570074015c15f00570564015c027005702bc015c03500572a4c015c2ed0057021c015c157005704bc015cdf700570894015c14d0057052c015ca8900573894015c18700570e6c015c04f0057043c015ce1d00571294015ca8b00571ad4015c4ef005711fc015c50d0057074c015c2c90057336c015c4d700573524015c1e1005702c4015c1d1005701a4015c00100573cdc015c4490057014c015c01b0057028c015c28300570304015c29d0057353c015c0b7005704ec015c18f00570b7c015402794f2009e32481a4803f06dc00fc17d003f0bb4012401d95160076755801d836e0076012801d85da0076002801d82fa007601a801d9526007601d801d848200766a7801d94fe007635a801d99ca007601f801d996a0076604801d8a1a0076026801d8912007609b801d81b60076025801d839e00766bb801d8ada0076168801d9bda0076202801d89de007623f801d83a60076164801d99b6007626b801d9a9200760f0801d816200760e8801d80d2007616d801d8002007679b801d8302007614f801d803a007e0d0801f803e009e11d80278e72009e160802793e2009e1cb80278656009e4ac8027870e009e162834e803f37dc00fce1d003f000400fc0db003f1ad400fc50d003f02cc00fc251003f147400fc2b3003f15d400fc29d003f02dc00fc801003f386400fce99003f3a6c00fc32b003f0c2400fc059003f22dc00fc8bf003f049400fc037003f162c00fc0df0a2100760db801d804a0076176801d800a007601f801d996a0076604801d9e6e007653f801d9aee007601a801d81b60076549801d810e0076026801d89120076286801d83a60076672801d816200760e8801d8d6a007609b801d809600760e7801d85b600762b6801d85a20076202801d9bda007601d801d848200766a7801d874600760be801d950e00766fb801d80a20076119801d8a460076115801d883e0076070801d8302007614f801d92a6007637d801d804e0076302801d888e0076160801d8476007600e801f9d32007e74d801f8656007e00f80579192015e0a480578716015e38b8057851e015e16180578366015e26a805789ba015e1a38057890e18d200ec50d003b074c00ecce5003b02c400ec1d1003b0b6c00ec405003b387400ec6b5003b02cc00ec251003b147400ec2b3003b15d400ec29d003b02dc00ece19003b0c2400ec3a3003b37b400ec4ef003b11fc00ec2c9003b336c00ec4d7003b352400ec1e1003b01a400ec801003b175c00ec11d003b155400ec125003b105c00ec01d00af067402bc06102cd014670e80518d6a0146286805183a601466538051997a014666b805199ca0146277805188fe0146164805199b6014626b80519a9201460f08051816201460e8805180d201460c08051853e01465498051811a014626d80518166014612880518a3a014615980518aea014614e8051816e0146400805184ae014670c80518bae01464a980518df6014601380518612014608e80518aaa01460928051882e014600d8051833a014607a81e6807729fc01dc6b50077339401dc03f007732d401dc0050077302401dc50d007706dc01dc0250077013401dc489007704dc01dc0db0077012c01dc1cf007735dc01dc56d00770b4401dcded0077074c01dc0b10077074401dc2db007713bc01dc47f00770b2401dccdb0077135c01dcd490077078401dc06900770bb401dc03500772a4c01dcf370077025401dc4cf007712a401dc4ab00772a1c01dc08d00772a2c01dceab0077162401dc0b30077094401dc51d00770acc01dc03b00a3353c028c57500a30a74028c25700a311bc028c83b00a310ec028c4cb00a318bc028c54b09f900ee0db803b800a)) (q (ReplayFast.packedGroup 6 0x43c016c2db005b15b4016c31b005b20c4016c83d005b02cc016ce1b005b0b44016c453005b0944016c4a5005b1014016c3e7005b01e4016c013005b066c0d04007806e001e00e8007800a001e01f80078a6a001e39a8007889a001e15180079516001e003802d851a00b6380802d879600b61b5802d8a1200b61a5802d87c200b6008802d808200b616b802d867e00b62bc802d952600b618d802d8d2e00b61f3802d86a612aa003c005000f0074003c003000f001c016c6dd005b07e4016c24b005b00b4019c1af002100b6155802d8d9600b6012802d941a18fa003c03f000f0074003c037000f1cd4003c44d000f14d4003c4f7000f0ab4003c025000f1a74003c91b000f06a453f40038006001e19a8a78800704bc001c0250007001c001ca8b000704bc001c03700070074001c033000700b4001c92b000720ec001c6fb00070cb4001c9530007289c001c60500070f4c001c3f900070104001ca3100071c7c001ca8900072a4c001c0030077021c0fa402d806600b6016803b952600ee097803b806e00ee01f803b8076010e5458043813a010e02080439176010e1c68043897a010e021804782121cca021ca8b00870104021c8bb008707f4021c09d00870e34021c8c50087110c021c70100870ffc021c3f300870cfc021c5fb0087200c021c80500871a74021c1f10f9d00ee01b803b8076010e20780438766010e0cb80439512010e284827e807700cc01dc02d00772a4c01dca8b0077007401dc0590077001c01dc0af007704bc01dc0370077137c01dc09d0077010401dc3f9007722ec01dca8900770e3401dc4bd007704a401dc7330077092c01dc1090077079401dc3ff00770cfc01dc6c50077058401dc5fb0077023c01dc1ed05f100ce0578033803a0ac2016ca8b005b00dc016c02d00672a24019c48f006729fc019c0ff00671c04019c03300770ed40bd4033803a00ce14680338a1e00ce0758482805b013c016c005005b02bc016c01d005b021c016c007005b103c016c1f5005b05fc016c085005b0b7c016c51b005b3394016c03f005b32d4016cc09005b0f1c016c031005b1224016c70b005b04dc016c01f005b0314016c1db005b329c016ccbd005b02cc016c251005b13e4016c2b9005b00dc016c335005b006c016c2b5005b3504016c54f005b073c016c245005b17f4016ccdb005b0aec016cd49005b1584016c103005b0b6c016ce1b005b11fc016c00b005b01a4016c001005b0afc016c2f1005b0b44016cded005b1014016c17d005b37dc016ceab005b385c016c309005b0e8c016cefd005b29fc016cd77005b027c016c29d005b10b4016c169005b02dc016c363005b0124016c181005b05dc016c239005b15dc016c11d005b3894016c555005b123c016c0d9005b0c841ce4007806e001e00e8007807e001e39a8007800e00b6019802d810e00b6259802d806200b605e802d849200b6023802d951200b6027802d809a00b6016803b8466060a019ca8b006700dc019ca93006700cc01dc83b007700bc01dc3d3007710bc01dc4190077144453f4033800e00ce00e80338e6a00ce01b8033865a00ce0288033807600ce00e8033815e00ce0ff8033800e00ce39a8033865a00ce01b8033807e00ce19a803380b200ce02d803383d600ce0c98033808600ce53e803380be00ce05e8033849200ce019805d808e2a2202dc23700b7024402dc4ab00b7162402dc09300b7044c229405984560166027805984ea2a2202bc20500af1d0c0f54051800e014600e80518e6a0146196805182c201460b5805180a2015e010805783d6015e2c48057846e015e25580578126015e229805786360f42028c00700a30074028c73500a30cb4028c03700772a4c01dc4cb0077054401dca7f007700ec028c14f00a3054c028c4190a2100ee04d803b951600ee13f803b87fe00ee089803b89a60bf2003c4cb000f02bc003c037000f0074003c701000f1bec003c28d000f0aac003c0070077079401dc161007705ac01dc04d00772a4c01dc0fb0075013625880848077132c01dca8b0077054401dc27f00770ffc01dca890077103c01dc11308ad001e00e80078e02001e14680078556001e37d80079516001e2658007815e001e01b80078496001e53f80078c7e001e1c780078d92001e1cb800783b2001e2878007871a001e11380078076001e549800787a2001e003804d863601361ea804d8cea013653e804d845601360c98456807710b401dca8b0077007401dc28d007712cc01dc0eb0077051c018ca7d00630984018403782fa2a1a01ac0670201007e01a801f82fa007e00f8a86806b0bb401ac0770049007e00f8035952600d601f8035996a00d66a88035891200d61228035800a00d660480359a9e00d63f0803583b600d66538035997a00d666e8035803a00d6199803583de00d667280358bfa00d626b803588fe00d66a48035806a00de69b8037887e00de6a18037816200de0058037806e00ee01d804d83f201360d8804d8372013653f804d9aee0136267804d89520136255804d8e860136286804d8d6a01360e8804d95160136755804d83ce013613b804d888e01360f5804d81660136098804d80960136034804d8e6e0136544804d9c4a013677e804d85ca0136169804d833e013679b80888077007401dc035007700dc01dc7010077) (ReplayFast.packedGroup 6 0xfc00bccb5002f091400bc50d002f074c00bcca7002f32f400bccdd002f0a5c00bcd43002f155c00bc1cd002f004400bc1d1002f0b6c00bc3f5002f0b4400bc405002f387400bc4a5002f001c00bc40f002f001400bc17d002f37dc00bc3a3002f3bf400bc6b5002f021c00bceab002f00dc00bc01d002f302400bc4df002f0f1c00bc1f5002f043c00bc1c5002f02cc00bc251002f147400bc2b3002f15d400bc29d002f02dc00bce19002f0d1400bc039002f17ac00bc2bd002f0e9c00bceb3002f005c01dc5e50077383401dc2df00770b9c01dc085007708ac01dc743007713ac22940399aee00e653f80398d6a00e62868039816600e612880398a3a00e615980398aea00e614e80398aaa00e606c80528037001c00dc40f0037001400dc17d003737dc00dc3a30037021c00dc003003734dc00dc01f0037007400dcc09003700fc00dccb5003729e400dc0af0037065400dc1f3003700f400d4033800e00ce2078033800a00ce0be80339bee00ce1d18033803e00ce00180339a6e00ce01f8033996a00ce12280338a1a00ce0e98033994e00ce65e803399ba00ce14b80339a8600ce2ab8033839a00ce008803383a200ce16d8033880a00ce70e80338d6a00ce00e80338e6a00ce0438033951600ce01b8033981200ce41a803392ba00ce1ed8033891e00ce0908033879a00ce3558033815200ce16180338dba00ce3018033807a00ce0ec8033853600ce53c8033832a006e042801b809a006e1c8801a805b29fc016ca8b005b2a24016c835005b2574016c3db005b123c016c121005b0f34016c6f9005b1bd4016c039005b1ac4016c6ab005b0b0c016c045005b180c016c3b1005b0764016c143005b0f1454b401b89be006e77e801b99ca006e755801b878e006e16f801b83ea006e087801b9c2e006e00d802d861200b6092802d843600b62f2802d9bfa00b6709802d860e00b615e802d874e00b6759802d802e00b6712802d85de00b605c83da802f3aac00bca8b002f0c0400bceb1002f146400bc239002f05dc00bc0e5002f060400bc3a9002f1cdc00bc2cb1d5d005600e80158e6a00560438015849600565458015800e00560018015806e005601f80158df600563bf801584fa005653c8015951200560578015832a00560f98015807a00560378015865a0056026801583ea0056201844880231594008cd4700231ad400b400f810e003e026800f8966003e01e836e801714b434b40018006000669b8001802a000600f80019aee00060ee8001807e000665a800189120006122800194fe000635a8001812e00066a380018ac200060e8800180d20006286800183a600066538001997a000666e8001852e00066a180018aae00060e6800185b60006000800b800a002e01b800b9516002e0be800b9bee002e00e800b9d56002e003800b9812002e1fa800b85a2002e202800b9bda002e70e800b8016003e059800f84a2003e28e800f8566003e2ba800f853a003e05b800f9002003e70c800f9d32003e74d800f8612003e276800f917e003e267800f80a60302005c10f001708ec005c4b3001701ac005c18700171f34005c4df0017003c005c40f0331001e00180079a6e001e00a8007803e001e00e8007800a001e6048007807e001e65a80079e6e001e003800b94f2002e057800b83e6002e0fc800b99ca002e0b0800b82d6002e016800b9516002e755800b8d26002e021800b8912002e122800b8bfa002e6a3800b8ac2002e00580118066004601d8011810a004653f80119aee00464a9801192ba004638580118a1a00460e880118022011e54480479c4a011e0258047826e011e034804789ce011e272804785be011e14081a080671224019c245006717f4019cd4700670054019c00b00670aac019cf3700673024019ca9300670594019c02500671cdc019c29f006700cc023c953008f2574023ca7f008f35dc023c1d7008f1c2c023cefd008f2a24023ce25008f1434023c1d1008f08a4023c593008f012c023c137008f01a4023c1eb008f0b7c0cf40439e6e010e69b804394fa010e153804384c2010e100804388de010e549804382ca010e64e80439dfa010e39b8043853e010e11785928077001401dc01d006500b600e802d800a00b6019802d803a00b601b802d800a00b6001802d800e00b653c802d951600b6057802d83e600b60b5802d82c200b6349802d9d5600b6672802d847e00b679b802d9a6e00b6604802d807e00b665a802d92b200b64a9802d929200b6012802d808200b615b802d9dfa00b6016803b952600ee0b2803b8e6e00ee45d803b813a00ee14f803b873e00ee2c9803b8da200ee0cd822e805b000c016cd37005b00fc016ccb5005b0074016c005005b001c016ca79005b2524016c959005b0adc016c245005b02bc016c1f3005b0584016c16b005b1c2c016c097005b351c016c015005b007c016c561005b002c016cce5005b336c016c4d7005b350c016c557005b040c016c069005b0094016ca0d005b0044016c953005b0d2c016c037005b2a2c016c16d005b0a34016c701005b0f6c016ce25005b2a24016ceab005b08fc016cf37005b3024016c087005b0e44016c085005b12fc016c2df005b29fc016cd77005b142c016c031005b174c016c50d005b0764016c397005b0ec4016c1cd005b012c016c579005b))) (q (q (ReplayFast.packedGroup 5 0x7e4006c03d001b0504006c02b001b003c006c391001b0934006c453001b09ac006c4df001b00340fa400b94fe002e545800b87a2002e02d800b8f46002e4f5800b83d6002e31f800b81da002e1c7800b8012002e355800b8046002e301800a802700fc009c01d002700dc009c00300270004009c28d00270044009c1f3002705b4009c701002714d4009c44d00271a5c009c9250027246c0d34011803a00460008011851a00463808011850e004601b8011807e0046057801181e2004653c80118ee6004629a80118e6a1a5a000c00300030074000c00100231b740fc40018556000612580018002004654980118022004e5458013806e004e04e80138082004e45d801394fe004e157801393d6004e36580138d92004e1cf8a2680230074008c73500230004008ca9300232a2c008c007002300dc008c03f00230044009c31b002720d4009c6750027009c009c03300270074009c03f002700dc009c2ab00270004009c73500270044009c00700272a2c009c67500272c8c009c83d002720c4009ca930027092c009c27b00270104009c3af00272314009c697002714b4009c01b00272564009ca7f0027004c1574033800a00ce0578033951200ce00e80338e6a00ce0038033806e00ce01f8033852a00ce01980358d2e00d602a80358e4200d60838035846600d601480358a6e00d63a881f4806700dc019c9250067246c01940279516009e59180279526009e53c80278a6a009e22680278d2e009e4018027804e00d624b803587c21212008c00100230aac008c0370023004401ac54307a100ce12580338556086200ac34b0065004654980118e1a004600e80118e6a00461258011806e004601f80118d2e004629d80118a5a004622180118022005600a801a80670ecc36b401b803a006e39a801b8dbe006e22c8a7e802f094c00bc035095100560038015942200562408015895200562c483d08023001c008c011002b284400ac015002f1b4431f4015803a005639a80158dc200560998015952e0056064836c80230074008c73500231b5c008c3dd002304cc36f40019aee000600f80018006000669b800194fe000601f8001996a00062448001848a0006286800183a600066538001997a000666e8001852e00066a180018aae00060e68001802200060e8800185b600061258001855600060038001806e000600e80018e6a000635a800199ca00061fa800185a2000620280019c3a000600a800182fa000603780018856000600080178dc6005e01680178066005e71280178036005e00b803989c600e626780398e86003a00bcd77002f007c00bc003002f34dc00bca7f002f) (ReplayFast.packedGroup 4 0x360f7800d800e0036001800d806e003600e800d851a0036380800d9516003639a800d801a004636e8011808200460fc80119176004624d8011837200461368a78801f0004007ca7d001f001c007c01d001f2a4c007c261001f0b54007c4b30bed002e000800b94fa002e01b800b9516002e41d800b8016003e549800f8bde003e2c483d0801700dc005c00b001f1624224400b8a46002e000800b94fa002e00c800b806e002e134800b803a002e223800b851a002e155800b854e002e017800b87a6002e0828a7e800300dc000c00b00030074000c001001f0a34007c447001f03a4224400b8026002e53c800b807e002e002800b803a002e001800b8002002e146800b8022002e0f9800b82da002e0fc800b807a002e380800b800e002e005800f8232003e010800f80aa003e00b800f8202003e014800f801a003e0f3800f8306003e1ed8a88801b0b4c006c3db1511002e01f800b803a002e01b800b8006002e000800b851a002e008800b83e6002e0b6800b8026002e53c800b800e002e380800b802a002e0ca800b83f2002e125800b807a002e2c4800b801a002e549800a801b0074006c287001b03dc006c253001b08cc006c589001b29e4006c007001b0a34006c701001b000c006c1f3001b05b4006c015001b06ac006c195001b)) (q (ReplayFast.packedGroup 3 0x824004c52300130084004c50d00130a34004cc9d001308ac004c70b001302cc004c70100132a2c004ceab00130944004c693001304ac004cce500131cdc004c51d00130fd4004c22f001302c4004c49d001304dc004c2b300130b44004c59300130744004c1cf001315d4004c405001337b4004c17700130b6c004c29d00133874004c23900130f6c004ca8900133894004c2df0ff1001e000800794fa001e0be80078032001e00380098006002601b8009803a002600680098556002639a80098dba00260fc8009801e0026004801185a600b2007c001001f29f4007c1ef001f06e402b400d801e0036000800d94fa) (q (ReplayFast.packedGroup 2 0x92000c01f00030074000c00500033024000c03f000332d4000c003000334dc000c001000f29f4003c0d3000f0ccc003c43f000f076c003c00b000f3bf4003c007001300c4004c51f0013079c004ca9300130594004c1f3001307e4004c4cf001308cc004c16d001306e4004ca7f001335dc004c2050013) (ReplayFast.packedGroup 0 0x2000e03b800385da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12100000010000000110022010000000100020001000000000520100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12100000010000000110022010000000100020001000000000520100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12100000010000000110022010000000100020001000000000520100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 58, 96, 113, 128, 160, 169, 173, 184, 188, 220, 248, 253, 256] 0x12100000010000000110022010000000100020001000000000520100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
