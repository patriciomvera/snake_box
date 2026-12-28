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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4965d88125973e04965cb81259732049609282598c0e29ea070c01901c3091c070c22701c3092c070c25701c30924070c25501c3009c070c0e104b303ac12ccbe704b32ddc12ccc0104b32e3412ccc1b04b32e8412ccbfd04b32ecc12ccbe304b32f0c5e940198032096612a8bd48033006412cc2491789006612b801980322ed212bc24b04af095c5d2424b849609661138b8e8497091c125c24b16f9091e1228247848e2d82122cb59048b08945ad40eb81d6302200bc017048b0954122c249048b0064122c257048b089c122c24b048b3074122cc1f048b3024122c027048b3004122c0e1048b2f9c122cbd5048b2f14122cbb5048b2e94122cb8f048b2dec075cb6d01d72ac45b740e1981203865ec80e1958a2f6a013cc09004f2fbc013cac917e1005e013801784ae005e00c801784aa005e1248017844e005e1238017980a005e603801797de005e5f8801781d6005e5c78017974a005e5da8017978a005e5ea801797ce005e5f4801797b2005e5e980179786005e5d980179742005e5c68017802e03865b080e196ee03860708b6c802f2d6400bc01716b503ae12580eb848e03ae5bd80eb96fa03ae5b780eb96c203ae0758b5a804f0914013c255004f0924013c019004f095c013c227004f092c013c247004f090c013cbeb004f2fb4013cbd9004f2f54013cbc5004f2ed4013cba3004f2e94013cb97004f2e3c013cb7b004f2df4013cb6d004f2d8c013c02704b32d145a54257844e095e12b8b90844f2e14113c227170d091612a8245848a2f5a12acbc904ab000c5e54245849209161228bc684932ee4124c2291775091600c8245848a2eda00cc25b0033095c00ccba700332ea400ccb9700332e4400ccb85003300645c34245848a092612d8baa848b0924122c2451729092612a824984922e0a12ac25904ab09545b5425984ba096612c8b5684bb3d6c12ecf591685096e122825b84ae2e4a122c249048b09145c0424984aa09261248b6884ab096412ac25516a909667ac82599eae2d0212bc24504af092c5bf4245849209161228b6684930954124c24916a509567ab82559eaa2cfa125c2450497091c5b24245849209161228b5084933d54124cf531679091e122824784862d3a122cf53048b3d4459d42439ea2090e7a78b3884833c34120ca8d1e0d002e0058dca847f002c6e4423d8016371a11dc00b1b8908e60058dc2846f3704005ca831b7d0026004800b960a002a11ac009046b2c0c00540078012001e580800a800b0014003cafb000d08ce002823395f2001a118c00504632bdc003422f801208be569800a80070014001cac1000d00060008003957a000a116c001045b2aec001422b800208ae55c800284530004114cab70005089e00082279566000a112c001044b2ab40014223951e088e5428a9e842b2a3410aca831539084e5428213951e2a6a108ca8304232a3454c420f9282002a100c93f001507d649e800a83d324ec00541e7926e002a0f2c9350015077e499800a83b7244400541d9921e002a0ebc90b00150746483800a839f241400541cd9202002a0e5c8fb0015072647c800a838f23dc00541c391ea002a0e0c8f1001506fe477800a836f002c0dbc8eb001106c600581b191d200220d4c00b0353239c00441a78016069e4728008834b002c0d2c8e30011068e4568006834322a4003419f914e001a0cec87b000d066e43a8006833321cc003419790e2001a0c5c86f000d06264368006830f21a4003418590ca001a0c1c863000d060642e800682f7001c0bdc85b000905d6003817590b200120b8c00702e3215c002416f800e05be42a800482bf001c0afc8530009056e003815b90a200120acc82d0005055e413800282ab1bbc00141538dd6000a0a8c6e90005053e3738002829b1b94001414b8c72002a0a4c6370015050e31a800a827f18cc005413d8c62002a09dc62f001504e6314800a825f189400141298c3e000a090c61d0005047e30d8002823b1634003411b8b16001a08cc587000d045e2c28006822b160c00341138b02001a088c57f000d043e2be8006821b15ec003410b8aee000a084c575000504162b9800281f7154400140f78a9e000a07ac549000503c6291800281df148400140eb8a3e000a074c51d0005037e1fe800881bb0fe400440db87ee002206cc3f30011035e1f78008819f0f2c00440cd87920022060c3c7001102fe1e2800881770f0c00440b9877e0022055c3bb0011028e1dc8008813b0edc004409b876a002204cc00901330eac00540978012025e1d2800a812b002404ac3a30015024e1bd800481230ddc002408f86ea0012046c3730009022e1b8800481130dbc002408786da0012042c36b0009020e1b4800481030d3c00240798696001203ac349000901ce1a3800480e30d14002406f86820012036c33f000901ae19a800480d30cbc0024067865a0012032c00500cb0c9c0034063800a018e192800680bb001402ec321000d016e183800080b30c14000404f86060002026c1a30001012e0ad8008808f0554004404582a60022021c14f001101060a68008807f0524004403d8136001201dc099000900e604b8004805b0254002402581260012011c091000900860478004803f0234002401d80d2000200cc0670001005e0228000802b010c0004011807a0002007c03b0001) (ReplayFast.packedGroup 6 0x11ee131847b952611ee53f847b93d6293a23cca8108f306ac14742c5858a2a1a237ca7b08df10c4237ca9708df183c237c0f70db111b646b8a8a8437086c53e445992da11664b8822288af178c22bc5ed152d111653d8445878a111610984458bd2184a1abc65f06ad1106094844191722a5a218c5530863156c54b442f8ace10be4ae86d6885b20ec216c83f089510a654588d6884f06d4213c6f7051110964b4842592ca088a211c31108950da60d68368884329fc210c60708431b243be441f84d2107e1e3841d8e0e29fa20dc95508371bfc36b432b94fa0cae1958754883326144ec441591420d961b28a868803113c200c3b7080306d434b4219843229f21ffc66507ff1bd434f43fd92460ff648c83fd8d1e0ff611183fd8dae0ff60f386e0806729e4019caa9006700cc53c43f387e639c21fdc3f31ce50fe61f98e7487e30fc476843f794f60fd62f8861087e739ac1f9c2331cd90fc676483f1846a3b2a1f7ca7d07df098410c437b8d660dea1f6c26107db29f41f6c26107db09a41f6ca7f07db1c1c3a943a7874e3a221f3c3a71d150f861d38e8c87bf3bc41efc42b1de50f5e4ec83d5930a0f564c381f2879b29ec1e6c60d079b18441e6c185079b043c10943bd800e0ef21e5c41f0797105c10a43c98f1e1f1a1e3c78114fd0f162cc83c58b5e084a110c22114f90f0e11883c388b20cf21e0c6d707831b841e0c1e706f50efe22d81f2859b0b34543439d95260e7627a839d873a0efe20f82148777184453d43b3925a0ece49883b387662a1a1dcc7bf15010ede22983b795ae113a1daca810f7d0ece18882cb85962a1a1d8ca8b075f20d446b43ad8dae0eb637083ad83ce0eb64ad822285932a1c164c2c9075b2bbc16643ab86ba0eae1aa821087531e243e3417d8cde05f60be8a7c874f3a0c1d3c0051d090e9629883a38c821a821d0c26105250e7627a839d81b613e21cdc40f05e50e5e4ae8a1a872322fc109437d949a2a4a1bdc6ab04450de6549837994920de60cf8a4e819b033410a405580aa0de629b8a78869f22041a7ca93069f22341a7437792be0dde2098a8886eb11441bacaf508990dce0a2828886e3066c1b7c10d04250db653e836d8eaa0db63a7836d8e160dae0cd821286d306d41b4c6470d3d0d9e459821286570cac1abc66d04450d460548a7a869f084c1a7c8b3069f27a4526434d92320d36491822286971ab41a5c6b704450d265458349916623721a3c83f15150d164d38345933e0d1653e8345890e2a4a1a1c3e506870f9c1a0c53d0d2d0cfe2b38a88867702bc07e433991b22a2a19bc64b066f18f41114335896e0cd64fc8a92866729fc199c9f1066717f43c0433191360cc644c833191260cc607e833180be2a1a197c4fb15250cb627c8a92865729f4195c65f06571c243aa43298f7e2a02193c7bf15010b3e1678a86864b3d347ae400180023912191c0011c850c860008e40863f000471f40e181c2342a18ec0e11a110c4e0708d06861f0384682430d81c2340a185c0e11a01005e00b8c9a84b7096c641430984b63202183c25b18fd0c1612d8c7c8607096c63d425784ae3182180c25718bd0bfe12b8c5c85e3095c62d42ef84ae316200cc019189d0bb600c8c4c8497092c61842eb849630ba123c24717f50ba61238bf8816702cc5ef42e781662f7212ac255179d0b9612a8bcc849309245df42e384922ef2092c125175d097612e8b9c85a709745cd4227844e2e2a161c227171109161228b5e858309145ae424384862d3215fc24316950af67a78b3685772a3c4fd42b9951e26ca15bca8f0e450ad63e38a80806f00dc53c421f843e29f2159c65d0567199c11142b1951a0ac64c3846c855f2a04157c24d05190ab653f82ad8be20ab64f8877c8553198c154c67504450a4645f887c84eb2a1c13ac83704eb211413aca8904e30a64162426f930a09be4c381f884db27ac50f426b883a09ae212821484cf02a40fc40019c7200060008e3a81c333f4070c22d19fd00661258019986a006600c80e084cb08c4109424b848e092e12582648033092c00cc0191805091e0598247848e2f82125c2470497092c5f240b397b202ce5ed80ad815a02ce53d80b38b5a02ce0598a7884cb2ffc132cc1504cb305c132c02717f1091e123826584aa2f42123c24704cb09245e04247824a091e1238bb0824b0974092c125173d09765cb825d973201fe03f825d8ad229ea03fc07f04bb159453c401784b6005e00b8c8484b731dc12dc22f18f1005e00b825b98ce31d200bc257002f005c631425798aa095e1158c56802f005c12bc24b04af006412bcc5104af314c12bcc3b04af30f412bc25704b72f8c12dcc0304b7038412dcc3304b3308412ccacf184503860708c1884af30f412bcc3b04af2f6412bcac717b50066125801980322fa2125c24b04af09545e9424b8496095e1248bc28497091c125c2571765005e0928016848f0494123c24b174104960928247844e2e32092c247024b0914092c243024b2ddc092cb79024b2db4092cb6f024b2d7c092cb4b024b2d14092caa7168d005e00b81258496049612b81258032049612a81258492049661c812581c2049660c8125986e04966118125984204965d08125976604965e1812597a604965f48125980604965f1812597ca04965ec812597b604965e881259782)) (q (ReplayFast.packedGroup 6 0xa3c540428985122a02146c28d150118463088a7a8d8f183453d45198a3229e2098c13114f50bde17b8a88867b08c419e42fb85f62a22096c12d14f515e646b8a8a806b00d453c402f805e29e2114c2290af119ae4078a8683d307a433546c58c2629ea35dc1bd0d771c6453e46b994fe1ae609d86b9827a1e0a29bc6a10a6f0e9429bc53701f91ade46b8a8a8d5f0c4454346ad903e2a22351c0af066b014c07e4317907625fa17ac33514fd0bce54482f385ea0bce1798317862e095a34ac9250d2b246c111469180aa1a4629a8691813e29e2344c0c30d13034410846858462219a340ca870d030d84138c31104e3014c138467984c219e653f867993d62a4a045c0830117022c17e466f84c219be53f866f84da2a4a335c1d70b25199e1ab869e8caf261c50d424384862dca2bac5751a21194e2ba8d128c8715d468a46399ad235b231bcd691add18d66b48d6a8c6736446ca46319b22365a317cd911b2515ce2b98da48c5b15cc6d3462b8ae6368a2b8c5711cc918a67478e928c4b15d468b46238aea3462310cd691ae1187e6b48d728c3b35a46ba461b9b22366230ccd911b35185e6c88d9c8c2b15cc6d446058ae636aa301c5711ccd17ee2b88e688bef3a3c74a45f59d1e3a5a2b7c56f1d8d15b62b68eda8ad715ac77245ef8aea346a2f5c5731b5915a62b48f348033006464b45618ac23c5a290c5211e41005e00b8cb28bcf1bfc2f3c70108950e8e02983a380c20e8e1d18a788bcb020c2f2c3950421177e23485df88b627622eec1f30bbb0efc2eec46913b1175e3278a788ba7225c54545d184ce174605485d18406040a053c535014f1504053ca79014f029c07e45cb8d32172e09c869689cb0f1c272c33309c9172649485c78e0a1a5a274ca7b09d301fc274c56309d116fe05685be8b8714e42e1c52b152d16fe39685bf82da07ca2ddc1d7044516e605a82108b6f2a2c2dbc8db0b6318342d8c6110b6306841e245ad925216b6498844a8b4b1a5c2d2c6a10b4b24642c9c13b0445163e1ab86a08b1b17c41e3458b82260f1a2c4c1150b1304641e345878c92161e2af86d68b0b05142c1c0a901f916061df8581808207e22bfc025042115f614c8a888af717a42bdc5f1042515de2cf85778ca21456383873285db1e8c53e42d98a2a29e2168c26305a31ec453e42bf94fa0afe11182bf86ae0afe38d875484bb193412ec64703e5096e544825b8702096e17e825785a2095e16c8a948267021c099c0930265013e0278a94848b1aac36f422786ae1d52075c0eb1821005e00b801984b6006600c822798ce31ca075c0eb044f009c113c2e9182503ae07582278486089e5b98227844e091612e8245824a0916124824584aa09160598245804e2fd2121c2450487090c12bc2bd04af2cd412bcb3304af0afc12bcb4504af2a845a3401984ae006600c82ed85d60bb661182ed98420bb61768577987615de5678c3c8aeb343c2bac6fd1a1915ce53f85738ae615d654985759b4215d63d58d9e8ae736842b9c2691b3d15c672f8571846239822b7cebf0adf001c760456d9daa15b61f58ed28ad73b742b5c0091dbd15a679685699e5e15964f98a7e8ac33c3c2b0c9871e210f4e10a83d387960f4e1e9844c8ab30f2c1974555868a15564ce832c8aa31bdc26240139b9a004e3e98dce801b004c006c00d15291536063854d81962a52213c4270a99153e32386968a9b1bdc540454b8c8e0d0a2a4c75314f914ce53d853380fe14ce2b18533825614ce0538a788a5f1bdc2524525800a084a291cf431e89148678c8521868a3c6a28fc71114fd0b3e1678a928173113c05cc0b90895147605e833c8a37327428dc66f193d145e3358a9687d70fac28bc92f150d144e54485139046144e59088208a23144453c42cf933a140a163c2c7059f2a94167450b844e0972281ca4f152514066e685018fbe373a27dc5b709f716f410944f994a22a4a278c823151113b65258a9289d304ac273c0b714f113962fc821289c71924271c5350d2d138622784e18896138606d84e18172085226bc46109af116c51044d59076235a17eca8905fb0bdc17ecaa905f913463c78a7e899f103c267c411099f0cfc36b44a7894e133e06880fe89972a2c265c8310997230446d44c7814207e2262c53d098b24b434b434387c60d0e1a18a86896b226425ac34513bd05de0bb84b582e60852253c4a7096b03f425acabf09690276544809d886a02761e5809d813a0bca139c79114fd09a6134827384e6131654084c58f3229f204fc0c3013f027c08344c392a6286a0c3ca8b030f236c0c3c18711ad13063c787c4897f0bcc544417f82fe085225ec61714f512ee1af8210883b107453e44b7813e12d60588210895b0bd4544401f803e12b6552803689570d14255c47713c1007e53c801f803e12ae01c8030826b04d453d431595120c5618a84ab951612ae41d84ab950e12ae14c84ab85e612ae04282f8862b210418ac315150d12a603384a2894f03fc253caa30205087610e8a7c894b191c36b44a39512128e15282f289370e2c24dca8b0937235c24dc8371511124637f87ca891b2a4c246c99d091b1e5c527448b85320bca244ca9309130984244c4770659121e445848790fe084a242ca7b090b184c242cb0f0c2104ae0958a7a890302b4240c5d908ff015407e447b84c2) (ReplayFast.packedGroup 6 0x24643bec9db0efb076434f477b8aae1dee1a586dc8ef306143bcc2130ef304443bcc1130c75122e2458a8886d704541b54777933a15223b9c3570d311dc627d8771934a15223b4c94b0ed31acc36d40cd808a03323afc9170ebd1d9648c87658d3e1d960ec89dc8ebf24841114759878229fa3abc3cf0eaf0f6410a475584461d5638787558d561caa3a9c9d90ea707344ef475192ba289a14ec29d06791d3e15083bc8e9b26643a6c91713b51d2635982228ca737c4329cded0ca718cc329472593322792329ce050ca73804329ce1b0ca7385c329c61d0c6b186c31ace510c6b393c31ac6350ca71894329ceb30c45190e3c48a7e8c2f12c42b9ca930ae71e3c53f4571818208522b7c05714f115ae216856186362a1a290cdfb1c29142e6fd8e10887b374c6f142439ba637a211bc243046d0bbe177823685cf34ec17342c18582348a181ccb919a50b0e65c8cd884ab32346514249991a32a211cc24904a9049630b8125824a08e611c82438606090e2b982438ae2090e2b782438586090e2b582438ac2090e1218520860b061c21e42438a16090e121830485e322645454243848e0bc2059c24301650ba612182e881d7090c07543fb84860fea314c2430c51185e1218616824b090c0924239848608e2181c243060515ce12185728ae3090c2b8456f848615ba161c243058515ae121856a8ac3090c2b0452184861482285c2430a150c16121830485e3090c17843f384860fca1fcc24307f1091e12182468c731eec4de454792e6151a2a2c9b90a89180650089fe873f2804300438f873e0e3a31bc9fd1369092e4fe872481d703ac12543fb81d60fea314c0eb18550ba6174862887e70fcc61343f987f2309a059c0b3184d18a60598c2c848f02cc12345698ad23cf2120cef904810f9e1f38eee8c47188c77743e187c218a2310c6210c5118d61f08ea680033884000461f9c42187a319ce1f0c3d18c66fa8e088c5f37cc70446039bea382a005c00b1bb90c4e30183128c2b180c30a45fb8bf61852316cd331a9518ae6998d4c81c3338c0704017802e332a180c0171991092e125830085d70bac18043fb84960fea1f9c3f3181902ce0598c0c87f302cc1fc43a79e823d1215ecb4705790c761d3831c8c530e9c7544625874e3a8a18ec31d1d4902ce0598bf481d702cc07543f381660fca2b4cf2b0ad10906781824087cf3adc1f346239d6a0f9a1f0ce5507c1188672983e0800338dc000461f9c6a0002191ce33064518767188322864338bc190461b9c5a0c8218fce2b063d1866714831e8c2f185c6f24125824a375230bc1251ba1002e6de800a847f36ec11f423d9b7208f211dcdb7047508e630b8238846f36cc11c4125824a08da30bc1251b690c4e6c783128c2b3634189430f9b160c3a302cd89061d0c366c2830c8617360418543038c0a0c0a177cd7d0605049609282ee8c0b04946bf46039ace18722fdcd650c3917de6b1861e8beb358430f45ef9abe18822f5cd5d0c4115d66ac86368ae715cc31c42e79aaa18e2092c12505cd15ce6ab8125824a34e22b8cd3d024b0494690456f824a3492070ccf901c10b9667b82e48adb33d417242e399e20b8a169cced05a50b0e2b682c2858333a41614125824a0b022b6cceb024b0494668456b99aa04960928cb68ac332ec092c125194114866528125824a322a285c125191d0c266388308860f31bc18343058a160c1212acc6b0609049609282548a170494636430198960c021fdcc4906010bfe62282fe85e30fec178424998820bc2092c24902490fee621824984923092123c249185103ae12380ea85d30ba407542498492302a1fccc0f049309245f943f384922fda121c2430a150c967a4832487e33d2c19242bd966a0af2120c521048309042b043e78ad60f9e2b683e787e20f9e75e856e87c30f842fa43a7874e17da18ec31d0c510f861fc83e0874f0fcc1f3431d863a0e9a1fcc3f91d010fce1f98e7e863b0c7473e43f98ae60fe21f9c57107f50c7618e83f28ae739742fd45719cb6180a18ece590ae108de6d882368627185c2f5430f8c321812186c61b0c290c2e318862c860718cc2b942ef8c560bbe6bd862e85cf354c31a40e181c217ba172c31d0c450b8e189862485a70c3c32142c3861a194a160c5750583339c185425598d20c0a092cc3f05dd02ce09280b2849309241734125824a0952124c2c105c90496092824885830b8c160cbad05830b4c160cb7105850af616082bd857a2d222dbc5d3150d10f62db8a7a813b10f404e43a380be0e8a1fec68b07f91a4629e86908a67159c299451d84621472274c56709d1029e29e80a68983130454043a987522a023a3c7bf150109d641d82748b6702b42d9429184660a42099c13314f500ce01980368807002420144f589ea2a4a3a2c78514fd1bce3e28a80845b08b437947438f862a02313c7c1150108ae11586268e7b1df453f473b8efe29fa17cc2f915111cde3098a7a806300c453c47358e9e29f2395c78314fd1c8e3a68a7c8e3f1d5c53e470d8eaa29f2385c75114f9183e3078a7a8e13237c54546ff91b62a2a378c8e115151bbe46e8a8a8ddb001445746eb90422a2231dc22f0c751ba611a89128dcf08cc43e46e590222a1a293c2250a4d13de27b8a9289fb13f45494007800e23f215cc34505710a2e1458a80851f))) (q (q (ReplayFast.packedGroup 6 0x5143a6c0a90e9b04ac3a6c25d0e9b01fc3a6ca7f0e9b17443a6ca7d0e9b0a243a6c6fd0e9b1b5c3a6c3fd0e9b25743a6ca790e9b01f4544472194fa1c8653f872195261c864f58721933a1c8616787218e561c860f4870c8ba326142e8c0a90ba309bc2e8ca7f0ba31aec2e8c1450ba326042e8c9870ba319e42e8c2630ba309842e8c5d10e43080c390c72b0e432a4c390c4150e431f8c390c37b0e431d34543471b8e361c82409c9e10f831a7c3e0c9a3066d1eb653e87ad933a204a390c7b50e432a2c390ca210e43286c390c9610e430e5c390c7c10e432a4c390c28f0e431bf4390c7bd0e431d4c390c9d90e430fac390c92d0e432a1c390c7ad14fd095e544825780fe095e2af8257897e095e17b825794f2095e152825784ae1c82411ca7b10471b1c411c611104702b4411c775104715ec411c6e1104708c4411c64d10470844411c1bb03f91f0654587c18f7a1f0637787c19456277a3deca890f7b29ec3dec8810f7b22343dec8930f7b1f443deca870f7b12143dec6110f7b0c443deca790f7b01fc24547b595021ed60a282ae8e371ef438dca810e371c6c3daca930f6b09843dac2690f6b29f43daca7f0f6b208c3dac27b0f6b0e5c3daca1b0f6b2a243dac9490f6b25843dac9590f6b0d5c357c7b50d5f24b4357c6af0b591ed651087b593e21ed654587b594fa1ed64ec87b58fbe1ed620a87b5911a1ed63e087b4904729f4411c28910471bf4411c823104b0fac412c92d104b2464412c923104b2a1c412c825104f271c3d6c3970f5b286c3d6ca890f5b25243d6c9610f5b20843d6c3110f5b0cdc3d6c22f0f5b114c3d6c7ad104f0f2c413c07f104f0a5c25f482593be209620a881e90472764411c9e110471054411c9a310470cec411c65f1047286c410c94910432564111471b95021c6e168871b8fce1c6e53e871b933a1c6e4ef871b93c21c6e20a871b964a1c6e48c871b92461c6e543871b903e1c6e0a2871b8e362a2a40fca7d103f1a8c40fca79103f192440fc55f103f0a2440fc6fd103f161c40fc6e1103f252440fc223103f0d5c40fc1430e1920761bd873a8f7b2a043deca7b0f7b05143dec0a90f7b04ac3dec07f0f7b0a243dec6fd0f7b1ef440ec261103b09a440eca7d103b29fc40ec3fd103b29e440ec07d103b2a2440ec95d103b1da440eca23103b1b6c40ec6d7103b1db440ec64b103b0cdc40dc3571033268c38643fd8c920ff636b83fd8dc20ff64a483fd92b20ff635583fd8b4a0ff61fe87f88f7b01fc3dec0a90f7b05143deca930f7b0b443dec8170f7b29f43dec99d0f7b27843dec9df0f7b24b43dec4150f7b2a1c3dec1030f7b03f43dec6a30f7b2a2c3dec0550f7b29e43dec34f0f7b19243dec7bd1033171440cc519103304742a448178cf2288240ac92d150d204e4f0881393be204e48c871b91021c6e446871a90230b44549480f8a4a08423fcc3570f9d0b6e70782db85b638323e4c35d0f391ee639e87b98c761ee633084568c731ee431cc63905711afe2cb86bf8b56084a35ec6410d7b04ec35ec6bf0d7b1af43e4c7c90d391c863fc8210895b29fc256c57b095b1c84109429595120a5612b8295852a12b657484ac8e431c843a2433b8f9e0cee34c833b94f20cee02a833a901b19e4406c7e7101b1fac13748099526202616888098cf220263f3880994fe20264c188099006202630788098fd62026056826e90072a4c401c5e91007200c2bd48079006084a1b5c1a106d5200e1b3880393360df2400ca8b100320d4400c8930af11ffe02a8b6e852b2a2414ac2f7052b12fc14ac29504ad1ff610887fd8d121fe60dd821c8fef27ac51047f391021fce446857a8fe322043c947ed837a1cf23f5c1bd078d095e0658257818e095e12b86888fbb1f744ef47e994f61fa610987e98af61fa62cb84bc8fcf19e451047e595161f9644984d48fc7040c3f1caaf020d0d56068835586aa040a3f0c57b09091f7e54587df91021f7e4ed87dd83321bba3eaca2b0ddd1f462bd8a7e83bf077c16747cf8d3e1f3e58586988f9b0b4c69347c98a522a5a3e3cdcd0f8f0a6c6e7471b94fa1c6e50d871b94421c6e0f2871b93d21c6e1ab871b84461c6e109871b94fa1c6e38d87c78e161f1e08687c7822a1cda3e2c9e10f8b0d3c3e2c9230f87246415f47c194421f064f887c184261f0608687c18b8a1f0608a87c18e6e1f060a287c18152040a3dec1130f791efe0578a788ccb068410945178cca145a3dec10d0a911eee1f587bb8ad616b22c4ca930b1329f42c4ca7f0b1327ac2c4c37d0b130d9c2c4c7170b1316242a447b794fa1ede27d87b584261ed638b871e8f631e3c53f448d87961236135848c8d870a5c1de46c18d861b0636082228f5b1b5c3d6c3c10f5b248c3d5c1c713b11e7614a833c858f0b1c543479995161e661b386ee8f2f29ec3cbc55f0f2f1674363479595161e5641985788f272a2c3c9c3670ddd01be165806f80de0b123c8ca930f2309a427a478784d22a4a075c3fb01d703ac61d4785950e1e1618882c48f071c04231c287064d048e779812384d63bc2075c3fb01d703ac091cc3d024718a4091c123184105e664f817982f2327214ec46305390d9e45d836682ff05f40bf4459845e11623c0c0bf042916fe36385bf8b7e1b5a3a4c6df0e9309143a4477f93161dfe49189d88efb) (ReplayFast.packedGroup 6 0xd3c54541df9526077e4f381de8b1317442c4c58915151c864f58a7e8b132a042c4c7210b13260c2c4ca930b130b442c4c7c30b1329f42c4c99d0b111f0e54087c38cf2287a390ca8b0e432a4c390c2d10e432894390c6790e43279c390ca7d0e4326743e245f98bf21c862fe88608ba32a2c2e8ca7b0ba302a42e8ca810ba32a4c2e8c2d10ba325242e8c9590ba31f0c2e8c26f0ba31744390ca7f0e431aec39047c395261f0e16887c3902e1f0e53e87c3933a1f0e4ef87c3869e1f0e3e189e08f8b1f144ef485985522166004817e8fff1ffc5b64635848618d670186359c3a18d630e8635887a18d66ff86359c3218d242bc41510af223442bc10310af084c42bc0050d111fc654087f1835a0a3a38dca8b0e371afc38dc5ab0fe112b6256871b8e36215e42b885992a6216642c886394fe218e50f870392a61c0e381886387aa218e05488288e072a04381c1670e07058c381c85f0e0729e4381c70310c7157c431c28910c71b64431c14510c71dd424248618466084a42fc16710bf058c42fc8250dad21664a988599502216653d8859828a2166054885987aa2166095885982ce216603f88598dae2166381828890af1c6c42bc98310af2a0442bc4ad10af215c42cc14510b329ec42cc82910b30f5442cc16710b3057442cc16310b3059442cca7910b3157c42cc48510b31b1c42cc59710b3216442fca9310bf0f2c42fca7f10bf15ec42fc18710bf216c42fca1f10bb1dd436c485b92ba216e4b0885b9512216e18c83b690b32a2c42cc98310b31e4c42cc7f314fd215e5408857895a215e0d6828890a31714428c5cd0425209e4d189e08e371c6c413ca81104f12b4413ca1b104f0e5c413c961104f2a2435bca8b0d6f06b435bc7d70d6f2a1c35bc8930d6f1adc413c42d104f0fac4ec47d787d2108a3d6c7d70d0901ee1d580fc80ef01dc03dc07b15291abe54086af95161abe3f386af94fa1abe1ab86af85121abe0a286af8f5a1abe54986af84d21abe3578a7e8dfb3a6437ec8c71d3512b625686fd8dfa209e428882685f7192417dc7bf04b9036606c82fa90a3261c428c95310a31bec428c7b510a329ec428c82910a31f94428c25d10a32a1c428c6d710a3161c428c42f10a30a3c428c07f10a329e4428c44910a3110c24548278e3612b23d2c07f0dad1c6e4a98a1a83d31a7c0f4c1e90dbd1bf625686fd8e361bf637e87a593061e964c087a592521e964a987a58df61e9653f87a594fa1e963d28827943e209e4f8882793de209e427882786ae1f023dec3370d3d1c6e540871b92a61c6e33c8a1e8dfb254c50d44ad8e3612b64c384ad930212b625686fd8f6a1bf653d86fd90521bf61ea86fd84de1bf612e86fd8f7a1bf653e86fd904e1bf614786fd8dfa21462178851951221464208851943e214636b88518dbe21462ad8851840221461ab88518d3e21464e68851925a214648c88518af2214637788518e9221460ab8851863221464238851946a21460cf88519096214630082ba908329f4420c0411083260c420c98110832524420c96110830d5c420c69f10830fac420c9cd108326fc420c919108315e4420c6ef10832084420c31910831c74420c45310831c2c420c3cb10830dac420c16b1083121453c48279526209e4138841908229fa413ca7d104f2a4c413c82710a31e8c53f47bd8e361ef625687bd8f6a1ef653d87bd95161ef641487bd84de1ef61ea87bd80821ef64c387bd84ba1ef64c087bd837a1ef653f87bd90a61ef614787bd8dfa1ef621787bd95121ef642887bd8b0e1ef63a487bd94f21ef611a87bd8efa1ef60b587bd8f7a2156203821490a329ec428c42f10a32a24428ca7f10a306f4428ca8b10a3260c428c98110a32584428ca0d10a31d34428c57b10a31fcc428c18710a31bbc428c77d10a30c64428485394fe214e53d88539516214e3e8885393d6214e13688538fe61d363a6861090a32a24428ca9310a329fc428c37b10a30f04428c7ed10a301fc428c55f10a315ec428c4bf10a329e4428c8bf10a30a9c428c3cb09ed20a653d8829815a20a605788298d8e20962af8a788fa329ec3e8ca8b0fa31bbc3e8c9830fa30d243e8c7930fa322ec3e8c3cd0fa31f44412c737104b044c412ca7f104b27ac412c26d0e9b1b4439e44ad950212b638d84ad930612b64c084ad8e9a12b641284ad94fa12b641484ad84d212b653f84ad8e3212b650f84ad93e212b64f784ad909e12b64d184ad934a12b61bd84ad895a088a427ca7d109f0d5c427c70d109f1cd4427c717109f1c54427c213109f088c427c18b108b24644ed484193d6287a38cca7f0e3329f438cc9830e33260438cc9850e33261c38cc9490e33283438cc3570e331c64420c9a310832084416c37b105b1c54395471994fe1c6653e87198e1a1c6639a87198e2a1c6638c882d904220b60fd882d923220b6326882d93b620b634f882d831620b6365882b8af61cea414ca9310530b44414c8271053287c414c9eb14fd209e53e88279526209e4ce88279306209e4c088279292209e506882786ae209e1be88278e1a209e39a88278232209e1b38a8a904b2a04412c66f104b0984412ca7f104b098c412c679104b260c412c80d104b200c545480d84c6203633c880d901a209639d8825815a209605488258da2183a3a6ca810e9b261c3a6ca7b0e9b)) (q (ReplayFast.packedGroup 6 0x2ae65880ab998a02ae3da80ab905202ae13780ab87aa02ae02080ab9d5602ae54580ab860202ae61d80ab94f602ae4b080ab9dce02ae4ae80ab9c4a02ae54480ab9dfa02ae50680ab930a02ae69b80ab930602ae4c080ab9e4602ae1f880ab9b5e02ae60480ab9e6e02ae53e80ab9aa202ae0de80ab99ca02ae53f80ab9aee02ae3a680ab9a3e02ae42980ab81c202ae2f980ab8fe602ae2bd80ab8c5a02ae54980ab8a4602ae61080ab9cf202ae2bc80ab8dde02ae0cd80ab832e02ae45c80ab917e02ae2fd80ab87be02ae2b480ab8c5202ae18c80ab833202ae5f880ab9bc202ae74c80ab851e02ae19680ab89ee02ae12080ab85fe02ae72380ab816602ae0da80ab841202ae21580ab879602ae18380ab847202ae64e80ab82d602ae055811999220466124811984aa0466655811994f204666e68119997a04666618119858604662af81198016046666e811999c2046616981198dc204661e0811985ca046617181199a5a046669381198d6a046635381199232046637481198ce2046669781199a9204666a181199a7e0466666811988ae04662fa81198bd604662ba81198606046641e81198c0a046618681198616046616081199bf2046611f8119847a046611d811985ce046631781199bb604666ec81199bae046617781199bde04666f581199c0a046630f8634822f04ec08bc13f0f7103a60cb80e9833203a653d80e98bda03a62f180e98dd203a611180e98c8203a635e80e98d3a03a629480e9888203a611680e98eba03a631d80e98a0e03a628486c6803b007450d406b97de01ae2e28bf0803b2a0400ec07b003b12b400ec119003b256400ec953003b257400ec949003b258400eca21003b2a2400ec28d003b1ed400ec141003b051c00eca7b003b0a3c00ec1b5003b0074035c35700d7204c035c3eb00d724b4035c91900d72a1c035c82100d70cdc035c31100d708bc035c3a300d71a84035c45300d70f2c035c29700d70b14035c41500d7277c035c57900d71bbc035c99d00d7055c035c10900d7067c035c84700d7212c035c84d00d71804035c54500d70aec035c37b00d71c54035c3c100d718ec035c55f00d703a42a1401d94fa007653f801d835600760da801d95160076414801d94f60076544801d944200763fb801d93e20076008801d93be0076377801d868a00760cc801d865e0076196801d8872007600e806b8c8e01ae1e2806b8c26013e3b78732803b0e5400ec393003b29ec00ec117003b208c00ec1b9003b06ec00ec55f003b0f2c00ec5e5003b29e400ec16b003b0a9c00ec06b0779004653d80119512004620a8011912600460c680118fe60046543801194f2004630880118622004614c801180a6004603f8011806a004617c80118592004608080118022007600e804e831b29ec0c6c7f3090904665498119944204664f58a7e822f07f408bc1f9022f028c08bc06b022f0e3408bc2bf056101ee08c807b94fe01ee256807b80f6045e08b818d83be063650f818d831a06be0d7834f90520d3e1ea816782ce0d3e0b1834f94f20d3e2af834f90ba12120d7ca81035f05140d7c0a9035f0a240d7c3d5035f06bc42f418d9502063653d818d828a0636054818d851206361ea818d835e06360b3818d831a0d3e3d2834f81fa0d3e083834f826a0d3e033834f80e20d3e011834f8112084205dc2c5017702ec10a41df9502077e0d681df8512077e0a281df9516077e4a981df92ba077e4b081df9052077e54481df87aa077e3eb81df82ba077e0b281df950e077e1e581df9126077e42d8578822f12b408bc119022f01ec08bc983022f260408bc987022f2a0408bca7f022f098408bca7d022f09a408bc1df022f0bec08bca1f022f27bc08bc9f1022f0d5c08bc84f022f268c08bc9a5022f0dec08bc223022f084c08bc715022f18ec08bc1170e3d077e54081df8232077e13081df895a077e03d81df9306077e13481df941a077e38c81df94f6077e0a281df8152077e0ef826e80f72a0403dca1b00f701ec1a7c953069f25741a7c961069f1adc544407b950201ee53f807b943601ee130807b94fa01ee134807b80f60d3e510834f83ca0d3e4ac834f92a60d3e4ae834f92c20d3e1ab834f95120d3e357834f836a0d3e409834f87d60d3e496834f92320d3e543834f90420d3e1bd834f866e0d3e188834f845e0d3e38a834f87460d3e370834f88a60d3e3a2834f80fe0d3e2af834f87960d3e304834f94f20d3e414834f85420d3e0b5802e80f72a0403dca7b00f70dcc03dc1b500f729ec03dc0a900f7051403dc95d00f72a2403dc38100f72ad403dc13500f7256403dc94900f70d5c03dc81300f724b403dc91900f72a1c03dc82100f71f8c03dc3a300f7008c03d42bf871e11c20efca7b03bf25740efca8903bf0e040efcab503bf0e1c0efc13503bf00ec0efca7f03bf08440efc6bb03bf08cc27241198232077e54981df84da29fa08cc58902332a0408cca9302330b4408cc2bf0233260408cc9830233283408cc34f023329f408cc99d0233077c08cc35702330df408cc73502331c3408cc1190ba30d9c545434f95020d3e1a78a8a898f06ec263434f94fe0d3e549834f85a20d3e401880c857f2a0415fca93057f0b4415fc7e7057f29f415fc99d057f277c15fc9e1057f248c15fc919057f077c15fc2bf069f) (ReplayFast.packedGroup 6 0x602279c9d10af1108e49185f2830306042bd43fd87c6108a16bc01105af0dcc16bc3fd05af0a3416bc62f05af2a4c16bca7f05af18fc16bc1af05af29ec16bca1f05af27bc16bca1b05af118416bc58705af29e416bc58905af29f416bc0af05af0bec16bc42f05af091416bca8905af1a5416bc4f305af1a5c16bc35905af0d7c16bc05505af041c16bc98105af1b7c16bc6b505af1d2416bc60105af08d416bc1f905af07cc16bc02d05af058416bc16b05af084416bc21505af0f2c16bc2d70c83101c201463f802218fe1b9863f87fa18fe146863f8c5e18fe549863f92b218fe4a4863f8b1218fe53e863f8c7e190615d864185f6127a31fc3730c7f0ff431fc28d0c7f18bc31fca930c7f162431fca7d0c7f252431fc9590c7f0d5c31fc5bb0c7f18fc320c3370c83246c19d463f8d2e24b2317c62f0c7f09b453f462f929218be4ac862f802218be540862f85a218be1fe862f86e618be317863f94fa18fe15d863f85f618fe230863f8fee29fa22ccef308b31164778463592b218d64108635869618d63528a968c5f2564317c9490c5f0464317c92d0c5f19e4317c4d70c5f0bec34f41198cf20462300c647057513ce2dd84f385f61a5a1fec01107fb0dcc1fec1af07fb29ec1feca8707fb0d841fec4f307fb2a4c1fec3fd0c03161c300c6a314f10ff653f83fd8b120ff653e83fd86e60ff64ae83fd95120ff62fd83fd94f20ff62af83fc89e70044279ca8709e70d84279c37309e706bc279ca7b09e713cc300c5870c031a8c53c45fb950e17ee1f1868089e72a2c279c01109e72a1c279c36109e72a04279c37309e706bc279ca7b09e72574279c95309e72524279c96109e72564279ca8909e70a34279c3e309e70c44279c2d109e71a04279c45309e729e4279c4f30bf7157c2fdc5fb0c031804317445988b209aa317ca7d0c5f2674317c919103d180653d88088bf713cc2fdc5fb0c031fe453e45fb94f620222f9c99d0be726044f245e59bc217965768dde8baf37342ebc2ab1b9d17462bd860e8b7701542ddc5350b771efc07e458995021516130828c8a6f308c29bc5f31841141e185850799ae141e28385748a13327c284c8591939141e3e68d3e89f3230427c447b872a11ee1c982108233046423dc6b908f711ec283c1d90445034e5f780d381a62fc2276ce0f09db2bcc70641af835e13b654084ed835a13b654084ed828a0a22272c16303e512b66e684ad8fb2373a238ce0f08e33834238c2e108e30b5454a41d183a213b2220c75514fd07460e8837c87e324541f8c91f04450e3e64f838f855232721c6c36709d90dce5408373836a0a221a7c72f14350b761ab8a7c857f1a8c54342bb8cce0aee1ab82b196261a820dec1bd0e5509260958249959e04da098c13502632ad4098422586c22a1a0d7c0a9035f2a040d7c145035f00440d7c1af044b261c112c9cf044b09bc112c22504930924158c1b505630bec158c20905631a5c158c0550563041c158c28d05632604158c203056329f4158c3570563077c50f42638a6a098e02a8263950e098e1b080fc84932a04124c145051108960548225950208961378225930208964e78225930e08960a28225844a09261468249836a09260548249828a09264a4824985f6092610482498d2e09261ab824980aa092653e82498406041a112ca81044b051414441af950206be0a281af802206be0d7828c841b0e04106c387042106be0d78a1a83bf27bc53f41af950206be0a281af851206be4ae81af951206be0da81af815206be0a281af92b206be4a481af835e077e53e81df86ae077e10481df87d6077e49681df9232077e1a681df950e077e34081df866e077a104c33b04131a7c104c49f05f506be4a481af8cf206be13181af835e08261f58209925a082648c8209869a082654382098d02082619b82098d72077e1b081df8a6e29e20d7c261035f2a4c0d7c263035f19e40d7c949035f25640d7c1af03bf26640efc82103bf0cdc0efc6b90d3d06be13181af8cf206be4f281af88f606be57e81af82320cea0a0c6790283098c3f541198d7216ea055c651015718fc111407b80aa01ee029807b8bae1a5a008c01100f701ec3f840598d12041a00ece0f003b0b7c706401194fe00465408011823200465458011828a004653d8011828e00460a080118156004600e8011930200464c3801180f60046136801195260046147801185f600464148011836a00460d58011885e004636f80118e92004636b801187aa004613780118b0e004654480118d6a00463538011846a0046020801194f200460b580118796004610a801189ee004620380118806004616e801180b2004600881af952a06be2bc81af8dde06be11281af82ae06be4648430823301ec14640eb8d12040a055c01d0157261c055c07b01570bec055c7b5015720a4055c3d5015709bc055c0ab01d729fc075c98101d72524075c35701d72574075ca8901d7254c075ca8101d71aec075c0eb023304640d7ca93035f0a3c0d7c1b5108104663d18119933a1c32075c6bb01d72a2c075ca7b01d72834075c98301d70834075c74d01d7214c075c7f301d715ec075c6ef01d722fc19640ab996a02ae00e80ab930e02ae54080ab85f602ae64480ab803202ae03d80ab92a602ae14680ab98ce02ae3ff80ab81d602ae18480ab9926)))) (q (q (q (ReplayFast.packedGroup 6 0x52613d81498cde05260c08149905205260fc814983e605260208149832e0526549814984d2052653f8149829208b62af822d8ace08b653c822d951208b60b5822d845a0ac641d82b1907e0ac61e582b1889a0ac622782b1879e2152116ca8b045b15e4449419784da29fa0c0ca1f0303067c0c0ca1b0303264c0c0c991030319bc0c0c1df030329f40c0c357030306040cbca93032f09a40cbca7f032f0db40cbc199088906060cf818194560606519836c829329f40a4c0e90293067c0a4ca8b029329ec0a4c6c7029318440a4c3cd029306140a4c129029306040a4c36b029317b40a4c76f029306640a4c8b9029320f40a4c5170e4503a654580e98dfe03a659186ee80632a04018c2d7006306bc018ca7b00632a2c018c0d700630b44018cb2300631bbc018c83d006320c4018c95300630d1c018c011006303a4018c28f006306d4018c47900632574018ca8900632564018c96100632524018c147006320a4018c64100632a4c018c149006301fc018c55f00631b44018c6d50063065c018c35700631804018ca7f00630ac4018c031045b181c116c457045b1e7c116c22d085710ac247c4f7091f114c247c48f0a0b22fc282c3eb0a0b07e4282c57b0a0b1a5c282c6bb0a0b2014282c72b0a0b283434242b18abe0ac653c82b180fe0ac654982b194fe0ac615885058062141621885058f42141646485058e8a141627b85058d7614160fc850583fa141622e850582c20f2a018ca79006314b4018c69d00630fac018c6950063114c018c22f00631c54018c63b00630f2c018c50500630a9c018c16b00610ac653f82b195260ac63cf82b1845a0ac63a282b188560ac635d82b1891e07e2132c16103f9095e158869e832f2a4c0cbca7d032f12240cbc477032f0e540cbc393032f0cbc0cbc62f032f095c0cbc439032f019c0cbc45f095d05263208149952605260d781499502052616b814995160526414814981ae05261688149964605263778149907a0526418814992a605261a3814992b205264a48149802205260748149851e05260da814992ba0526544814992c205263088149890e05260d0814982520526132814986ae052635b81498d9e052635c81498336052645f8149832e05260cc814989ee052621581498ca2052634a81499626052648d81498292149e29386348d73184435cc1a10d730f3435cca210d731dd453f46b78c021ade1ab86b795261ade37086b78c9a1ade19b86b785f61ade32486b783fa1ade48d86b788ba1ade24786b787961ade02586b780661ade02a8698891f0cbc247c48f08a51abe54986af88ee1abe0dc855884cb2a4c132ca7d04cb1224132c47704cb22fc132c2650c5d19060d7864181ae190616886408cc30d6408046419516190659186418c82198651087d08c8327ac53f463f92b218fe4a4863f856618fe218863f8cc218fe338882085a32a2c168c0d705a315e444940e9950203a613d80e992a603a64b080e992b203a64a480e9951603a631f80e9964603a61a380e9906203a641e80e9885a03a637780e9889e03a61f580e987b203a61f180e985a203a654980e984c203a61e580e9885603a653f80e994fa03a611780e986ae03a641080e98c8203a607486af8c021aba074c48501d303a41d146af90521abe53c86af82c21abe0f9849c8c8329ec320c6f50c831b4c320c6c70c831844320c4870c830fdc320c4570c8314b4320c7f50c831b94320c6e90c83060c320c9b104250b464b082d195020b4621682d187d60b464ac82d192920b4616886419166190645d86418c821abe35786b78c8e1ade30086b794fa1ade08c869e8d5f2a04357c2d10d5f20a4357c6af0d6f07e435bca7f0d6f27ac35bc7f70d6f1aec35bc3cd0d6f1b4439546af88c21abe3fb8a7e8d031a5c340c52d086119464a4865192b219461ab86518d2e194637086518a5a19463fd86518dd218d2320c6d30c830f34320c7f714fd18fe545863f8af2224a243c6c7090f043c30843a394f60e8e2af83a3890a0e8e36383a383421afa19fc6c7067f184419fc10f067f068424340d7835e035e54080d785ae035e00880d78746035e50d80d788c2035e06b833e8b57161c53d433f95020cfe147833f836a0cfe53d833f950e0cfe1f1833f8b0e0cfe53c833f8d020cfe19f85be89e729ec279c55f09e716a436340d7950e035e13d80d78136035e54380d786c2035e50d80d788c2035e49480d78df6035e50f80d785f6035e34b80d780aa035e06b84f394f213ce1f184f3951613ce13a84f281af29ec06bc55f01af121406bc6e301af1dd453f409b9436026e230809b86c2026e1f1809b895e026e4e8809b8af2026e414809b8636026e1ea809b84de026e225809b889a026e020809b8136035e06b8780874729ec1d1ca8707470d841d1c95d0747254c1d1c949074725841d1c95907472a241d1c3e3074717ec1d1c311074729e41d1c44b0747114c1d1c6490747157c1d1c485074706d41d1c6e107471b1c1d1c0ad074716a41d1c5ab07472a4c1d1c63f074707cc1d1c4af074707e41d1c477074701041d1ca7d07470f2c1d1c35707471fe41d1c29707470d341d1c3a30f0918fe26b863f8eea29fa2d5c5ab0c7f165c31fc7930c7f1c6c31fc9d10c7f068c510462f94fa18be1ca862f87261ff22f9c9c30e1906062bc8181830e) (ReplayFast.packedGroup 6 0x252400ac1ad002b0bec00ac0a9002b06d400ac1ab002b06cc00ac01500b3159402cca1100b3283402cc01100b301dc02cc059019329f43e84077929201de4108077869a01de34b80778d3e01de02a807783b201de07e8077882a279202cc0a900b3016403bc92d00ef2a1c03bc7e300ef0c4403bc35500ef1f0c03bc0c300ef08343e240598d2e016602a805981fa01660838059882a01660658059818e01664ec805984c601661af805994f2016602c8077837a096a00ac461002b093400ac1ad002b06bc00ac2fb002b1ee400ac413002b02a400ac1b5002b06ac00ac949002b256400ac95d002b06dc00aca7d002b0d5c00ac69f002b095c00ac6a1002b0fac00ac919002b0d3400aca87002b015400ac22f002b1f8c00ac311002b03f400ac453002b01c400ac2cf002b0a5c00ac3b3002b005403bc05b00ef01dc064ca2101930e2c064c7c501930f0453f407794fa01de054807784de01de4df8077805a01de38e8077841a01de3858077897e01de0648076836f11840dbc1ad036f06d40dbc95d036f25640dbc949036f09340dbc2fb036f104c0dbc0a9036f06ac0dbc1b3036f11040dbc1b704130d34104c69704130154104c263041303f4104c107041329e4104c41504130d7c104c6890413032c104c0c70413096c0dec3190af106de12681b785f606de05481b7836e06f609881bd837a0826510820987160826104847f950e11fe496847f89c611fe12b847f8d2e11fe53c847f8cbe11fe331847f827611fe053847f80fa11fe24c847f849211fe3f6821e88832574220c95908830bec220c413088302a4220c47f088306dc220c13108832884220c20908832a1c220c92d08831a5c220c9d9088310540534209871608263f18209862208263e482098f8a08220dec1b7037b123c0deca7f037b11040dec6ab037b06f40fc4131815204c64c28131930604c61378131898e04c223fc94908ff208423fc34d08ff1df423fc69708ff105423f413194fe04c60db81318d5604c61e081318fda04c603f81318c1204c61248131826217e62fc820c8b9719342e5c64703f9077622e81dd83c607760ee85cb8aca172e0fe85cb94fe172e4f586ae852b030c10e41af8b9606ba104c38b04130a54104c07d041318043aa41af88c206be0d681af836a06be4a481af92b206be41081af869a06be3cf81af930e06be05481af835a06be12681af944206be2b281af835e082613e8209841219d633a872186ae1c860ec872194fa1c864f0872189261c8622e8721843e1c8635787208b971ee42e5c4610b9706b42e5c1b50b97172c3f842cf84d60b3e1e582cf891a0b3e16787f5891e0aba2e5c38b0b9718f42e5c1b70b9706a42e5c4130b9702a42e5c24d0b9725742e5c5cb0feb24b43faca870feb0c443fac7c50feb0f0453f47f188c21fc64ae87f188261fc605487f1835a1fc60da87f1849a1fc64c387f194421fc62b287f1835e1fc62e587f1925a1fc654387f18fc61fc618887f18f861fc63e287f187021fc61c387f18d121fc653e87d194fe1f363c487ca8f8b01fc3e2c12b0f8b122c41247c38c7a1f0e0db87c383521f0e1e08a7e8b97261c2e5c5cb0f8701543e1c0fd0f8710543dfc49f13b11ee64ae8a888f5703f43d5c1070f5701c43d5c02d04211e8609d86e08f3f116c3cfc4690f3f177c3cfc9e10f3f10543cfc1d9067515662ac8a928eab0f0453f472f816e07ca38cc53d0e332a1c38cc5310e3329e438cc0b70e2b14fc38ac5310e0729e4361c299005d1af6154869e8d7308bc41046b791322a2a340c44f0d032bbc22842d185a2112a32ac16b0d85194611783ca8c831aec320c70703f918d603f81368c0f29fc303c37b0e55149e4f08527964a277a02cc69f00b31a5c02cc35700b3015402cc05914f91186126846185261186247846188c2149e37b87ca85bb256416ec94905bb149c16e46018c9229e22b5c38b1511149e247852792920462104c6f704131a7c104c2090a4f0cec293c64d0a4f10541eb4505862216b2247c269102111e60df87aa88c30934144442b85362a1a1b6c38306db0e2434442d787d60b5e2d682d195160b462b5857885630584116c1b903ed065e36c8197962e1b6a0c0c9a313b5035e36f80d78db6035e32680d780fe00ba018c1130e9900465408011806200460d680108137157c04dc6550dad0046008809b835e026e018809b81ae026e53f809b9502026e147809b81360606543818181d2060613681819526060650f818193e2060650d818188c206064148181829206060f981819326060622281818336059e0cc83ec8293059c53d409b94f6026e50d809b943e026e04d870281af00c406bca8101af004406bc1ad01af257406bc95301af258406bca8901af2a2c06bc7d701af0f9406bca8701af10b406bc579112500c60088031835e00c616b803181ae00c601881498292060654081819516060650d818188c2060650f818181d20606414818185f606060c08197851e065e0da81978b56065e53c819794fe065e53d81978dbe065e10081978dae065e549819788c2065e12281978eea065e35381978d2a065e30981978e62065e0fc819783e6065e020819782d6065e1e5819789ee065e461819791921a020c0c031030309b453f41499502052653d8149951605260748149943e052650d814988c2)) (q (ReplayFast.packedGroup 6 0x29f21b1c3630b6d0ebe1d78a8a8ccb15e4332c1870ccb1bfc332c88d0cc91c76134871d95261c763c78a7e81b7036c3c0471986f629fa208c4110d7706d436f46b794f61ade2bd87368d631ac435bc6a7152d158e03f85638ac615ae2b5812a8ceb0fac33ac97b05a1198e38287ca8cab1a24080463588b607ea304c5a90c13193c39945f994fe17e639d85f996321cf22b8c4fb0ae3084c2b8c9a507d914fe25882148a17119427144ed950213b60a2828889c70f6c3a744ad88c2142a23cc40f08f306b41fdc3e508950dae4f88a1e86031cdc180c36b0ddd0bae35d8a7e802f006400bc301002f32d400bc01705d73274175cad5193d0966030825987f6096661e82599876096612c82ea88c3388c230c4ed1c49104e73b84139cf2104e44d8a8a874b3ba41d2c3771dcd006600c8387990e0e1e3268c8880c32dbc030c061070f2a1c1c3c54116d901865b7806180c22db200bccaf002d0bae31482ea87031f1c1c0c4ad150d0dce37b8372852f14c40de429592920a564108295866e1e820dec6490d2d04c63c787ca802b254c00a40c986ae204a060c1bb052902de3aa80b7812618d200ac461002b093400ac1ad002b06d400ac015016f030405bc377016f252405bc959016f04c405bc95d016f283405bc0b7019329f4064c3570193139c064ca89019303240dec3eb037b095c0dec6a1037b2a1c0dec531037b0c440deca79037b0d340dec453037b01f40de40b7849a02de2b280b7835a02de0da80b789ce02de33c80b7851a02de05b829787d60a5e5448297898a0a5e35b829792320a5e1a68297950e0a5e2208297845e0a5e188829780fe0a5e2298297837a0a5e1ab829785520a5e14b8381868a0e064ef838188fa0e061c0838781521f1214bca89052f0c4414bc565052f087c14bc219052f06ec14bca7f052f27ac14bca93052f0cb414bc3cb052f01e414bc297070f083425f41bd845e06f654381bd951206f635081bd874a06f629f81bd8e3206f653c81bd82d606f614c81bc816f2a2405bc69f016f1a5c05bc531016f14f405bca79016f2a1c05bc0b7070f01f41c3c715070f05ac1c3c7cb070f1adc1c3c9d9070f27941c3c345070f0b3c1c3ca2d0d5d0e061c38381841a0e061c0805885972a24165c38b035f0c440d7413186ee04c20dec2f9036f0b2c0dbc0dd0ae104c60de8131838e04c609881b794fa06de12681b788c206de0d681b7818206de27381b7836a06de0db8413939e104e34f841392920d5a0dbc1bd036f071c0dbc131036f29f40dbc461036f06d40dbc1ad036f00540dbc24d036f03040dbc4e7036f13140dbca87036f25740dbca89036f1adc0dbc311036f1df40dbc949036f20840dbc357036f08bc0dbc3a5036f03240dbca79036f0fac0dbc655036d06f623081bd836a06f60d681bd802a06f606081bd944206f64ae81bd882206f612681bd89ce06f626281bd950e06f654481bd862206f2098c461026306d4098c1ad02630054098c24d02630304098c4e702631314098ca87026304c4209c34308272574209ca890827104c23cc31108f306f423cca2108f3273c23cc69708f30d840ee41bd849a06f654481bd92b206f64a481bd89ce06f626281bd950e06f61c581bd835e06f653c81bd8a6206f62d281bd8bf21b820d7c1af151104c62308131836a04c60d68131802a04c61268131818204c6273813189c604c635b813188f204c63be8131929204c61118131826206f600a81bd88c206f60d681bd849a06f606081bd89ce06f627181bd8d6e06f623c81bd882606f60da81bd8efa06f626281bd950e06f618881bd944206f61c581bd837a17e64ae85f9849a17e605487c489cf1924273c4e704b9172e6e685cb8546373a271c95d15110a86150847f82d60ef2235c0dd04290d560b0857084130d5c10441dd950e077629f81dd8a6207763c281dd853229e2064c69f01931a64064c7cf01931934064ca79019301f438c40c1819203060f280c1802a030623080c1835a03064c380c1836a03064b080c192b203064ae80c19512030635b80c183ba030653e80c186ae03061aa80c187d6030648c80c1925a03061a680c1866e030654380c1845e03061d280c18d42030618880c194f2030629f80c188a6030603e80c18532030616580c185f2030638c80c1818211ae06e846b814608521aac7c113c9077654481dd8d6e07760d681dd930e07760da81dd8cf207760ee835587d60d5648c8355925a0d561a68355866e0d565438355845e0d56188835588a60d561aa846b88ba11ae14b846b88d611fe051847f93be11fe1a2847f888211fe03f847f8e3211fe350847f8e9611fe154847f843211fe25f838187021a22220c3c114fd0d561e5835595260d564f58a7e83bb261c0eec1ad03bb06d40eec24d03bb27640eec9e503bb124c0eec45d03bb07741aac2cf06ab1a7c1aac7cf06ab139c2e542cf8e96082642c821e83bb07840ee41bd878229fa0dbc2cf08a5032600a80c992ba032635b80c9815203220d7c07d0915032654480c9882603264c380c988c203260da80c9849a03264a480c992b2032626b80c9944203264ec80c98ea603261c580c9925a032619b80c9950e032618880c98f8a03261e08a7e80ef0c6c2bc40598376088200ac461002b093400ac7b9002b104c00ac1af002b257400ac959002b) (ReplayFast.packedGroup 6 0x3b625780ed86c603b61b080ed8de203b654380ed885a03b629a831881c72a2c071ca7d01c711dc071c26101c7087c071c21d01c70aa4071c29101c70f64071c45d01c712bc071c36301c70d84071c0e701c7038c076c0ed07771bc41ddca870777098c1ddc42d063324b43fc429194fa0a46130829190ea0a461e58291845e0a46148831990ce0d32148c535063105f6324817d94fa05f6549817d88ee05f6130817d891205f62b2817d82fa0a46259829195160a46510829189ae0a4614883bb90ea0eee43583bb84120eee4e783bb90a60eee29a886686331a5434d429188ee0a461ec8291895e0a464e7829186c20a4654382918a6a0a463fc8291885a205a0beca7d02fb2a4c0bec47702fb1a240bec21d02fb06ec0bec1b902fb08440bec39d02fb0d6403cc3d900f31174257406394f2018e03c8063815e018e4a9806392ba018e54480638bf6018e4b0806394fa018e549806384c2018e438806390ea018e23b806392b2018e4a4806382fa018e2ac8063873a018e2b28063811a018e14880638776018e02e806380c60c6622f8319854a0c661af831995160c6628e8319895e0c66449831989a60c661068319879e0c665108319842a0c6606f831995120c662bc83198dde0c6618c8541917e150645b854185f2150603f83cc877729f41ddc689077708641ddc21d07770aa41ddc1bb0777214c1ddc2110777150433042918bf624b20beca7902fb29f40bec22f02fb06e40bec16102fb1a540bec20902fb087c0bec85302fb011c0bec541006501e64a9807992c201e653e8079952601e6130807992ba01e6544807994f201e6438807988ee01e64ac8079929201e603c817d852205f6229817d889605f61e5817d836a05f62fd817d845e05f629e817d8d2a05f2148ca7d05232a4c148c261052321c4148c875052311dc148c31105232a1c148c53d05230a441ddc22f077706e41ddc69507770824429429194fa0a46549829186220a465438291913e0a4618c829184c20a46438829190ea0a461e5829188a20a460da8291950e0a4629e8291925a0a46262829190a60a46335829183b60cda03cc95300f3258403cca7d00f32a4c03cc26100f3257403cca8900f321c403cc87500f311dc03cc95900f3252403cc3eb00f30f8c03cc3cf00f32a1c03cc53d00f3214c03cc2a900f3082403cc3ef00f306ec03cc1b900f321ac03cc6af00f30e7403cc3cb00f3085403cca7f00f301e4148c0df05230844148c23105232a2c148c89505230a441ddc3190af10a4603c829192ba0a46544829192c20a464a4829192a60a46200829185fa0a4636a8291866e0a46106829187760a460ec829183b60a4653d82918af60a462e0829087cf0c441f3c3e308a50f8631983e19c360f8630e83e19ca20f8670b83e18c360f8672783e187c20f9e70983e78c320f9e72683e781c20f9e1f388779d563aca43aca7d10eb11dc43ac1ad10eb0f94439c83f08a11c86152851c860f0c1c390487187b221c622e847e90df0514308482d905a29fa436c08710db020c24442d980aa03f214dc29905370a6c16cca7905b32c3c16c447f854e11fa326c64d10db1924436c3bd10db0a9c53c486b837221ae549886b88ee21ae357886b811a0e72434c6d10bf10aae1558a7890cf2a1c433c5fb10cf0ff4433ca7910cf06d43e748658d9e2196365869e9047333c411c6b519991896728862587c21896312882290c714c4431c53d10c717ec53c48618b42084a42ec1d9066d2156012803290a71a64429cb170d3520b64168222909f2204427c88d04251f563ea8a20909b224c545483f94fa20fe20b883e9083058c397483f879620fe0bb883f8372087a2e8ca7b0ba31afc2e845d7828a00521c0c5d707030e0453c40a5814a0842411ceb30c45207e4d189e4902f2a2c40bc5791125204e4ae88139512204e54588138622204e54388139126204e18c8578902329fc408c9a51023268c408c57b10230dec2fc43fb835a0fea406c35704ad20260948809825e1faa3e8c8350fa11ffe32387f887bf3bf41efc3df0481041608287ff82161b5a3fec92d08311fee34b87fb8dbe1fee49287fb92361fee1008592829f053c3fdc1510dbd1fe60da87f9835a1a5a199ca7f06671c1c19947f58be229fa3f8c9870fe3116c50d47d1881e2a223e4c2eb03ed1f1e1b58a7e8f8702b43e1c64d0f871cb40f947c194fa1f063c48a7e8f7302b43dcc59f03f11e862728a7882fb29f40bec09902fb06e40bec21f02fb05f43d0c1770d311e7e53f87818f121e063c7878194fa1e0623b8a928eab10343aac3d908951d3e39681fc8e97194c3a5c3cf0e970f643a5c2150e970f2c332c407089d00fe53e803f837200fe0fe803f807e087a329c44d0ca7112c329c40d079512761bb844a88270fdc209ca7b08271afc36343f995160fe630883f9890e19921d2c3eb074b12744ec438780a6129a18ec269063b09843794125874a0496209865281c3104c18e4061870e01860308124802f005c07040b380c202ca174c06105d10fce03083f2861301841fc424780c2091a12cc259061118a603086288c43104c31043e188260f821f3c3a507cd09561c382548c470e9431146258826189211bc061046f0e1c11b4721870e32422dbc3871925006600c8cb08087010c01a4119891e04661ab81198232))) (q (q (ReplayFast.packedGroup 6 0x227c28cc1010a33014c28cc0550a33248c28cca790a33216428cc64f0a331bdc350411d88c6047653e811d95be04760f1811d88ce04760f8811d88d20476379811d950e04763c1811d95c20476110811d8f0e047620a811d8d12047628f811d95160476351811d81fa047642b811d94f2047602a811d8c9e04762cd811d8e66047608e85198ac6146228fc0050a3f2a2c28fc8810a3f223428fc2130a3f1bdc28fc51f11430ca4450ca7b1143229c413c3c50e651e1e44c8a8a8f0729f43c1c31d043d1bce4498a8a8c2f246441345738dee15ce4508573914e15ce00a86de88c729fc231c78908c71bdc3e5444193c2110639f869e885b1f4421642cf8e02118a13fc8a304ff09fc3c341338f9604ce37981338e020a4a06ac68901ab04cc06a417394fa05ce344821c808f1f2c023c04702e71e2453f40478efe011e234804793be011e232804783c6011e3e58047859e011e1a2804794fa011e10f8047808e05ce350817382e611060bb84418c2e110653f84418f1e1562023c469008f2764023c1e3008f277c023c345008f087c023c21d008f29f4023cadf008f07bc023c467008f07c4023c465008f1d4c023c77f008f0c9c023c7cb008f0154023c689008f15cc023c04708830514220c783088329ec220c4cf05ad011e1a280478882011e03f80478ac6011e01b8047808e22be2ac88af94721bba167c2cf115f1cfc53e48ad8c8e2052194c145065122ae0ec80bc91530fac454c34d1153194422948a782da229e32381fc84ff09fc453c4c114fd229613e88a58e02229638e82b4914709fc37948a18dee0ad2372c7ef0dc915862b386c6868f0d1c2b0489f80be040203ac3cb00eb156403ac07509ed114632984518796114657a8450913b253c36f44d589aa2a2a20dc56708351f060dc87c0912f2a2c44bc579112f1f4416848919bf222462f28df6911f00ec10e488b94fe222e0d8888b93de181a443c48f051921c623788718a5a17ea2c6ca7f0b1b27c42c64089811221c62d5887190e2221e03380fc82770d7c3d540bd8dc202f609d83ac814b02f4052487f8d2e21fe380887f8e0a0a22438c5ab10e121f64d1832a90f321e453e487b85ea21ee1e38573896615ca43cc5cd0a91035610880d58d12035606a825a8f3b093c43a42f781220bda05ac35d016b02d43cec3850f39158e2af856290ef0dec36c4875835a0a2238ac715150d04ce062825a804729ec011c12b004704d4011c13300470e240114871820e21c60388022902b014c40ac8150b55027e04f83aa8b57014429fc0550d2d120e27a848389ee120e241853e82731c042d540b7810e02da08bc139022d1c6e4498a8a8ceb19d42bc40198032331a2dbc0191989096612c85b68cb722e432dc8bd152d05b632d816d82da29e22cbc5970e35215e4408856859f0d1416746f1849e1bc22b1c56314f518363068a7a8bcf179c53d47c7849e1f1a0eec53d03b9142e205850a89db094c27645bb8a7a16ea414c0a9105101ee02f807a90b7254c42d42638a62098a330c0b50cc121ae2068870874b261c1d247a58e021e92342c98d0d0912e625c84de8fb71f6c003447d88fa0842433c9511435205e4f583c6887b37f421ecdff087b10f46fc48138f1e0cb2201c4b108050e4645b839080270e04009c0131511179e2cf86c6863724b418dca8706370c6c2bc41b5889606d62f381b48e031c040dac1b515011fee49689d88e4b0d1439247778c7a20823afc9610ebf254c22547258aca1c96516832c8de31fdc53f432d95260cb6134832c8d5f0e5c544439b95120e6e1c2839a8d2b1c0434ac1ad064d19ae68e866b85d6347a038c0fd00e301c4083466186be198622f833c86df05f41b7c36f0e3d0f761a283dd8932277a04bc09707bb0f7432945c1882e1702319c1650c670574319c3cb0c670f4c2e0c407076d10f66fb843d8bca10f22c5ca7d0b1713ec385454194fe14763b186de89af252426bc82109af1d7c39244d3821e162a191c32309a71894269ce4f09a7186c269c32109a7118470944a38efa1d221ddc919066d0e760b1839d82da1a7a1b1c13906c704ec36f431989f61cd2148c13d0445096e3bb8a7c833b29fc0cec9eb0e55008e011821082fb1c340bec19d0e3d03b634480ed875603fa071c7fb04ad031e0da80c78ff2031e35080c7827a0d32046c0cb011b0344046c0c3011b031c046ca89011b0834046c25b011b01f4046c4a30d1101e61ce8079811a1562031c06300f3192403cca7d00f32a4c03cc47700f3098403cc95900f3252403cc07901c7117c071c35f01c712bc071c3eb01c70f94071c3e301c70f64071ca8701c714d4071c0e301db082434d40e38c92038e54980e392a6038e4b080e38372038e1e580e39026100203cc06300f329f403cca9300f311dc03cc26100f3254c03cc95d00f32a2403cc96100f3256403cc94900f3038c03cc68900f3086403cc21d00f30aa403cc1bb00f306e403cc21100f30d6403cc07901db29f4076c26101db21d4076c3cb01db0f9c076ca8701db14d4076c92d01db192434d40e394fa038e54980e388ee038e13080e392a6038e4a480e392b2038e4b080e392ba038e54480e380c6038e0be80e38c5e038e32480e3811a038e19780e39516038e53e80e39526038e23b80e384c2038e07180ed90d603b61ec80ed88ba) (ReplayFast.packedGroup 6 0xe0658a86de844f089c53e417995fe13fa00bc019002f339400b401984b2006600c8179995605e61c0817994fa05e62db817982f232d21c0c259070300641c0c51b1955004e0098381950e0e061c085018a022a2212ccc6704b1140628085cb8b9629e23fac37705a11b9e32d86e687bf0f7c2b447dd94fe1f763d188168fb325243c147878332084a3c1c9ef143d1d9674c876587223a6a2fec5fd14fd17966f885e59c0a179670385e59bee17962f28dea8e3b2a2c38ec895075d1c664f88a7e88d302b423442ab8fb20aaa379c4050de7102c10a45618ac229ea327ce490c9f0d1c723461b8a5a1a5a2e9ca270ba727ac53f459b8512166e149859b8dee166e24787ca8afb1bec36b457384a2130a2b8c6f70f990eee4a483bb92b20eee1ab83bb90a60eee1dd86a08adf0a342b7c789026515ae34b856b90ba214a28fc9870a3f116c50d4507868e0fea234c59f03e50d3e0b6834f869e07ca0e8ca7f03a30744234c80310390c6653e8319934a0c660b8831982b60c6206cc0d9097d072e0e5846996221d220e5c6db03971b5c0e5c1cb06f5111650d844583ca288205ac46701690d4603f83518abe0d461a8812a882b02bc27243659bce0d9630d83659c06385a178c5d306c9039653f80e59aee03964118506818f158453d4047818e011e53d8047808e039654080e5828a03920f8c26103e315c453e41ef94fa07be0d8887c83c70c4424540e5818e039653d80e5808e039654080e595be03960f880e581ca078e38081e383c607be43a81ef85e207be32381ef882a07be07e81ef915a07be02a81ef802a07be53c81ef8d2e07be2b181ef923207be49181ef8db607be1bd8a7e83c703940f1c0c703c7116c0f1cadf03c7078c0f7c1f103df11a40f7c1ef088b1c04222c8a7088b1d94222c8a7088b1c04222c77f088b29fc10bca7b042f0f0410bc749042f01fc10bcb150ad507be02381ef8f3a2a02072c04701cb2b7c14440c7808e031e56f80c783c6031e0f880c788d2031e22280c783de031e14480c79502031e28c80c7882a031e07e80c780aa031e38080c7842e031e45380c7915a031e53c80c78c12031e2c380c78ac6031e07280c68a33226454542178f3a2a020f7c44503df116c0f7cadf03df078c0f7c1ef042f07c410bc469042f229c10bc427042f276410bc919042f248c10bc92d042f2a1c10bca7f042f0f0410bc563042f085c28cc05314f1111628c844588b61116222851f950e1ff2222c047088b2a04222c145088b13cc222c1f1088b07bc222c4450a3f2a2428fca790a3f014c28fc7030a3f01fc28fc0470a3f2a0428fc1450a3f146428fc45b0a3f11a428fc6c70a3f184428fc7dd0a3f16bc28fc57b14fd14662228519951214660238519950214660f7851988ce14660f88519828a146642685198a32147e543851f89e6147e53c851f8532147e28f856f882a15be029856f806615be381856f820215be03f856f804a15be363856f878a15be002856f842215be04082c88a3f2264545451991022a2a260c07f0983157c260c56f0e051116023844595be111622284c18512130638084c18c8e10ba222c047088b2a04222c1450889118e41b8578888b116c222c047088b2b7c222c469088b1114231c72d08c71c9c231ca8b08c716bc231c59908c7118c260c88109830f14260c56709830fdc53f44638f32118e549846393b2118e49184639232118e2b384638c22118e540846388c6130638084c18cfe130614784c1891e130613084c18fea0dba231c3c114fd11162b386c684ff22644ec40999526026604c817f896215620bbca7d02ef087c0bbc17702ff05fc34f422186ee088620782218a5e079e2b38a88823b1b5c072c1e70dc1011e22d804795be011e0f1804783e2011e234804781ca011e4ec8047823a011e18d80478dee011e4538047899e011e2d68047914a011a08eca7b023b11a408ec45b023b039408ec9d9023b248c08ec11d04431d4c110cadf0443078c110c1f10443088413fc71d04ff1c642b9422195be08860f8822183c6088645382218dee088622d822181ca011a10bc07f042f158c10bc567042f29e410bc57d005d047622d811d84fe0476072811d95be04760f1811d83e2047637b811d914e011a072c0e5023b118c08eca7d023b116c08ec1e3023b07c408ec465023b11a408ec11d042f088410bc21d042f0d1410bc9e1042f149c10bca87042f105410bc923042f216410bca8b042f226410bc101042f227c10bc055042f014c10bca79042f193c10bc6f70d41047620a811d84fe0476081811d91322a2a072c11d01cb2a4c072c46301cb119c072c1f101cb11a4072c0e5042f226454540e594fa03960728217882a085e54582178b3629fa072ca7d01cb1a24072c00501cb1054072c0e5042f29fc10bc4c1042f161410bc44515150476231811d94fa04760f1811d88ce04760f8811d88d2047608e8217842e146653f85198a32147e20a851f8d12147e28f86f39516166e449859b90ae166e543859b8e22166e351859b94f2166e327859b8b361cca28fc0050a3f147c379ca8b088b2204222c88d0889147e37b83288a332264545421794fa085e18e821c823b047410bc463042f29f410bc45b042f07c410bc465042f11a410bc345042f085c28cc4ab0a33149c28cca870a331e1c28cc4150a33)) (q (ReplayFast.packedGroup 6 0x72e4c381cb83960c263a4830994f20c260b6872e804f0fcc013c0270611187e3a48a7e8b6f1d2453f44618b6e1e1a000c61f00030004230c4611c3501ae0358639842618e65f786398b9a2fc230cc16d0c33158c36b45b98db616e658886de857f0bc415fc893057d023e53f808f9aee023e360808f8616023a2dbc605047d0e061c085748b4f279c50f40eb868e1bfa02ec05d01d5168e54085a38dee0ad2191c69706471a84191c1cf0529095637b8328847724b411dc89313c908e611c823b8476095612a832390ba0c8e18183239bda0c8a2cac0b5150d163e00a8a1e80fb1a7c03ec7cf00fb1a6403ec16d00fb29e403ec05500fb01f4381456f8c721eca27bc84f09ef27c451043c980a61b0a060c0c114f903ae1ac80ea878727ac513430791061e4a17fc2ff060d0d6e4a4835b941a20b2087c10f06b7044c3a2432386b60c8a196c32d04a90e061698d3e86b70d6c17742c385d20b0e17f82c3860e0b0e65382c3997a0b0e66b82c385860e06667838184aa0e063ba838184720e0661180b281332a0404cc2510511025604a809886b70b0417343418472095214fc2a5078504b6510812d8b961bba00fc12d003f168c00fca79003f007c14fca89053f01f414fc59f053f02b414fc29f06830e2c1a0c25106830514095429f825a0a7e0a2829f825a0a7e00a829e86671bdc098429f930a286a0f8ca8703e30a940f8c35b058906be0d78a88839b2a041e4412d950204b637b8326824f0a9c017408f8606023e11d808f8582023e42e808f85ce023e6f6808f85de228200fc08f003f186400fc01f024f29fc093c647024f085c093c6ab024f1acc093c34d024f2a2c093c8990831023e30c808f8b2a023e2d3808f8816023e549808f811e049e545812783e2049e44c81278c5a1bba047c64f011f1864047c251011f0514149402386f60e0200fc595003f169c00fc56f003f193c00fc01f00470bd4011c98500472574513401f9526007e30c801f8666007e0d6801f8c8e007e011801f8c9e007e128801f8b3e007e056801f94fe007e00f808f84f6023e130808f824e04aa00fc619003f193c00fc023003f094400fc01f011f116c26f401f8c32007e199801f8c9e007e011801f815a007e2d1801f94f2007e1a0801f950e007e14f801f9526007e323801f84a2007e2cf801f86ee007e21a801f839a007e3d2801f865e007e27b801f825a007e23a801f811e007e108801f82c2007a1a0c1ad0683191c1a0c70106830d042c7c9250b1f246c2c7ca7f0b1f0dec10b43338c320cce0a283328adf2a2c2b7c8990f31102e545840b91321e62199c64f06671864199c2510667008c199c0ad0667167c199c12b06670a24199c95d0b71008e30c8023828a008a10bc701042f21f435d41cd9526073620581cd880a227a093ca7d024f1c1c093c701024f167c093c0ad024f01fc093c7a5024f0474093c95b024f199c093c357024f163c093c1cd042d008e2ca80238b4e008e01181279516049e44c812795261e62011c023024f29f4093c619024f16dc093c647024f193c093c251024f167c093c5a7024f1654093c0ad024f049c199c28d06670ccc2b7c1350adf25743d24333891e0cce19981f0824f008c093ca7d024f1864093c5b7024f193c093c251024f09f4093ca7f0add008e54580239132008e30c80238b6e008e0d680238e02008e32380238686008e32780238712008e1c1802384a2008e2cf80238b4e008e2ca8023815a008e4518023824e008e22d80238b12008e130802388ee008e25780238e3a008e2a880238266008e54380238c86008e1a980238422008e011888e91471864451c64f11470944451c5891147167c451c0ad114704d4451c95d0b711c763cc871d95161c76244871d87221bba2dbc64f0b6f13742dbca8b0b6f16dc38ec71d11472a1c451c3e31147226416848a19c0e0c8e12183239c060c8e00983239c3a0c8a3b8ca7d0ee31dc4109432380020c8a43ecb150dc112962528a7c8c332a0430cc6f7064d148e30c885887bf0f7c29147fb861a08f611e87fa8d83333c360c6c119990b4e169887c865b02cc11c4093811e024e049832c913f156444fc4730429225611d885c8cd70d142ac454b8dee152a0e6c5cf039b0734385441d8cf210722fec5fd1841193e4ae864f8e62286a1b7c35706dd0e36135838d871a2a4a252c213094b13ec252462d84c218b653e862d834218b60cf841e894b26b42a4443d8df61292072c66b01c9004e009843c860f319c18343e18c9e0f82030c66b00c3319c030c01300c108e663382388c43193c31042438026090a11bc66b046f319c11b400b8026002a160c66b0581005e00b862d8cd618b2315c66b0c57005c315487d8cd6349a42ec0131bad21663278e4c8033006466f425984b232b240ec01919c1205e3358d2a8ffb19ac69747fb802637623c3c0131bb519663278e4e8c8b193c728462584b232aa14fc35b053d17f661185fc8b97067c3c3401f94f2007e01c801e853f0a7c1e145b980fe14ba2dbca8b0b6f20dc2dbc5791131028605085b886cb19641b2c6450445049632781259be204966f681259c0e049670d81258c3a049600081258c4a049609283659c9e0d964488364843f11dc10f451b8ff6224a191c64f0647386419145018e9214064f7833689ff254c50f43818782) (q (ReplayFast.packedGroup 6 0x2a040dec1cd037b13b40dec08d037b02a40dec701037b175c0dec253037b06f417aca7f05eb24b417aca8705eb248c17ac919038506f626d81cc817b1bdc05ec1bd017b023405ec92d017b2a1c05ec0a9017b073405ec253017b1f2c05ec273017b02f417ac3b505eb175c17ac52305eb139c17ac58f05eb1e9417ac6d705eb29e417ac12b05eb13a417ac4cf035d02f605e82f594fa190a0dec1cd037b119c0dec08d037b24b40deca87037b248c0dec919037b02a40dec253037b0ed40dec5d7037b06f417aca7f03870d440e1c1c305eb1d2417ac07f05eb13a417ac16d04cf0f2454441bd870606f653f81bd86f606f636f81bd8b7206f645381bd94f206f602987aa817b02a405ec36d0fc5023604680bd828a02f654080bd8dee02f6194808d839a0236129808d884e02363b9808d892602360e6808d811a02f627680bd8f6a02f605e81bd913606f615f81bd837a161205ec0a9017b094c05ec5df017b099c05ec1f9017b139c05ec697017b1a7c05ec055017b041c05ec203017b29f405ec66d017b092405ec40f017b2a2405ec53301790926129824983f209261758249891e092626f824985ea092600a8249878e09263d28248811b023429fca7d0a7f190c3e542678152099e12982678706099e1c4853e811b1dcc046c493011b0234133c89b04cf0afc133c58504cf29e4133c05504cf192434b408d8c9a02363b9808d81520236249808d839a0236129808d8bbe02362ee808d84ce02360b6808d8d2e023602a808d820e0236101808d8a4602360d9808d835602362eb808d8dae023619c808d8f4a0236274808d94f20236095808d899e02363c3808c8c9b02a4326c4930c9b0734326c2530c9b0e0c326c3890c9b19343ccc89b0a7d1dce54087738dee0c9a326c0a90c9b0db408146198a2e1a7a29fc5df0a7f177429fc1f90a7f1eac29fc16d0a7d06f653c81bd80aa06f21a8c64906a30d4436b45a58716169620784de8b1f18640f9435386a612ba2b6c92d04fd124e249856d950215b60e6856d828a1792249c1cd0927094c249c69509271bdc22ec32708bb1f2c22ec48f0a450ce636b83398652158a157c347085107360e682af855e0ce622e8339849a0ce6420833994f20ce653f83398ada0ce619c8493828a124e37b84938b72124e32687ca88bb15b422ec6f7064d0ea64c087488673175c19cc56d04871bdc19340138486004a116c15d0459073615781cd839a0ce61f48339950e0ce644983a4839b15b40e6c6f7039b0ce40e6c987039b0e5c0e6ca89039b07341d4c2af07530ea422ec37708bb254c22ec7d708bb146c54343a9930e286a0e1c6d703871b6c0e1c1c306f50ce61578339835a0c9a0e6c1cd06731bdc2b641cd94fe07362c781cd867207360e68a9286730abc19cca7f067315b419cc58f0673147c19cc95306730ddc19cc33907530ea422ec49308bb11742d2c8730b4b09cc3a1458f8bae147a19cc7010673124c19cc45f0673117419cc2af0673261c19cca7f067315b419cc39706732a2419cc58f0673147c19cc377067306b419cc95306731d0c19cc78f067309cc19cca93067320fc19cc85b06730f9c19cc79106732a1c19cc62f0673224c19c458f8e02163e0d683a88adb2a042b6c1450adb0abc2b6ca810adb09342b6c1ad05110abe157856d8b4a15b6157856d8dee15b63e68a7e855f2a04157c145055f15b4157c2af14f915b653f856d950215b600a856d943615b64c0856d849a15b6054856d8f6a15b6137856d8ada163e247858f85d6163e103858f8cda20621efc3df152515b6540856d849a15b6144856d8e02072a157ca81055f163c157c679055d049629881258a7a049653c8125835e2a1a091c123024b0854092c1250481148e0a2829287e30fc43b944ad8d0625fa190c79915010c7e1ab87bc830324640c040e1864203862b680e19d660386070831f8a460c7e256831e8f331bdc3a343af875e2a1a3c3c3470af11cbe3c182228e3b286c38ec9d90e3b0ddc16b462387d6188e496862388a6188e03b8a868c430f2c310c6210429169637b85a48c430f4422645a58152169653f85a58b4a188631186208d8712ec25746218262188619386218f9618860318621849a188624786218f02188601f86218c421b0e4c386c384ba1b0e36f864d8ec6163a311c145064d18861cb86219446188654486218aca18863b186218ab2188636f862187b21886206862188ba19322d2ca7f0b4b09542d2c6210b4b1694311c24d064d0f261e48a788b4b26042d2c9870b4b07cc2d2c16d0b4b188c2d2c3270b4b00542d2c1cb0b4b1b7c2d2c4a30b4b06c42d2c5a50d87226c16c4623864e188e44c8623802a128a310c3270c43005450d456d8c42188a18fc31f10b10b9640e82e4803300642b64699903a15b212cc2591985196612c8cc08c4b1894660432186421962172c2e50ff915b62b687fc85c70b8c40b4117827a045a099c1330519193e26a889686b725641ad448389062a4a06bc5b901ad191644c885680eb01d454942b5856a2a0215fc899057d05e60bc832e83df06940f741a7834e222a31cc875150118761a388468bcb1e74540450b82d6142a15ac78905690fce70283f38bca37e21c0c99910890c6618c87b686131874322423f847e1e1a092c01d02490b161a382c4811f335c047c381011d) (ReplayFast.packedGroup 6 0x2a2c061c51b01871bdc061c25501872a1c061c0c3026f2a2409bc311026f04dc0a1c01f0287050c106c40f041b16b4106c41903db01ec0f6c89b01f9050e0a181ed8bae090a0a1c02d0287261450d41378c8e04de4c281378e6604de38881378e1e04de09b814389ee050e05a8644826f191c09bc985026f1d4c09bc77f026f20843a440c3805a030e32380c3930a030e1c080c3818604de1cb81378b4604de549813784a60e82061c9eb018700b4061c9850ea1024e04980c38dee1f2a053c3610669024e04980a78f1229fa049ca7f01271e3c049c093014f01fc053c6f7014f00b4053c647014f1b5c053c063064d024e53f8093805a024e19c809384e6024e53e809383da024e12a80938dee024e1f2809387d6024e2a7809387c6024e5438093814e024e24a80938286024e054809380aa024e038809386be024e1d78093820e024e06180938f1e024e0498137826e0836126832683db29fc0f6c1ed041b0954106c6f7041b29f4106c273041b02a4106c143041b1e04106c20d06db01741b6c3af06db0d7c1b6c45f095d08363c7820d8f020836049820d864e0836141820d90da04da0f6c1ed14fd030e06880c3818608361b6820d841a1aba0f6ca8b03db09540f6c6f703db00b40f6c64703db29f40f6c33903db02a40f6c14303db1e040f6c78f03db0e040f6ca8903db0f7c0f6c0fd03db040c0f6c4af03db03440f6c0c303db22b40f6c20d03db29e40f6c1ed074f0c9c1d3c3a70c1107b60f6812a87bf1bdc1efc89b07bf0d841efca8707bf0c9c1efc64f076f018c50d43af818208421c0c7510703257428e436f91360dbe1b083ae867300b44c2432193de0c864f8836e82872a2c0a1c899028700b40a1c01f02870edc0a1c32102871c040a1c2cf028722940a1c32702871f2c0a1c2830287191c0a1c733028702a40a1c01502870bac0a1c6bb0287050c19cca1b06731fc419cca2706730ce41c0c1ff070315941c0c201070329e41c0c161070305ac1c0c1cd07030d344f2432186420e0612a8380876f00b44c243a78f1e0e9e3ad838980c61b7a151c2a3150d0e0e41786fe870309342cd4353849a0ad209aca8b026b20ec2bc408994f2022609a8089811204aa016c02d15150d4649585c6841f083c395432986461b5a192c3cb064b0edc192c40507a50b961a282e58f02276a14bc3df064909661d3832484931ce4124c1a706ad07361a281cd945a15620e5c03d0069070e66d82e4837b329c12c40e18a4203820d8ca7d036306c440d41af929606be4ad8356817b226c3c3408d837611f201dc409097100b6016803b8e0200ee0e6803b8dee13b2016c1cd005b0234016c253005b139c016c321005b0514016c1cd005b00b401dc40f00772a2401dc37700771b5c01dc25300771374274402d837a00b60a2802d805a00ee491803b923200ee0e6803b811a00ee0de803b815200ee53f803b802a00ee129803b83e600ee0b68748805b29fc016c493005b00b401dc08d0077073401dc253007706f401dc1af0077139c01dc697007714e401dc4c500772a1c01dc69f00770d0c01dc899007702a401dc1f9007702f401dc01500770ccc01dc6d700770a2401dc28d007701fc01dc24900770e2c01dc38300770e2401dca8900771bbc01dc579007720bc01dc5670077155c01dc8c5007704d401dc517007700ec0e1ca7d038708440e1c20506a506be0e681af84a606be01681af913206be04681af817a06be0de81af802a06be05481af870206be4ec81af83e606be0b681af835e29fa0dec0bd037b2a040dec4d10c4d02f619480bc835f26043a440bd839a02f653f80bd8e8e02f600a80bd817a06be49181af923206be1bd81af925a06be54381af815206be12981af839606be0e181af94f206be0de81ae839707340e5c747039700540e5c0bd03970e2c0e5ca89037b29fc0dec919037b248c0dec1cd037b094c0dec1cb037902f624980bd805a02f614b80bd94f202f644c80bd815202f654980bd811a02f60e680bd84a602f63a380bd802a02f61a880bd89ce02f60f980bd8b0202f626280bd8d2e02f636b80bd868602f60b580bd879602f654380bd80ee02f622980bd893602f21a8c1cd06a302341a8c49306a300b41a8ca7f06a31d1c1a8c01506a322641a8c0a906a3094c1a8c9d906a326041a8c4a306a305b40f942f5842a0bd61e88452838719240e1c5630dc5023604681c3828a0c82046c1cd011b094c046c427011b0bd4046c02d011b2264046c1cd011b116c046c987011b1d4c046c5df011b248c046c08d03872a040e1c015038715b40e1ca87038729fc0e1c253038702a40e142f589b607320dec95d037b14043a841258a8a2a02046c08d024b0ccc53f40bd89d20492046c6f7011b29fc046c1cd011b094c046c02d011b2a4c046c899011b02a4046c5df011b24a4046c987011b116c046c4b5011b1194046c747011b1f34046ca7d011b0984046c03f011b0f2c046c559011b1324311402d805a02360a2808d84aa2a02016c08d005b24b4016ca87005b02a4016c1cd005b094c016c0bd005b2a04016c4ed005b1ed4016c5d7005b1c04016c1bd005b139c016c02d05eb092417ac40f05eb2a2417ac5330dad00b6054802d8fc600b6129802d83f200b601682f587060bd61d582f58d460bd653c82f58ac61b5a0dec0bd037b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d2276c55f09db0d9436c40ab83de02aa01bc6f7006f1f2c01bc273006f13dc01bc093006f142401bc507006f093c01bc0c7006f2a2401bca7b006f13b401bc6c7006f20a401bc07f006f157c01bca79006f014401bc163006f105401bc0c3006f00dc28ec4c10a3b07f428ec3d50a3b133428eca870a3b134428ec04b0a3b19ac293450989ee1426049850994f614260d6850989da14262b085099512142654585098d8a14263638509905214262af850994f214260b18509898214265438509912614261db850986ee142616b85098a3614264c1850994fe14263ef857a876f1bdc1dbca1f076d141e049850794fe141e3238507930a141e39985078eba1b1227bc6f7064d13b637b84ed864e13b604984ed89da13de54584f7818e13de54484f7835a13de53d84f787ca13de36384f78abe13de53c84f78bf613de327889289db024c276c56109db2a24276c1ad09db29ec276c3e509db1b1c276c6c509db157c276ca7909db17ec276ca8b09db1bdc276c7e509db224c276c2d109db0ddc276c3b7143d13a641084e98b4e088a0f1c1e31511043e364810e846f0bbc11bc23709d314dc6bc44e7930e139e15a89de88fb29ec23ec56707f10f4e04983f8812f170404bc09707a50df60fb837d88fa0df64c38396834706840d1c1a306f912ce4c084b3930612ce4cd84b3933212ce04984b394f612ce53f84b38f1e12ce1bd84b393d620aa1dbc7cb076f1d9c53f40b7951602de37b80b7816e0ede3e583b793a20ede4c383b7876e12ce1bb84b3812612ce36f84b38dae12ce4c284b38d8a12ce2bc84b394f612ce0a984b38abe12ce2ad84b3881212ce09084b3906212ce53c84b390e21a5a1dbca8b076f1f2c1dbc327076f03a41dbc579076f10141dbc12f076f20c41dbc697076f1a7c1dbc0ef076f05541dbc09305e329ec178c4310d8d02de37b80b789ce02de19380b78f9602de13980b794fe02de2b880b78f1e02de3c080b7818202de54980b7816e0bc61af82f185e20ede1ac83b784220ede0ca83b789660ede40983b78c5e1bba0cac063143502de37b80b78f9602de3c080b7856a02de25780b7951602de44980b7816e06562dd819587ca1a5a05bc6f7016f0c9c05bc287016f279405bc345016f1f2c05bc273016f15c405bc195016f0edc05bc4d5016f193c05b43b7864e0ede27483b7812a0eda274c3d909d329f4274c17709d306e43ab44e793b2139e4498a8a89bb220426ec88d0ba113264038a9289730f3425cc1a30909125645d83a2811f29fc047c509011f1b04047c341011d124e4c18a2086db1afc1b6447d83ee11f656f81fc81630a94058c0b1005d0cf6152833d81620cf2235ce0308d73804235c8911bcd117e545845f94f6117e41a845f8ace0c1222ec37f09bd0ce653d8339815a0ce60578338881300b4204ca7b081320a4204c85f03e5101626a84058a0e15e21fac76114fd070e53f81c38a6e070e41181c283cf103c0f343ad870a084211cc2eb03f5049e314812785fe049e32c812799b6049e1718127994e049e65e812799ae049e16981279a8a049e2f581278bde049e6a781279a82049e160812781a6049a0e1cd77038718a40e1c2ff038719640e1c1c30473336c11cc2e30473352411ccca7047332f411cccd704730b4c11ccd45047317dc11cc605047308fc11cc62b0473185411cc00b047334fc11cc5ef04730c3411cc23d047337c411cc60304730a8c11cca7d0473354411cc0d30473039411cc0b30471071610881c5814a0712132c76904cb0cdc132c02304cb06a41d641c5838a09921f0c3e1052d0fce2c8886087e314f438a43a1874229ea1efc9d9075f0c6c2d643a782be1ada1d0c57b0c210e2e3c787ca837f073c0dfc6d7037f1b840dfc11d037f06fc2c94381955607e21b6c7ad0af50d4e0b68353815a1d3a19cca790673157c363433594f20cd605788a6865b0fd453d432394f60c8e0b7832382ea0c8e2c886b6856b0ad4191c6f706470c8c196c45b065b261c196c327065b018c50d432388b60c8e4c3832394fe1fda167c95d059f159c36d42cb94fe0b2e2bd82cb84260b2e4f8873a856b15c453f42a39be20fca10fc21f14f90956363825581ea1b12129c63d04a7192c1f8420d81720836235844e83db254c2be41958f1e1f2a0b4c91902d327940b4c75302d32664031413782c60652093c32d0605030e53c80c382d2049a05bc7f51435024e06180938d2a024e53f8093812602de01680b7816e04de3238137930a04de06181378e0204de1068137924604de30b8137856a04de2eb8748816f030c05bc701016f02dc09bc1ad076902de12a80b7950e02de53e80b783da02de01680b7812602de05480b7951602de06180b7859e02de38080b7826e02de49180b7923202de15180b7808e02de12980b7866a02de54480b7862202de20780b7871602de05a80b78b4a02de16580b78f8a02de05b832394f20c8e297832386460ce6344833980aa0ce62988106866b008c53f42a381860a8e38082a385460cd62eb8326854700b4151c985143509560168255812609564c282559516146a0f6c6470059030e06181ed8dee07b60f6845c841b2614106c4410f9507b61a98a7e8287144c0a1c2a30dd504de4c28137883204de13f81ec818729f4061ca7f018700b4061c09301872614061c0a90187) (ReplayFast.packedGroup 6 0x36414800d888a003650d800d9442003621e800d8f2e00361bb800d94f2003614c800d9516003613f800d9132003625a800d87d600361a6800d876600364ef800d88a600363c2800d845e003602d800d945a0036392800d8ab20036549800d81160036377800d814600361d5800d87320036006803280d3024c034ca7b00d310bc034ca8900d30564034c069032702b40c9c0af032729e40c9c55f015501a60498069930e01a607e8069820e01a6290806980d2064e24d81938266064e377819393be064e18d81939472064e0cc81939436064e22281939442064e54981938746064e1bb81938e4a064e1b7819388f6064e051885482b301540acc81502b3209419441398d2e04e63508139839e0a4209aca8b026b20cc09ac97f026b056437f412b850604ae143812b84fa04ae039812b835a04ae0c9812b86a204ae049812b94f604ae380812b8f9604ae09c812b8d8e04ae20e812b825604d62af8135824204d653c813593a204d63ca8135826a0e6e543839b89160e6e1cd85198b861466494887e873705541cdc69f139d04e6049813994f604e638081398f9604e64a98139815a04e609c839b94f20e6e0f6839b8dbe0e6e2a9839b8ab60e6e0a9839b8736146616c8519939e21fa1cdc6ef07371e541cdc135073704bc1cdca8707372a5c1cdc0a7073714ac1cdc87f139d0d4638083518f960d464a9835193020d4649483518b920d4634f83518fbe0d46077835182aa0d461a8839b85b20e6e3be839b8dde0e6e4ed839b89a20e6e3a4839b825e0e6e39f856e86a3024c1a8ca7b06a32a2c1a8c6c706a310741a8c55f06a304841a8ca7906a3150c17841939516064e0398193850e064e141819386a2064e494819393b2064e13f81938a42064e4148193832603f21a8c09306a329ec1a8c95306a31c041a8c3510737161c53c435181260d4653d8351835a0d460398351850e0d463808351885e0d461cd835186a214362fd8a8886a316ec1a8448b87361a8a1ebc0a509c907163c8879e80e70a0c039c1c500e50e6e290850c838b0ad417d4073850e01ce14180738e0201ce1eb80738c8e01ce32480738c7a01ce53c807380e6071641081c5923207160e2839b930e0bea0e2c9d9038b0afc54540738c9201ce53c80738c9601ce31e807380e607164c382fa80e7289c039ca1b00e7155c039c073038b27640e2c2bf151501ce049807394f601ce1f58073869a01ce4968073840201ce4f38073950e01ce16780738db601ce54980738a1601ce3518073951201ce03f807383ce01ce3e580738a3201ce1888073853201ce245807388a601ce4ef8073858e01ce1cd807386fe01ce1e580738e4a01ce03981c48aaf14842abc7530aaf140453f43d78aae0f5e0b683d785060f5e41483d792520f5a2abc2870aaf19242abca790aaf0afc545454594f6151619885458fe6151605687368a870afc3ca450d86c2143609a8a86893714843df419380aa064e0c9887e841f1a84107ca79041f158c0df41f583ea083a0f7c5230e6502260498089950202262a18089805a022653e808994fe02263838089930a02263998089849a022605680898a4602260a280898936022614480898e0202260f78089802a02263a480898dae02263d280899246022600380898a1a022630580888a87191c016407b80f6150e0498a8088d737b4235449b8f12221a08bc11714fd120637b83b8887b159451042d98bb20b6629082d9815a0b6220ec093083b184c53d433980aa150a15bc2eb056d0c861908a7c815302a419c41178cba045a1b6c5f106d90dbe49488a884930dbc54541b18e7e0922058c0b114f100ee1bf803a834b06940d842438dee1f32032c24315010176032805c87bb14841ee42558c8e00b2095c09304a902ae04986c680fb123c03ec78f051d01ee049807b828a01ee03d807d849a0a2203dc1ad00f7254c03dc02d00f7261403dc07b00fb051403eca7f00fb148403ec92900fb024c03ec57300fb289c03ec28d00fb27bc03ec67900fb123c03ec41d00fb02ac03ec87f00fb1204399407b80fa01ee544807b80f604ae26a8a8680fb00b403ec98500fb024c03ec01f00fb219c03ec14500fb026403ec70100fb191c217407b92a601ee494807b805a01ee4c2807b93b201ee049807b803e01ee0a2807b815201ee1b0807b8ae601ee513807b94fe01ee144807b851a01ee4f7807b8e0201ee33c807b80f601f603e812b94fa04ae07e812b8aee046200fca7b003f051400fca7b003f00b400fc985003f15cc00fc093003f0a3400fc48f003f254c00fca1b003f289c00fc1df003f19e400fc41d003f151400fc929003f02ac00fc733003f21fc00fc0ad003f007c095c0550257160c095c43d02571484095c49b0255151653d8545805a15164c28545812615162b98545835a0a221b2c55f06cb0d9436b453f85f214fe01a853f810a15fa21ec07f087914ce37d842e8a4f123c2c645238b3e148e00f8a7a8a0f2514283452191362a2a28ec3e30a3b0d1c284c9790939141e4a6822289ef2a2c27bc8930c9d0e0e545838391820e0a1beca8106fb098414741698c8e05a60b6816989ee05a6324816994f205a631e8169951605a63ec8169866e05a61a68169815e05a60fb816986fa05a60b485079512141e44985fa82d3261c0b4c65702d3207c0b444f7849e)) (q (ReplayFast.packedGroup 6 0xb9c11b40cd84320336066821c84ab29fc12ac9eb04ab09b412ac6d10e7509461f5825187c62762044c1450111026633c828c811300b4044ca1b0113289c044c25101130954044c5650113022404cca890133011c2d24089813202263808089885e022204cc0930131022653d8089828a0226044827d849a04ce09980a7814e0a4a0a8c03502a302042bf41338cf2289a095c50b150d04760d687d681c71c04071c0e3023b06b41dc40e38a7a153a053c00d0519028e3898a7e80e71b84039c11d0b2501a61ac806988ea12ba006c069001b01cc006c701001b0a1c006c093001b29ec006c42f001b2a24006c1ad001b09f4006c283001b0034051c0a3014f2a2c053c797014f2264053ca79014f029c2fd40a38126028a053c257014f024c053ca7b014f2a2c053c133014f0554053c0e9014f04bc053c579014f20c4053c83d014f029c071c43101c718fc071c52d01c7038c50f40a784ae029e09980a782aa029e54580a78dc2029e0c980a781de0ca2051ca7b01470564051ca8b014720a4051c133014703f4051c52101470d84051c20f01472a1c051c6e10147064c051c257014714ec051c52d01470544194400d80d20036039800d8e020036095800d850e003600680a3835a028e13e80a38506028e54580a38126028e09980a38146029e37080a78c22029e3b08a7e8147024c051ca7b014704cc051c42f0147157c051ca7901470afc051c77d0147028c053c829014f0564053c0fd014f02f4053c0a705230ddc148ca1b0523260430f40a7820e029e03880a781fa029e53c80a7857e029e03f80a78952029e0538291950e0a4628d8291925a0a46137829187aa0a464ed82918f560a46268829182c20a461a2829182d601e2053ca79014f01fc053ca89014f0a64053c53f0f89028e3be80a38abe028e53c80a380fe028e21780a39512028e26280a3950e028e03b80a38532028e05180a785f2029e0df80a786a2029e05382918aca0a4606f8291943e0a464108291845e0a4614882f486a309fc1a8c44506a328841a8c9df06a30dbc1a8ca2d1525029e26280a7950e029e0df80a78efa029e05383518dbe0d464108351845e0d46148835188a60d461f5835193b60d461a2835189660cba148c3cb05232a4c3d841bf87b611fa053c981014f1b442db40a386ee028e50d80a3930216da034ca8b00d301a4051c0a3014f06b4053c073014f1c04053c7cb014f2864053c6d7014f2264053c981014f083c053c4a314fd016602c83aa80d3028c034c1ad00d301cc034c28700d30a0c034c70100d3029c034c82900d301a40dfc521037f1df40dfca19037f26040dfc74914fd054e1528153870a1982053ca8b014f20a4053c0a3014f06b4053c073014f09f4053c287014f0a0c053c701014f273c053c697014f1a7c053c0ef014f01a4053c361014f2a1c053c53b014f029c0a9c09314f5029e4e880a7939e029e1d880a78266029e37780a78af2029e54480a782aa029e09780a782ae029e05b80a78862029e39880a78dc2029e016832881472a2c051c0a3014f06b4053c073014f09f4053c287014f0a0c053c701014f054c053c6d7014f1b84053c193014f06fc053ca79014f02bc053c055014f0a44053c0a706a303f41a8ca8706a314841a8c25706a314ec1a8c52d06a305441a8c015065304cc194c57906531844194c121065320c4194c0f7152d0a462ed82918d8e00520dfc82904c5064e34b8193837e1a820a9c0a302a706b40a9c07302a709f40a9c28702a70a0c0a9c70102a7024c0a9ca7b02a7157c0a9c13302a729e40a9c2bf02a7024c0a9ca7b02a7157c0a9ca7902a710bc0a9ca8902a7156c0a9c55302a715e40a9c6ef02a704bc0a9c15702a7064c0a9c15305232a5c148c5fb0523095c148c52d052318fc148c0e3144d083e049820f94f6083e2af820f94f2083e217820f9512083e2ad820f8aa6083e2bc820f8dde083e097820f82ae083e0c9820f82a6083e54b820f8bf6083e496861a82a7054c107c79b0711064e2af819394f2064e2ad81938aa6064e28b819384ae17ea051c12b014706b4051c073014709f4051c28701470a0c051c70101472a2c051c51b0147024c051ca7b014710bc051c1330147064c051c0a3041f090c53f41938a36064e54381938126064e53d8193885e064e54481938622064e26781938dae064e3708193823a064e19481938156064e30881939422064e0a9819385b2064e09081938ec2064e4ec81938efa064e4ef81938dde064e1f58193869a064e51c81938332064e1d1819388a6064e11781938ade064e53c81938a161232051c55f0147156c051ca7901470afc051c77d0147277c051c57901471bbc051c157014728e4051c19901471874051c2b9014718dc424408b8d3e022e45589e080d303f4034c05500d32054034c20f0d2d003600680698e0201a61418069850e01a613e806980e601a615a8069930e01a6049806989b601a626c806994f601a62178069951201a6414806980d2022e543808b8622022e3e2808b8dc2022e099808b8c22022e3b08a7e80d3146c545400d8e020036141800d850e003613e800d80e600360d6800d825600360d9800d8356003615a800d801a01a202dc1b914f90036049800d94f60036217800d95120036262800d950e0036188800d930e00363e5800d82b2) (ReplayFast.packedGroup 6 0x2a2c058c8290163261c058c0c301630534058ca81016302f4058c281016300c4058ca7f0163042c058ca1f01630524058c1f701630bac058c26d01632a4c058c56501630dac058c27901632604058c7d901630bd4058ca890163260c058c57901631bbc058c34701630574058c0b102cb08b40b2c09702cb1f940b2ca8702cb13040b2c61102cb1dd40b2c6fb0db502c653f80b194fa02c6058816586ae1c2a058ca7b0163268c058c55501632694058c5cb01630dec058c4ed01630e54058c39301630f34058c003016329e4058c211016301fc058c05101610576377815d86e20c02018c985006320a4018ca8100630bd4018ca890063261c018c3770063254c018c7d700632a1c018c89300631014018c579006300c40aec34702bb2a4c0aec09702bb08bc0aec22d02bb20840aec18114f902f654580bd905202f606180bd950202f617a80bd951202f619880bd817a05761bb815d835a05764a9815d823a0576543815d80620576549815d85160576247815d84c2057653e815d86b60576202818080632834018c985006300b4018ca7b006329fc018c98300631bbc018c793006322ec018c5e9006300c435b40bd930a02f601680bd951602f641480bd866202f606180bd950202f653f80bd821602f63ec80bd943e02f613680bd952602f60b280bd817a057653e815d84c205720b2ca7b02cb041c0b2c7e302cb01540b2c05102cb2a1c0b2ca7902cb157c0b2c4b902cb12140b2c6c702cb1dd40b2c6d902cb13b40b2c50f02cb245c37240bd821602f64c280bd805a02f653d80bd818602f654080bd835a02f614580bd8cde02f641480bd943e02f653f80bd84da02f654980bd930e02f60a480bd83ee02f60b280bd85d602f605e819180a2064653c81918abe064625c8191934a21e205ec10b017b261405ec02d017b2a2c05ec0c3017b2a0405ec1ad017b0a2c05ec66f017b260405ec2f5017b2a2405ec829017b287c05eca7f017b09b405eca93017b261c05ec149017b07dc05ec7d9017b059405ec2eb017b0cc405ec0fd017b02f40c8c1910337025c0cdc22f0337088c0cdc357033717cc0c041918322066e3f28a86832326140c8c2f503232a240c8c10b032300b40c8ca7b032320a40c8ca1f032329fc0c8c149032313040c8c61103231dd40c8c6fb0db50596134815d950205760d6828a81872614061c02d018720a4061c6f701871f2c061c27301870534061c10b01870bd4061ca8901872604061c987018729fc061c24301871e3c061ca7d01872a4c061c22d01872a2c061c06501870a14061c54501870574061ca1f01870edc061c56501871404061c61101872464061c0c302cb0b942ac415d835a05764a9815d812e05761a38578829b05340aec6f702bb05740b2c00d064d05760a6815d8dee05764c2815d805a057653d815d930e057620a815d94f205762af815d85ea0576544815d87a60576414815d815605761a3815d881205761ea815d92a605760b2815d82ba0646319819190b60646549819184d606462688191896606461bc8596829b26140a6c02d029b29ec0a6c987029b10540a6ca79029b157c0a6c10b029b2a040a6c011029b15940a6c1ad029b13fc0a6ca1f029b20a40a6c3f9029b0ddc0a6c3d5029b0d1c0a6c1910895042e4c2810b805a042e53d810b9302042e4c1810b930e042e507810b9432042e414810b864a042e1ea810b882a042e0fc810b8812042e0b6810b94f2042e175810b8e02042e37b810b8abe042e36c810b87f2042e0a6810b8216066e53f819b890a066e53d819b8abe066e36c819b81ee066e545819b890e066e2f8819b8af6066e3b0819b90ee066e26e819b8992066e4d0819b8dde066e1be819b83360ca632d832994fa0ca633b8722864b093c192ca81064b1bdc19342f5930a0bd601682f594f60bd617a832595020c962b383258dee0c9630883258e860c9616783f485eb261417ac02d05eb0bd4192c95d064b0c94194ca1f0653052453f4325930a0c9617a8325805a0c9653d832582da0c9621783258dee0c9638083258ace0c96243832582ba0c960b2832593060c965078325849e0c96545832588fa0c9641b832590020c961a38325950e0c961f48325851e0c961928329889a0ca6247838c85eb0bd4194c24f065320a41ea42f5930a0bd601682f594f60bd653f82f592ba0bd62b382f5943e0bd630882f58eea065a149ca7b0527017c149c05105272a1c149ca79052722143f042918a0e1cba09dc13b01f9030e01680c394f6030e03f80c38abe030e53c80c3815e030e02880c2850f2a2c143c8350851071e36b81c7838e0f02141c70105071bdc145427d8a4609f6016827d94f609f6056827d8b3a1e82126c89908c5091e3808264848b18f41224185815a061654981858dee0616126818594f6061653f8185849e06161428185848606163e5818580c606163c581858f1a061611b818582da0616396818583ee06160dd8185943e06162b2818593de06163b181858912061616781858db606162dc81859512061603f818594f2061650d8185830a091e4e782479516091e15f82478af2091e377824782ae091e1c8824788f6091e21882478b22091e058824786be091e02882478676091e3388336846f1b7c11bc763143d08764a98a1a8433091c10cc34104330c0c10cc2c10433))) (q (q (ReplayFast.packedGroup 6 0x1c14097c7cb025f07b410740f3815603ce11680f384a203ce54580f38dde03ce2bc80f3825e03ce1a380f3850a03ce09c80f381e6071e0fc81c6825b02ac096c139025b08b4096c251025b04b4135c28504d703cc135c1f904d72a2c135c6ef04d715e4135c34704d704bc0e3c015038f05940e3c041038f05b40e3c22d038f1bdc0e3c551038f1e5c0e3c7cb038f10bc0e3ca87038f29e40e3c4d1038f2a240e3c16b038f2a4c0e3c3cb038f1994310412f802a04be0ab812f82da04be382812f8b9204be494812f8cc604be421812f92f204be295812f8bb604be34f812f825e071e0aa846e825b02ac096c16d025b08b4096c251025b071c096ca7f025b04b4135c70504d7254c135c9810945071e0b281c78156071e0b681c7845a071e12881c794fe071e09681c78dee071e04b81c78aa2071e4c081c78efa071e21781c7838e09ae549826b950e09ae3a4826b951209ae2af826b86ee09ae410826b94f209ae0df826b8ca21a02055c0ab151504b6058812d845a04b64ec812d8ea604b61ef812d924604b61bb812d944604b637b812d8a0229fa058c22d0163093c2cd40ab802a02ae13580ab827202ae11680ab816202ae055812d80fe04b613e812d825a09c62f08271860209c64c1827184e201b213ec98704fb276413ec92904fb0e9413ec22d04fb0b4413ec4d90e3909c6127871c825b0054096c531025b14f4096ca79025b2a1c096c0af025b0f24096c561151102c62bc80b182ca02c62d080b18b2202c613580b1845a02c61a380b1816204b64c3812d874a04b6273812d93b204b60968271925209c626c844a81630594058c5a1016304e4058c22d016311a4058c24f016329fc058c7d901631bdc058c0b104e31f7c138c3eb04e32464138c92304e31d7c138c3370e9109ae138826b84d61bba138c41d04e329fc138c13904e30ad4138c24304e31bdc138c82904e30ccc138c7cb04e307cc138c06304e31d9c138c24f143d09ae0b2826b856a09ae2d0826b8b2209ae234826b86ce09ae53f826b830a09ae1218a7c84a300c4128c25104d70ad4135c0bd04d709ac138c24f04e309f401b426b843a09ae1f2826b84d209ae24e8a1a84a30594128c25104d70fac135c92904d71a4c135c68d04d70c6c135c03104d70f7c135c49d04d7133c50d4269868e15e2128c03113b104e64c28139802a04e637b813984d604e61348139845a04e629181398bce04e62618139943604e622281398daa04e61bb813992b204e63998139806e04e609c82518a7a0946543825184a209c603b844a84d72264545426982ca09a6291826984d209ae37b826b8c8e09ae01b826b84d609c620d8271951209c6494827190c61a5a135c16504d709a4135c54b04d709ac138c22104e308b4168426b91322a2a134c26904d72264545426982ca09a61168269844209a64c283de845b1c04116c00d0771045608d8115822a096a114c4df045311741d641ff84e22a1a0cdc70703f10646545819186ce1bfa0c3c2b503fd060e15a84ae8303005461d4165802a29ea0a6c2bd004d052628b8149835e1dea049c9230127024c0a4c34b152d05162908145913203f2044c5130111050e1a686bc8217014c08040938d52024e352834c811313c4044c1430589020e41c80838aba020e37c822880f719f4256402d8e0200b6323802d835a095a00ac02d002b005403dc09300f72a04044402d805a261200ac093002b2a0400ac145002b024c00ac015150101b605481f280cf1924033c6cf00cf29e4033c72b00cf02bc033c2eb114d007e085801f8512007e380801f803e019e4a980678b0e019e53c8067835a019e21f8067888e019e22180679252019e03d8067814e019e0a480678a42019e24f806787ba019e4f280679436019e51380678aca019e38c80678cf2019e0ef806789be019e53e806780ce01b64ce806d934601b64d2806d89fa01b618f806d866e01b6041806d80da053644e814d800e053653f814d842205363ba814d80060536109814d83061cda0a4c953029324a40a4c7f1029312bc0a4c345029327940a4c2bf1515042e053810b891e042e38287ca81870d14061c47713b502c653f80b1805a02c653d80b18af602c635b80b187e602c605680b188d202c64f880b183ee02c63e380b185d61d3204bc6f7071500c617a8031951200c64c28031805a00c653d8031930600c64c380318062025e05e80978162025e0d68097941a025e4a980979052025e3cb809794f2025e0b1809780a2025e0fb80978066025e53f809785d6025e02580978646025e3a680978af6025e44480978f26025e0c380979526025e1a38096817b120454040b1806202c617a80b1951202c64c280b1805a02c653d80b1930e02c654580b1913202c63cb80b1905202c62bc80b194f202c61a380b182c602c602880b1882a02c60fb80b1806602c619280b194fe02c602580b1943e02c613680b1952602c605880bd8fca02f654380bd898202f630880bd8eea065a058c09701631c04058c1ad064d00c617a8031951200c64c28031805a00c653d8031930600c60858031829a00c60618031950200c653f8031951600c64148031817a00c61408031806202c650f80b1829202c60588165852605963f98165909a05960c681658c220596543816580fe1c0a058c985016300b4058ca7b0163) (ReplayFast.packedGroup 6 0x11618280458a3a2a1a01bca8b006f08b401bca79006f069c01bc829006f17ec01bc86b006f03a401bc179006f00dc022c3e5008b0144022c163008b0c6c022c325008b04b4022c187008b0d9c022c391008b01140c1ca9303070f2c0e24179845a05e653c81798bf605e6323817982f2060e4c28183834e060e37b8183888a060e50d8183812e060e0ca818392b20aea04bc09714fd05e637b81798f9605e64148179830605e60bc82499526092604b8a7e83070ad40c1c581030708b40c1ca79030705840c1c7c1030d05e637b81798f9605e60bc818394fa190a0bcc47702f3060c0bcc3e302f30f640bcc75702f32a1c0bcc3cb02f312c40bc41838492060a0bcc31d02f305e4074424d8662093653c824d815e09360b1848a824329fc090c69702431a7c090c0ef02430484126c6b10e5508e60d382398dee08e63e58239812e08e63c482398ece08e60318a1e834f2a040d3c6f7064d05561268a8a824304840aac155152d069613881a58ec21b82099c0c71511029e13080a6803f08e400fc133003f007c0d2ca7d034b260c0d2c981034b283c0d2c46f034b029c0d2c48f034b254c0d2c6fb034b06940d3c227034d077e0fd81df83f2077e55581df876e29e20d2c219034b0edc53c401f8266007e4a9801f814e007e513801f891e007e248801f8512007e53e801f94fe007e00f81a58ede06963b681a58d76069617581a582da06961a981a58c8206961a181a5815e05061988a78803f2a2c00fc133003f029c00fc48f003f069400fc6fb003f254c00fca27003f077c00fc929003f0d9400fca79003f0afc00fc01f13b104ce11c8133826605065078141930e05064c28141905205060fc814194fe0506053814195160506247814184c205060a084b593060f4a099c953026508e64a98239847212d633780a6869f20a41a7c34f096b29fc25ac7630dbd08e64a98239943608e64c18239930208e653e823989fe08e62b28239814e08e6247823983be08e638c8239892208e60088239879a08e627d823994f208e610c823982321c7a10cc98704331ca410cc23904330bac1c0418184fa0606149877082cb06040b2c21902c9005600a85be82bb00540ae415982b205921b2c36502c912ce2998164892b005424a42f1802a0bc2256c4ed02c912a62938164811f0604047449f802a137223ec01508f90fce1f981648937133c0b241e783ce0592191c01506450b3e1678164892f005439b43a1802a0e82196c0150659049e0c0812685970b2c0b2448d802a1ada0e1c1810387070c0b242218442059222fc01508bd0d060c0834085ff060417f42c383020b0a234c46902c9122e2608164818f005406341d183a20592243c0150d8d121600a86c6890316340b243f9802a0fe223dc0150f2d0a6e14d816488eb1ee40b2446f90220592231c0150ba1104e00a841288af005435b4301802a0c02226c0150d8d10c62cb8164885f18fc0b244218a6e059220dc85f02c9102600a874c867f005419f4405802a121a04dc09b02c9045e08b8164831b00540c643f7802a13ca1fac0150fd10f4e4018164879b00543cb43c58fe605921e0c0150b7d01860c080608773005430643b78b0e0592182c01506090ec62bd8164875b005424243a7899e05921d2c42102c90e8e22b816487370054237438d886205921c5c42f02c90e2600a83f686f300541e6436d878a05921adc55b02c90d462a981648697005439b42ad855a05921a1c0150c1d0cce2b381648663157c0b243298b420592192c5af02c90c6e2cc8164860f16440b242f58b3a0592172c5a902c90b462f68164858b178c0b242938be2059213ec5e902c909c600a84bc84d700543084267802a1b1a129c16504a72a2c129c5a104a71644129c30707e5094600a825182e20e9a124c4f7044908b600a84f2841f0594107c955041f159c36b41c784a61a5a0cdc015033716c40b2413785d6066a05bc165016f0d1c05bc45b016f02dc09bca89026f071c09bc497026f113409bc2fb026f13ac09bc42f026f1bdc14740b7868e02de22d80b7881e02de23c80b78eaa02de3dd80b7889602de1fe80b7889e02de54380b7879602de05b8137930a04de4148580816f005405bc22f016f03a405bc893016f116c05bc0b7026f08ec09bc199026f04dc107c28f041f083c116ca7f045b057c116c62d045b1adc116c0ad0b0104de22d813785f604de37b8137929204de4ac81378cce04da05bc165016f0fac05bc45b016f289c05bc3e3016f2a1c05bc7e5016f224c05bc0e9016f15e405bc19f016f0f6405bc40f016f0d1c05bc44f016f0f2c05bc23b016f066405bc20f016f0bec05bc829016f02dc116c3c50b01083e00a820f82ca083e1be820f94fe083e53e820f841e08b653c822d86da1212107c165041f116c107c0af041f0584107c581041f0bec107c641104d071e22d81c78492071e25781c79002071e1f18a868273093c09cc6f1032904de26b8062825f0594097c07f025f159c133412d835a04da079c765151502f629a80bd80aa00ba058c1bb03f102ae05580b191322a2a055c0bd015702ac058c2b504f902ae37b80ab8af202ae1a380ab825e02ae07980ab825a02ae05880ab815604e60b68139845a04e63e58139868604e624e8139943e1502097c12d025f02ac097c16d025f08b4097c251025f)) (q (ReplayFast.packedGroup 6 0x26e10086de812b01fc04ac333012b0fc4544408b87fe0e8a036c29306850196183806586521dc202dce9b00b73a6402dc39300b72a2c02dc6fd152501463248334807f2a2c01fc05b007f014401fc95d007f2a2401fc953007f00dc01fc03f00cb0ddc032c6f700cb146c032c32700cb0474543405b806200fa020c76b04e100fe545803f8dee00fe01f8041826229fa01fc6f7007f00fc020c065008308e4020c05b008329e4020c04100db29f4036c24314fd010637b8041876a01065498041930e01064148041806e0106020806d80a201b61bb806d856201b653f806d80da022e142808b857e022e4a9808b941a022e4c1808b8dde022e134808b875e022e4ed808b8332022e227808b8762022e1e5808b8812022e0b587c880db261c036ca7f00db2a4c036c82900db0ac4036c23900db09cc036c04100db0144036c37700db0864036ca0d00db01b4045c409011705ac045c3c501170f2c045c3af0117030c045c57901170cbc045c347011725e4270405b8662016e324805b875a016e370805b8ec229fa01fc6f7007f00dc01fc041007f014401fc377007f146c01fca87007f00fc02dca7900b70cc402dc64900b7022c02dca8900b7061c02dc7cf00b7278402dc1d9052900fe01b803f8a3600fe543803f808200fe37b803f876a00fe549803f80a200fe1bb803f87be00fe057803f857e00fe142803f807e016e544805b92aa016e1cb805b8116016e340805b830a016e285805b914e016e02d83ca807f1bdc01fc3b5007f00dc01fc041007f014401fc377007f0f7c01fc2bf007f0a1401fc0af007f148401fc51b007f019401fc239007f09cc01fc1c5007f00fc04ac441012b185c3bb403f94fa00fe543803f952600fe0e2803f83fe00fe255803f87a200fe1ed803f807e02561e58095842a02563408095812a0872032c6f700cb00dc032c0ab00cb0104032c23900cb0144032c37700cb191c032c98500cb146c032c3df00cb1484032c88100cb029c032ca7900cb022c032ca8900cb019404dc1c501371a5c04dc4410137278404dc0ef0137076404dc2b9013726ec04dc5470137026c19c40a78662029e17283b881370d6c04dca7f01370e2404dc36d0349022e199808b8116026e3dd847c80cb0104032c05100cb0ddc032c6f700cb1a7c032c25700cb0714032c521075d0146028806580ca026e4c28a1a80cb0144032c52f00cb0ccc032ca8900cb1bdc032c07f00cb00dc032c98500cb026c032ca7900cb29fc032c065014f0e14053ca8b014f146c053c12b01d501961108065806e01964c2806583c6019654380659516146a028c6f700a329fc028ca8b00a30ed4028c23900a304c4028c24300a32a4c028ca7d00a30144032c24f00cb029c032c065032b261c0cac465032b119c0cac0eb032b1b6c0cac76110dd03ae05580eb8dee03ae1db80eb94f203ae01b80eb8a3603ae54380eb80a603ae09880eb952603ae12180eb94fa03ae11c80eb84e603ae02080eb815e03ae19980eb825e03ae54480eb82da03ae0b080eb832a03ae36f80eb8a4203ae1e280eb8eb603ae08080eb838a03ae34480eb895603ae43d855880cb2a2c032c6f700cb29fc032c13100cb2a4c032c3b500cb0144032c23900cb09cc032c24f00cb090c032ca7d00cb1e2c032c78d00cb0104032c06501d70914075c3b701d729e4075c0af01d70ac4075c1f301d70bec075c16b01d71b5c075c6df01d71acc075c34d01d70e74075c69701d703bc075c38d01d7126c075c3cb01d704d4075c48301d7113c075c8c301d5014653f805195160146121805194fa014611c805184e6014601b80518dee01461da805180ca01461db805194f2014605780518cae014650d8051943e014602881cd9302073615881cd8aca073628081cd93de07363b181cd951207361a781cd9232073636d81cd8dbe073614281cd80fe07360b681cd857e07361e481cd93b6073654381cd839a0a7e2b5829f854e02f2028c051143d019637b806580ca0a7e53e818480cb1bdc032c32700cb019414fc2b5053d019637b8065876e019653c8065815e019620d8065806e01963e5806580ca0aee54582bb850a0aee0f982bb930e0aee53f82bb8a360aee54382bb825e0aee36d82bb8ec221ba15ac2b50577093c15dc0a71525038675580e0856b1bdc15ac7cb056b1e3c53f429f8062286a124c33107e908e637b87ca838b0fac0ff419593b2065620783ae830f0fac0c3c3b7030f24a40c3c311093906163e581858f1229fa0c1ca8903070ccc0c1c95d0d59034606881838d12060e25b818386be060e1c2829e82170d8408540278606009e013834082f327c45104097809600ca028c763059d01164a983b6806f00dc022c6f70f9500de0208037806e01160d38045856a01161278045812e011653f80458f12011611c804594fa01160c2841c80831c04020c00d064d00de15a8037905200de01b804180da01060fc804180820116268804580a20116544804582f2011654380458bf601160a0804482f32a4c0bcca8b02f3224c096c579025b1354096c3470e9501465458051866601460228051950e01460748051906a014619f8578808b0ad4022c037008b01b4022c16d008b1bdc022c3e3008b0fe4022c347008b142436b40378dee00de3238037806e011654480458666011622f80458dae) (q (ReplayFast.packedGroup 6 0x2e622580b9889e02e654580b9882e02e605c80c993ca03264ec80c980c603263ab80c993461ae205cc3c50173127c05cc86f01730afc53c400f92a6003e065800f9292003e4ac800f86ee003e01f800f801a003e1cb800f9512003e53f800f8fee003e549800f8896003e05c800f889e003e20b800f9516003e00780c993b203264f080c98e3603261e280c9868a032654380c98fae03261ed80c98192040e10a810394fa040e3f381038372040e145810382ee040e36a886e801f032c007c953001f0ddc007c00d001f0e5c007ca89001f0fec007c063001f0ff4007c00f02072134543404f809e0d2a075c32501d70c6c075c39101d7213c37740d7868e035e1cb80d79512035e18880d79516035e54380d7912615e2065c03f150102ce05680b3815e02ce0a082708143191c050c36d0a2901ae03580a181a629f2049c2ab08550036006809392a6286a006c093001b035c006c701001b286c006ca8b001b0034050c8990143003c050c0a101672464059c777003502864ec80a193ca02863ea8062801f2524007c959001f0eec007c05b001f207c18f400d887a003650d800d929200364ac800d81260036006800f81ae003e380800f8022003e140800f801e02861dd80a186ae028602d80a1863e028619d80a19346028629089e480b71a2c00d400f8126003e006800f9b5e003e21e800f81ae003e50d800f8022003e09c800f9aee003e4ac800f9292003e1c7800f996a003e604800f94fe003e411800f99ca003e210800f824e003e186800f847a003e6a8800f9442003e53e800f81a6003e161800f85a6003e059800f8682003e181800f8582003e6a0800f8aea003e185800f912a003e235800f8c4a003e34c800f85d2003e17f800f994e003e65e800f99ba003e171800f9a92003e2fa800f8c0a003e11f800f8c56003e189800f8016003e6f8800f8c06003e151800f9e46003e79b800f8de2003e14b800f9526003e140800f9d56003e0d5800f8366003e1cb800f9c4a003e544800f81d6003e69b800f8386003e173800f9d32003e74d800f80b6003e177800f872a003e1cc800f8142003e009800f87c2003e238800f8196003e083800f8206003e007812b87ba0fba075c09301d72a2c075c43d01d70034075c01101d70a04075c0d701d71c04075c64701d707ac075c01b01d70564075c14513b1035e0d6809281570ccc1d04087925a021e54380878e02021e04380ab835a02ae24780ab84ee02ae02c80ab814e019e4968067950e019e49180679232019e53f806786f6019e04d80679512019e00d80678c92019e19b806794f2019e05780678532019e06b806783ca019a053c055014f014c053c6010d41026e1998264812700fc5404091925a0712043c03f150101e6549807988ee01e6158807880e70ccc135403994fe00e61278039807201ce03980878e02021e58b80878df6021e1f580879436021e50f80878382021e4f7808793d6021e54980879232021e1bd80878446021e43b8087895a021e11780878666021e53c80879512021e1ba80878ca6021e2288087886611fa01cc3eb00730ddc01cc95d0073254c01cca890073021c01cc311007306d401cc0390035021e543892c80e729fc039c24500e7093c039c783069900e63bb89188037248c00dc91900371d64001c92d00072a1c001c331000729e4001c33300072a24001c299000724a4001c31100070d6c001c351000701fc001c03f00072464001c9230007069c001c05900072054001c0af00070934001c1c500070f24001c03500071a84001ca8b00071484001c16b000701cc001c0870007176c001c52b00071bbc001c57900070d2c001c157000704a4001c1a100071874001c0930007212c001c6df00070e7c001c37700072084001c9490007078c001c2f900070214001c3ab0007000c00dc0390037006c048c5ff012318ec048c76f01231d74048c49301230dbc1e940878666021e54480878622021e198808794f2021e14c808780fe021e2908087815e021e01a8087810e024653f80918e9202461bb809183c6024617c8091810a02461d58091804a02463f18091850219d2043c331010f29e4043c333010f026c043c011010f006c043c565010f0eac043ca1f010f0244043c087014f0ddc17e4073866201ce53c8073866601ce544807380fe01ce4968073950e01ce0578073879201ce0b58073853201ce4948073862201ce1f58073874e01ce229807385f201ce06e807281370cc404dca790137004404dc565013710f404dca1f0137086404dc82101371b4431d4073925a01ce5438073866201ce53c8073866601ce5448073853201ce0298073825e01ce1aa83b280b319fc02cc05900e719ec039c92300e7073c039c74914fd016633f8059876a016603980598cf601661d38059924601664968059839e016634180598d0e01661f5805992ba01664a480598776016616e8059904201661548059827e0162039c67f00e70ed4039c92d00e7248c039c1cf00e719ec039c68300e71a1c039c3eb00e7026c039c37700e72574039c94900e70eec039c2dd00e72084039c2a900e704fc02cca8700b32a2402cc31100b329f402cc07300b3056402cc07f00b30a6c02cc2f900b312fc02cc78500b3021402cc35d00b31a2402c409b8cfe026e33d809b943e026e1b1809b869a) (ReplayFast.packedGroup 6 0x1d6791807580ea023e12c808f828a023e79b808f8ad2023e1b5808f9526023e4fb808f8526023e04780f385d61022047c03f011f36bc047cd37011f3394047c823011f17f4047c629011f0bfc047c36b011f2524047ca93011f0034047c981011f0e3c047c1bd011f336c047c2e3011f350c047c167011f1e8c047cd51011f17ac047cd77011f0c34047c23d011f261c047c019011f351c047c017011f17dc047c313011f002c047c30f011f08fc047c00f011f329c047c953011f3bf4047c32d011f0cc4047c6d1011f0ab4047ca79011f37c4047c03f011f36bc047cce5011f34dc047c103011f3894047ca89011f05ec047c15f011f03cc047c5fd011f3aac047c0af011f07dc047c2b1011f05ac047c163011f1164047ccb5011f0904047ccbd011f0394047c895011f048c047c235011f13a4047c08f0297052c0a641679526059e149816784aa0cb20a0c1f9028307ec0a0c0ad02832aac0a0c1410685051603a81459526051654580c382be030e0bd80c386ce030e08180c39512030e07480c38b2a0276545809d82be02760bd809d86ce0276149809d800a02760b8809d86920276246809d875a0276074809d8a42027644c809d815a027653c809d950e0276029865480eb027403ac07501870dac061c6d1065901d604e80758d6a01d601f8075950201d61308075852601d60818075951201d60af807582e201d60bd8075849e01d6061807594f201d64f88075865a01d622b80758da201d60568075951601d65138075930e01d64c0807584de01d61ea8075856201d61bd8075837601d60b58075846a01d610a80758de601d62588075845201d603a814586ce051637681458796051616f840281870a4c1d6409d93e20276149809d8fda027639d809d807e0276540809d84c20276081809d82be02760b8809d81860276127809d816e027622b809d875a0276135809d815a02761a9809d94f2027603f809d83fa0276137809d83f20276208809d82c20276266809d89b6027604e814583c605165438145909a05164ef8145868a051651e832e818700fc061c293018717e4061c73d01871fb4061ca8101870034061c36b0187261c061c98101872524061c1450187059c061c26f018700e4061c0c302ef0dac0bbc29302ef05ec0bbc15f02ef09440bbc3ad02ef09ac0bbca7902ef16cc0bbc6d302ef16d40bbc24b02ef0adc0bbc13d0739030e0b680c3807e030e54080c384c2030e14980c384a2030e1d680c384d6030e53c80c38da6030e0b580c382c6030e1ce80c38412030e34b80c38bb2030a0b3c15f02cf05c40b3c0ad08ad05160af814582e205160fb8145815a115a09fc331027f0a4c1a1409f80a6027e04f8386826326140064103805e29fa055c0590d4100be0b8802f82be02aa003c707000f02dc003c48f000f00bc003c00702070984081ca93020727ac1e3402f8d66040a003c131000f1c1c003c0b7000f123c003c02f000f001c3a2402f816e00be20f802f952600be4c8802f92b20f0a003c647000f04e4003c2e5000f29e4003c0ad000f1c1c003c0b7000f123c003c13f000f05f4003c059000f2644003c7dd000f2564003c03f000f2a4c003c007005f0a24017c127005f01cc017ca89005f21bc017c093005f01fc017c6c9005f16ac017c02f028b058c0a2c54f028b05140b3c41902cf1c240b3c8050bf505160c5814583120fb209fc139027f1c641b641318c8e04c609c8131864a04c63838131816e04c62478131865604c6098813f86f604fe4d5813f952604fe190841e82731c1c01e41318e0e04c624787448207123c3a240cb950e032e2078504816f00fc14740a9819602a61f180a9950e02a642680a988b602a601f80a9950202a612780a9905202a61be80a994fa02a609b80a9819602a61f180a9950e02a614780a9815202de08180b78b0202de4c280b78e6602de09380b78e1202de41d80b6824f0c94093c62d024f0dc4093c16706d9040e1f18103950e040e1ec8103879e040e37981038796040e26a8103889e040e1a385788197040c065c45b019700fc065ca810197093c065c829019704ac065c12701972a4c065c37d019729f4065c13701970a3c065c48f019702a4065ca8701970d84065c4af01970d14065c473019713ac065c0cb026329e4098c3f702631604098c6f30263115403b40cb950e032e1b080cb94fa032e41480cb8bf6032e02980cb9512032e38680cb8a92032e19980cb835e032e03980cb819604c602c8131871204c60448131820204c60fa81318b9a04c6113813186f204c63ed83b082570f14095c84d02570eb4095c0730257143453c4127807e049e5408127849e049e414812788b6049e2148127868e049e2168127950e049e1b08127895e049e37781279176049e24a812794f2049e2fd812780a6049e13a8127858e049e54481278896049e06781278666049e379812783361602081c42d020710a442640a982da02a632380a9807e02a654080a9849e02a605483be81af274400640cb8b7a032e24380cb865202aa064c9f101930cb4064c6c90bf102e614986ec807b26143994021807a00860108032801f180c007c631001f22446f7400d9436003606b800d86ee0036006800f8b5a003e4a9800f86ee003e065800f801a003e00780b98da602e653f80b982f202e63fb80b99526))))) (q (q (q (ReplayFast.packedGroup 6 0x98c038ca7900e301c404ac69f012b0e7404ac169012b0254062c24f077d0256175809580aa025653e8095801a02564e180959306025638580958baa02560838095827602562e680958b8a1492038c17700e300dc038ca8100e329f4038c06d00e3214c038c05500e30084038c37300e30a0c038c24f00e3123c038c00d00e317cc038c9c300e3260c038c71700e31cd4038c5d500e3041c038c0fd00e301c404ac5cd012b031404ac35f101d01b653e806d806e01b6540806d8cbe01b6336806d80da02561b98095849e02560068095930202563ec822280db29f4036c66d00db05dc036c03700db2a04036c06d012b093c04ac00d012b260404ac7d9063d01b653e806d8cda01b604d806d951201b6010806d82ee01b601b806d950201b6050806d851a01b616e806d8a3e01b60ef806d85f601b634b806d82b201b63a4806d90c601b609d806d930201b6006806d944e01b6207806d8aca1172010ca7d004302b4010c0af004329e4010c33100430084036c66d00db01b404ac295076d01b653c806d866201b6324806d806e01b6540806d86e601b6141806d8cfa01b6127806d8a2201b6006806d839201b616e8876804305dc010c03700432a04010ca7d004302bc010ca7900430cc4010c649004302b4010c7cf00431a6c010c37300430a0c010c531004314d4010c0550043093c010c48f00430034010ca87004301b4010c9c300430d84010c98300431cd4010c0ff00431734231401f8df6007e022801f94f2007e057801f803e008637d8021806e00865408021849e00860bb802194fe008627f802193de0086034802192a600860068021930200862b28021812a008653e8021827e008602a802193e200864e180219306008628080218cda00860a28021804203b60b480ed85d603b638580ed90a2041a04aca81012b2a4c04ac66f012b11dc04ac28b012b10fc1974021806e008654080219516008600f802194fe0086127802180d2008654980218df600864a98021848a0086022802194f2008627f802193de00860068021930200860bb8021841e00860f680218d2e008634f8021828600860f480219512008603f802180aa008608c802186ae008610f802192fe008618b80218516008653e802183a600860108095889202562218095888e025618a8095950e02560f88095812a03b200fc037003f007c5404177806e05de5408177939e05de0068177849e05de1448177810e0a320b3c14d14f1028601b80a19502028605081678262059e12781678512059e043828c814300dc050ca8101432614050c1310143093c050c28901430a34050c36901431ffc050c48f014302840b3ca7d02cf04940b3ca9302cf0b742e940a18c8e028653f80a18e0e028609c80a185b202864f280a1934a028624080a08267218c099415f9502057e147815f86fa057e2478548829b00fc0a6ca81029b093c0a6c45b029b0e0431a414b800629f20a2c319028b2c642c5413f8df6071a036ca7f00db05ec036c17100db057c036c06d02471b2416540c994fe032614980c8820700fc081cadf051103ce19880f38c92064a03ac17100eb056c03ac17500eb2a4c03ac9eb099101a64f584fe800b00bc002c3f30009011e1988412807b191c01e404393120ec2016c40f03c5001619984868007000c002c03f1501000e545800380060016543800581d2001645a800582be00160cf800580d2001653f80058526001642680058af200164188005907a00160988005800a00b6549802d82e200b6246802d807e00b6323802d925a00b6127802d86fa00b6393802d805a010e3fc80438e7a010e07786b0800701a4001c131000729fc001c2930007057c001c1710007010c001c7010007191c001c48d00070e24001c0c3000701d4001c0ad000729e4001c05300072614001c0470007000c079c12301e71484079c36113b1010e03480438262010e02180f3849e02da021c069008704c4021c26100872a4c002c043000b0014545409d8d4e02763d3873a800b29fc002c293000b01a4002c005013b030c04ec075013b29e404ec09f013b2a1c04ec069013b0274079c00d1309036602a80d98d22036625d84a6813b01a404eca7f013b01d404eca79013b0a4c04ec0c3013b040c04eca89013b001404ec0f3013b224c04ec92d013b261404ec0af013b093c04ec9d9013b109c04ec0d1013b22b4083407585ca04fa021c15f008705ec021ca8b00870d9c021c0f3008729fc021c2930087040c021ca89008705c4021c86f008701d4021c48d00870eb4021c6ef00870274021c07f00872a1c021c0ad008729e4021c52100870e14021c2a500870a74021c05300871c0c021c04301b1048e08181239512048e00281238202048e3448123870a0cf2079c03f1501036654480d9950e036618880bb859a02ee06c80ba8187148c1a54075909a0d22034ca7f00d30e24034c07500d301a4061c03f01872a04061ca7f018727c4061c2930187030c079c36b01e721a403140c380d2030e03a80c381ae0d22034ca7f00d30a4c034c07500d3116c034c03f00d32a04034c24f00d30014034c14100d306ec034c1b900d3030c034ca9300d303cc034c47700d301a436140c394fe030e54580c281e70f64079c3cf01e70854079ca9301e711dc079c26102fd01d603a8a7e811f00fc047c6bb1501) (ReplayFast.packedGroup 6 0x7c038ca8b00e31c04038c27b00e30e2c038ca8900e301b4038c07100f3213403cc18d00f317ec53c407182da01c653f80718dde01c62bc807182ae01c64f28071868a01c60cc8071808e01c653c807182d601c61ce807189ca01c60ec80718d2e01c6084807180e201e65088079822e2082038ca2700e315942ac406d8e02006a032c2eb00cb05b4032c04900cb00dc032c9c300cb273c032c9d100cb260c032ca0f00cb2604032ca1900cb1bbc032c57900cb0414032c15700cb01c4032c70100cb05b4032c18f00cb01b4032c06514f901c65408071816e01c60af807189520572036c69f00db19b43a4406586fa019640480658e02019604780658d62019634f806581de1a5a024c03700932a04024c13100930034024c9870093270c024c9cf00932744024c98300932604024c031009320a4024c04900cb07e4032c25d00cb0bac032c06500db2a4c036ca7f00db0174036ca8900db01b4038ca7d00e3018c038c37d00e3287c038c7f900e31594038c863002101b653f806d8fb201b61ab806d8d3e01b6380806d819201b60ae815e80cb0bac032ca8b00cb1bbc032c8bb00cb29fc032c9eb00cb09b4032c3b1081101265458049801a01264e880498dde01264c1804994fe01260248065917601964f580658f260196136806588ae01961d8804d82261022024ca7f00931f64024c00d009300c4024c9d1009315e4024c6ef0093055c024c9810093273c024c049009b0d5c026c853009b0424026c04d00cb29e4032c64900cb0eb4032c52901150136006804d803e0136018804d939e0136098804d806e0136540804d94fe01363ec804d93020136024804d86ae0136429804d80aa0136549804d80ba0136544804d85020136414804d930e01362fd804d809a019629a806582c2019604b81f680bb0ccc02ec95d00bb01cc02ec19700bb1dd450f404d801a01364e8804d825a17ea024ca9300932a2c024c131009300dc024ca81009329fc024c01f009309e4024c82900930034024c9d100931bbc024c9830093261c024ca7d0093018c024c003009311dc024ca1f00931594024c48900930cbc024c8bf009318bc024c41700930924024c35f009329e4024c4af00930ac43ab4021891e008613080218952019200fc037003f007c010c5e5004300c4006401f94fe007e01b801f9502007e545801f8042007e024801f849e007e006801f81ae007e4c1801f809a007e13e801f803e01762b2805d93d60176244805d87221bba00fc037003f2a0400fc049003f093c00fc00d003f260c00fc04d003f09f400fc7d9003f260400fc0d7003f287c00fc01f00bb0d5c02ec79300c5007e01b801f9502007e024801f849e007e50f801f92ba007e544801f86ee007e006801f9306007e026801f8762007e119801f8fb2007e4e1801f930e007e06b801f803e0176010805d82ee0176050805d90a60176432805d80ba01b6130806d850601b63e7806d8d3e01b653c806d82d201b619b806d90d601b60ea806d85d601b60dc806d879601b6395806d87ce01b6543806d8a7a01b606c806d8fde01b603c806d94861ba202ec27d00bb1e4c549404d806e0136540804d80920136127804d8fb20136006804d930201364e1804d804201360bb804d80ba013650f804d809a01b6247806d850601b6036807180c601c63d4807180e2025604a80998d3e026643280998fda05a204aca8b012b287c04ac00d012b260404ac9c3012b00dc04aca81012b025404cc73d01331fb404cc13d013305a404cc4e901331b8404cc1d7013313e421740958da209aa038c02100e300dc038ca8100e30124038c24f00e30034038c9c300e32604038c7d900e30174038c04d00e3287c038c17700e301b4038c06300e3035c038ca450ddd01b63a0806d90ca17e202ec03700bb2a0402ec04900bb093c02ec00d00bb261c02eca8b00bb008402ec0a100bb159402eca0d00bb27ac02ec67900bb2a4c02ec28300bb0a2c02ec47700bb0edc02ec32f00bb29e402ec43500bb10e402ec0af00bb0ac402ec55900bb21ac02ec2a100bb05ac02ec3bd00bb2a2402eca8700bb1f4c02ec835030501360bb804d806e0136540804d943e01363f5804d8e7601360b4804d8d9601361bd804d90ca013635e804d8cda01360eb804d85ba013610f850280930084024c0a1009300dc024ca8100932a2c024c28d00931624024c48f00930124026c00d009b0264026c987009b260c026c3d3009b1fac0a0404988b6012617d804980da01260108049806e012654080498b1201261468049891e01261b98049800601260bb804981420126545804980ea0126024804d87e601360998696809300dc024ca8100930dcc024c28d0093123c024c45b00931624024ca9300930e9c024c9eb009301c4024c25f00930a24024c04d0093131c024c09500930f1c024c3b1009308c4024c0c50093080c024c0ed009301fc024c33100930ccc024ca7900932a24024c82900930efc024c05d0093041c024c2110093012407ec02b01fb0dfc17940ed806e03b654080ed851a03b616e86d6818b116c062c037018b2a04062c373018b0b740ef409585d602563b5814080e31cac038c6e100e30bac038c33102cd01b622d806d86e601b60bb806d85f61a7a010c17700430284010c03700432a04010c02100db01b4038c85300e3)) (q (ReplayFast.packedGroup 6 0x7cc014c581005305b4038401f9516007e003801f807a007e00f8029864a00a618d80298f2600a60958a7e803f012400fc45b003f00f400fc0ad003f2a2c00fc007003f00dc00fca81003f007c014c1f3005305b4014c063005329e4014c4e5005305ac014c06d00530264014c07900532134014c7e500530a1c014c0e9005315e4014ca8900532314014c8bb00530d1c014c7d1005320f4014c153005300a4015c49900571284015c3590057039c015c64f0057114c015c1b5005709ec015c02b01132674044c619011308ec044c35106f100ae060802b819a00ae01d821080530124014ca8b0053001c014c037005301e4014c84d005315e4014c34700531f94014c7d1005300f4014c0ad0053116c014c1f3005307e4014c2eb0053018c014ca7900531394014c06d0053094c014c28700532a24014c15300531604014c16d005305ac014c08b00531d5c014c03b005300a4015c44f00571c04015c00900570224015ca7d00570344015c159020100a65408029887200a606e8029851e00a62478029805200ae06a8100805300ac014c02905f1022e024808b800e022e426808b850e022e544808b88b6022e257808b88a6022e0da808b817e022e06d808b842a022e22e808b8012022e046808b94fa0226211880c80f300f403cc0ad00f3012403cc45b00f3018c03cca7900f307cc03cc16d00f3160403cca8700f317ec03cc3e300f30d8403cca8900f312bc03cc07100f30d1c23e4071858e01c606780718de601c62598071836a0e2a036ca8b00db001c036c34900db04ac53f4063800e018e01e80638862018e0b88063808e29fa01ec049007b00f4031c00700c700dc031ca8100c701b4031ca7900c70534031c2eb00c7018c038c70100e30a3c038c48f00e3099c038c6c90339018e0448063950e018e5458063800e018e0248063909a018e2bc8063907a018e01e806388b6018e036806394f2018e038806385f6018e0748063918a018e2658063829a018e175806380c601e61a5807980f2022e53f808b93d6048203cc35100f1022601e808980da022653c808980e202260248089829a0226175808980c602261a5808988b602260038089806e02261f1808986c20226029808985f602262578089868a0226045808994fa02261ff80898112023e049808f8d3e023e077808f812a023e047809781ee025e04b80a18f5e0286178809987060266265850c812f29f404bc115012f096c04bc11f012f025c04cc80b0133042404cc5fb0133186404cc3831511025e54580978852025e4468190812b29f404ac66d012b0d1404ac049012b2a2c04ac007012b00dc04aca81012b0a3c04ac4f7012b123c04ac4ef012b17ec04ac115012b096c04ac1a3012b2a2404ac84f012b11b404ac793012b047c04ac383012b279404ac839012b26240a440939502024e38080938cfa024e1478093891e1c32044ca7d01130124044c007011300dc044ca8101131a5c044c7f90113214c044c6f901130a3c044c4f70113123c044c5fb0113096c044ca890113047c044c38301130ccc044c517011303ec044408b8092022e01e808b88b6022e01b808b87c6022e1b0808b895e022e036808b94f2022e038808b85f6022e057808b829a022e102808b8416022e147808b8216022e380808b82661a5a03cc0f70db901c6024807188b61052036c33104cd018e03680638092018e01e806388b6018e5458063800e018e508806386ee018e1a58063818e018e133806380fe018e198806386a2018e1ad80638da6018e53c8063829a018e17580639052018e272806380c601c6265807181d201c6462812080c70124031c03d00c729e4031c14d00c72a24031c45b00c72a1c031c3e300c70c44031c1e300c70a64031c05300c70194031c38500c701bc031406d8daa099a031ca7900c70844031c0a5039500f6545803d800e00f600f803d80da00f61a4803d818e00f6544803d809200f601b803d950200f622d803d930a00f6207803d845a00f61a5803d84ce00f6377803d8af200f6157803d94f200f607a803d80fe00f61ad803d82ae00f6462803d917600f6032803d90d600f6038803d88f200f601e806393ca018e05180638236018e1a28063933a018e109806394fa018e11880638d0a018e344806382e6018e04980638436018e13d806385f2018e0318079841a01e64298079905201e62fd807982c202f2038c0c700e32a24038c22d00e329e4038c7e50bf501b6545806d818e01b6544806d912601b6116806d8bf629e2032ca8900cb1174032c37f05ed018e33980638cd22a5a027c64703dd001e0328007930a001e53f8007806e001e54080079526001e5458007809e001e19280078e5a001e0038063878a018e1d880638dde018e09380638332018e031828e800f0194003c037000f2a04003ca7f000f2614003c04f000f1c9c003c00700db1024513400780ca001e01b80079502001e53f8007930a001e02780078e5a001e19280078636001e54580078aca001e4f8800781d6001e42780078912001e377800794fa001e2e58007800e018e03689e4809f191c027c04f00c704e4031c063144d019641480659526019653f806580ca01c6024807181522a2a032ca9300cb29fc032c04900cb00dc032ca8100cb0efc032c45b00cb07e4032c06500e305b4038c58100e3) (ReplayFast.packedGroup 6 0x86400ac087002b14f400ac01500470ca4011c7c300471a5c011c701004700bc011c0b700471b24011c0db004709ac011c3b100470604011c0f500e900560028015950e005629e8015810e0056226801585f6005634b80158d9200ba004c00500132a1c004c08700132614004c92d0013038c004c0c3009d00160028009810e002600a800988f6002653c800982d6138a002c005001329e4004c2f500130cc42264005800a00260208009812600260438009802a002637d800992520026545800982aa002644c800995120026191800989aa00263ca800980ee002637780098af200264bc8009908600261e0800980fe002607980098012008e011803b87d2015a011c6df00472264011c0bf00470664011c0ab0047022c011c52b0047084c011c8b50d6100260498009810e00260b680098f8602c2002ca8b000b024c002c0f7000b05b4002c03b000b0014004c92300132464004c02300130dec017400580760016039800585a200160418005800a002619980098012015607b805582c601560b0805582da015644c8055802a015602a80a58e02029607380a581d6029612380a58d3e029629580a58b9e029635380a5934202960ed86e680ab024c02ac0b700ab1a0402ac0db00ab0f2c03a403b801200ee194803b808200ee07b803b82c200ee0b6803b812600ee043803b802a00ee544803b862200ee02a803b80fe00ee135803b871200ee1d8803b846600ee063803b87d600ee1e8803b842a00ee2ed803b816a00ee01d80a581ae029605280ad879602b60568a92818f114c063c1b5018f0f2c063c01b018f03ec5494055802a015654480558622015614c80558012015607b805582c601560b0805582da015617c8055841a015638080558bb602aa004c0f70013058c004c161001305b4004c89900130054004c0c700131134004ca89001301fc004c35b00130a64004c31100130be4004c34b00130834004c2c500131c04004c4c5001302ac004c055001314ac004c0f900130fac004c3d100131a7c004c2150013002407ec0d901fb260407ec2b301fb286407ec6ef01fb01e407ec8b9073503e60db845281ef02c407bc09301ef021c23440b1890a02c605780a280832614020c5230083013c020c09300832a2c020c8990083014c020c34b00830104058c75d016300bc058c067017102b653e80ad8f4602b605680b1860e02c609b84a4814b0294058c0b1042103ce03280f3868e10a206cc8990171021e079808781f2021e4c3808781e6021e04980878206021e07b8087810e036207bc521017103ce04980f3802a03ce07e80f387d603ce49480f3924603ce49680f3923203ce1bd80f3950e03ce01780f3813603ce54480f383ba03ce07b80f381e603fe0ff8a7881fb261c07eca8b01fb226405c402f8e0200be00a802f951600be44c802f805e03f616b80b881872a2c061c89901870bac061c4750187031c061ca890187023c05c402f8e0200be065802f81b600be507802f879a00be53c802f84321caa00aca7f002b024c00ac02f002b29f400ac01501871c04061c40f018703d4061ca8901872a4c061c005018705d4061c15b081500561bb8015876e005653c80158126005626c801583ce0052020c9850083013c020c76b018500be0178041881e2a22017c093005f1364017c2fb005f00bc020c3330083024c020c4d900830e9c020c7010083032c020c207008311d4133402f94fe00be01780418126010626c804185f601061d380418e0201060658041800a010606d804182ea01060ad80418ee20106049804189b20106175804188ea010207dc88901f7266c05f404986ee01264918049923201261bd804983ce065a010c021009100e601c804880e301c41f0403f807e0a3a07bc11d009103d601f837c80fb01f402440ef807e0492076c071052d018e031889481d7085c02440e9807e18e2073c7f900910376437804881b7123c02440d9807e0a32008c03f00210186031806081af100402440d583560122068c1470091033e1408048819b098402440cb807e0a3a064c03f051903160d68048815702ac34b406f933a02fa02bca8700af015c037c3d700df0a640374007800e278205fc00713b502f600389e28173001c4ec40a7800e277a02fc05f014d00b60168a88815310340df406d870a01b2051c331025d020e29c80828017018c005c6150015028631482fe8133018c230409780c61fea04ac987012b26140f94093849e0122035c565143d009e031802785de009e0b2802785ce009e03580278582009e2fe8026812322cc05c408f925a032a046c00713b1022e003808b84fe022e4c484a281130bec34f40799306115a038cf23000d01b6233872080c700fc6d74049807e2a02020c3770083079c020c0410db100f64c1800c806f058c01bc04714f100ae018800c805300c4006401f89a6115a003c049000f001c00fc03f003f093c54040078092001e22d8007800e007e014801f94f2007e1988266800f00a4003ca79000f001c00fc01f0057275c015c349086100a6014802b951200ae00f802b812200ae00f802b939200ae4e7802b951600ae11d822480532004014ca8700530d84014c0af00530124014ca8b0053001c014c01f00530fac014c4af0053275c014c57900530d1c014c80100530ccc014c6ef005322ec014c19b0053))) (q (q (ReplayFast.packedGroup 6 0x1ce4001c6070007010c1e340019516000600080038006002615f800994f200260c68a7e80070004001c003001329e4004c18d14fd000e00080039132000e0068003939a000e4c080039126000e54380039102000e2908003803e000e05780038052000e53f8003878a000e03c800380ba000e135800380fe000e051800382da000e0b0800382d6000e00180098df6002627f800992a6002634b8009873a00264f880098a02002609a800983d2002611b8009829e0026338800980f600264278009871a00264688009821a08aa001ca8700072a24001c299000707fc001c31100070f2c001c3d100070854001c40700071a04001c2f90007033c001c0df0021000609880019a6e000600b80019e6e000600f800194fe00062108001814200060068001930e00064c080019306000601c8001868a000600a8001804a000653e80019aa200060018001819a00060698001818200066728001904600063ec8001803200066bb8001871e00066a38001801600060de8001994e00062fa800199b6000604c800185c6000600780019a8600062f58001812e000615180018002002637780098056002602e8009905200260cc80099476002665a80099512002671280098762002610980098492002603c800981da002665e80098012004e53c80138222004e07280139812004e1588013857a004e0318013804e004e030801388d6004e009801d9c3a0076038801d9c320076184801d9c1e0076706801d85b6007600e802381c2008e16a802385c2008a012c00d004b260c012ca7f004b00e4012c9a5004b268c012c981004b1bbc012c079004b11bc012c7d9004b06c4012c337004b0dec012c19f004b1de41114015804a005600a8a7c804b00e4012c00d004b2604012ca7f004b268c012c291004b1bec012c9530489005600a8025804a29e200ac01f002b033400ac039002b0d1400ac015006b2a2c01ac00d006b260401ac987006b29fc01ac131006b02bc01ac2b1006b01a401ac6fb006b13fc01ac953006b159401ac245006b00d41974039802a02fa01ac01f006b109401ac317006b10ec01ac437006b0f2c01ac2a1150d008e6fb8023813e008e1d5802380a6008e03b80238152008e06880238202008e310802381aa153200ac00d002b261c00ac3eb002b24a400ac92d002b00e400aca87002b0054011c023006b01dc01ac49d006b1c0401ac2fb0035009637d8044803f2a4c00fc01f004b27ac53f401f9516007e012801f9526007e00f803591761bba00fc025003f2a4c00fca7f003f007c01ac035007b011c01eca79007b00f4020ca7d0083013c037403d804a00f600f803d806a00f6026803d94fe00f6023803d94f200f6549803d800600f6109803d809e00f6020803d835200f64c4803c809f02bc027c093009f2a4c027ca7f009f24b4027c049009f19d4027ca87009f1bbc027c701009f014c027c01b009f019c027c16d009f28e4027c095014d01060128041803e010601a8041809a010653f8041800601061098041808e010653c8041815e01063778041804a0106020804f8126013e027805583f201564c3808c809f2a4c027c025009f0bac027c607009f28e4027c98301790136549804d923201364cc804d80de013605e804d94fa0136001804d9306084a01ec821078500d6549803594fe00d601e8035801a00d64c08035842600d61b38035800600d617681d0803f29fc00fc16f003f05ec00fc27d003f2a4c00fc09d003f009400fc405003f115c00fc01f006b044c01ac7a9006b0e9401ac73d006b102401ac6ab006b1acc01ac6cd006b287c01ac34d006b024c01ac07d006b1bbc01ac0c5006b230401aca39006b28fc01ac38d006b02f401ac981006b0dec01ac671006b1a7401ac0f10dd1009644c802591260096543802594fe00961e28025911a009644080258a420096549802580e6009602380258166009622b802584d60096544802594f2009603f802581460096188802583fe009614c802580a6009601a802582c200960b5802587a2009616480258202009610a8025817600960408025804a0136203804d85f20136042804d85be0136108804d81220136036804d909e01360268a1e8083261405c403b80762a2a00fca7f003f132400fc175003d00ee047803b8f7600ee23e8a88805f0ddc017c1e70dad008e0358010804329fc010c3b10043115c010c2130043043c1354015800a005600a8021930e003200ac005002b2a2c00ac00d002b260400ac983002b226400ac6ef002b0054010c039004329fc010c0bf00430c8c010c1990043172c010c213004311bc0a54015800a00565458015913200560068015930600561e6801594f2005601180158dde005610c8015802a0086183802188d200863e180218f2600861c8802182d600860b08021952600861e58021804200be27a802f819600be1a2802f8e0200be00d80be802b2a2c00ac899002b001400ac579002b1bbc00ac157002b003400ac983002b099c00ac34b002b0c0400ac351002b04a400ac5e1002b0bec00ac5c3002b0054017c6f5005f0224017c42f029d008e00280238062003200ac68f00b500261f98496800b29fc002c093000b0014004ca87001324b4004ca8b0013002400ac087002b11ec00aca79002b105400ac0d9002b001400aca87002b11ec00aca79002b) (ReplayFast.packedGroup 4 0xf14002c021000b0374002c17b0245000e0008003800a000e00180079516001e41480078bbe001e4498007950e001e003800982da0026051800981ba00261e28a7e800f2a2c003c001000f0014003c5df000f224c003ca87000f261c003c0070013136c004c00300130e2c004ca8900130024005c69f00170764005c00b001b01fc006c331001b00b453c400b852a1b5a002c003000b0004002c093000b0bec002c38b000b2a24002c009000b1a7c002c00500171b5c005c29500172864005c1d9000d001600080058126001617d8005800600161c5800595120016004800582b2001634f800590520016017800580fe00161988005800a002e0058a7e800b29e4002ca89000b2a2c002c001000b0014006c093001b1484006c893001b0404006c06d001b2a1c006c311001b0a64006c065001b0544166400b8002002e05f800b8172002e0ec800b94320ea2004ca8b001320a4004c031001329fc004c0b900132204004c89300130f14004c03700132a1c004c48b01b9000e00080038126000e07480038012000e005800385f6000e34f8002801700042ef400994fe002654580099102002615f8009808e29e2001c0010007007c001c093000703bc001ca7d000719b4001c0c90007036c001ca7f000702e4001c0bf0007283c001c9a50007)) (q (ReplayFast.packedGroup 2 0x1e019800788a6001e02583ca800b0004002c701000b29fc002c0490075000e0018005803e001600080058e020016049800581ea001653e8005800a001e05f80078172001e50780079302001e4c1846e800b2a2c002c001000b1c04002ca7f000b024c002c03f000b036c002c427000b2204002c88d000b) (q (ReplayFast.packedGroup 1 0x1602c8005950e0016002800780be001e53f80078092001e00d80078136001e0b6800785f6001e02880078c92001e544800788ca001e0f080078622) (ReplayFast.packedGroup 0 0x8003803e000e0498003800600161f580059252001649680059232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12200000010000000110022010000000100020001000000000520100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12200000010000000110022010000000100020001000000000520100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12200000010000000110022010000000100020001000000000520100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 58, 96, 113, 128, 160, 169, 173, 184, 188, 220, 249, 253, 256] 0x12200000010000000110022010000000100020001000000000520100002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
