import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a31461845)) (.fork (leaf 0xd619431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x79072)) (.fork (leaf 0x17a2744681d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d80a)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2b44688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcd593242)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5563234)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e638c69873)) (.fork (leaf 0x10d18f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c31823) (leaf 0x12689c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd159b244)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1141df)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb956b236)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c62ac51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd85a9248)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x104139) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e861) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b22844c889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1d239c728e3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4e821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcf597242)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2ec568ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc758730c)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x102a03) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b806)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1101a1) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11518f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd65a5348)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17a2ec4e89b)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb355f2bc)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15a2444688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5702e)) (.fork (leaf 0x1422744681d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43685d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xbc5712e0)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12581a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35469855)) (.fork (leaf 0xde1b435863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22644a889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda19416825)) (.fork (leaf 0x1822844f89d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744888d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d236464889)) (.fork (leaf 0xea1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3945a8a5)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f470881)) (.fork (leaf 0x1b627c4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6565234)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e634c59873)) (.fork (leaf 0x11218f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd5da4246)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22e454889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021e43b839) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb255d2b8)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646a859)) (.fork (leaf 0xf61d439833) (leaf 0x131832))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e23c4580f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x111197) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1181df)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63cc5d8b3)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3946686d)) (.fork (leaf 0x1962ac45883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0xf61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd95ab248)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a452889) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b23544a855)) (.fork (leaf 0xf61b43582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0x105177) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c428831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10315d) (leaf 0x122894)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xda19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x10d1df)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1da1b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10617b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8569236)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb215c2a853)) (.fork (leaf 0x1c629451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x124898)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2ec4f89b)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x19222424809)) (.fork (leaf 0x1be2844f81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x18628c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4d82302)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e42c839) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4561234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1101d9)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121812)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1111d3)) (.fork (leaf 0xf21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x72064)) (.fork (leaf 0x13a2544681d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdb5af24a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744888d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d42a835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da394568a5)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc658523e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb5d64234)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61dc39833) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e638c59873)) (.fork (leaf 0x11018f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x10e1f5)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22c454889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a899)) (.fork (leaf 0xf61d439853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x102145) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd1d9c244)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x116a2b)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1ee3cc5b8b3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da394668ad)) (.fork (leaf 0x19623c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb9d6c236)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238440861)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd8daa248)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c871) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b22e44c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x122814)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc5a8b3)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1540e815)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c460881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x104a07) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb7d68236)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15629451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x124818)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0x1ca19431845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ba36c4e89b)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c64869)) (.fork (leaf 0x18624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4581300)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11a804)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10e1d9)) (.fork (leaf 0xea1cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3446688d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1101ef)) (.fork (leaf 0x19a2444688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10f1d3)) (.fork (leaf 0xf21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbcd722e2)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12589a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ce39471863)) (.fork (leaf 0xee19c2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b235c6a859)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0x12789e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b8a7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758723e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10117b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb6d66234)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xee1cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde19c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd5da4346)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c4e89b)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x1be2844f88f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x1021e43a859) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63dc798e3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd259d338)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e4748b9)) (.fork (leaf 0x117197) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba354668c5)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a85d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbbd702de)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd9dac248)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xe619c31843) (leaf 0x12681c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a452889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x20220438861) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4c821) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d479873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10815d) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da344668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1121df)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b43582d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x85)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb8d6a236)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc2a853)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd7da8248)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10f195) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1be36c4f89b)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f80e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb4d62234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61d439853) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1b235c6a8d3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1161ef)) (.fork (leaf 0x19a2744688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x121892)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x73066)) (.fork (leaf 0x17a2744a81d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3d877) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xbdd742e6)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdbdb024a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147428343458cba291c47e434386c62b8c1b2433f94f212fc0f543359d1a119474743339da614a476a4321843214320c9cee303263b92185c30b14ed0c363af875d02e90b4616889e686171acc58b86b4860b1d6c3ac817483e307c453c42fd8f1a2ccc3c242fb88762b8c21e42f994ea1f2c17642f788aa2ba422b42f58eaa288c3c142f390ea05d2178c75515010bbe2828a8085db29d4488865d0d050bae53c817d0976076216cc3a1073a060216bc39f0a6a0e420f5c1eb14f10b5654089ef168e27aa168c94d129e05d2167c68714e90b0e48f892315190b063458a74857f140415ec345068605ba15dc341067e05ba15ccf051e2907ce0f98d6e856f07cc6b642b583e635aa159c1f31ad10ac60f98d66832f065c64442af832e321a156c19719090aae0cb8c82854f065c640419f833e31ea152c19f18f10a860cf8c76853f067c63a4289833e31ca0dcc1b918b90a1e0dc8c5a84eb06e462c42738372315a133c1b918a909760058c4c84af07845fa425583c22fca127c1e117e108f60f08bee847704145e941db83b62f0a11cc1db178107760ee8bb4840f07745d941bd974a081c0de8b96846f081c5c9423594de186a119ca730bb508c653682ce814729c4051422f89720b9c18a422d8da21b4c546422b94fa201c4c88964844f201c4c8882680f301e40b742259b020ba46c141f39ac600046b241df8f221e4c3ca87970306214442a8a8c83b3079c53c41c980fa01d20e0cbcb179a02360468a7a837331440c48c52833f31bc638817f94f205fc3838a7e8333317c5638c60832f31f40c68c7e820f30f461d8c0f157e3042005c00b186e3092005c225020e07845fb81c317d2077c5ec81db1792067c0cc81b9038207240cb800b1e263c445ac400b80162d9a0cbc19716e907260e48b7e838307045c641b983722e720ccc1991759067e0ec8bba820f07840e1810503b607746058c0d17f62fd45f28be717ba2f545e18bb503e606f40cf8b95172e2e445c28107170507ce5d28ba103e508960f081c3020a30846118c0f182208246038bf517ce2f4c5e58aad179908266088c0f17f22aec5fd4207840e2e040c28b82840f067c5c241f38d3e29da0f0cbeb03162fb20e1c10503be2f5a082c1e103e6070c0de819f174e2ea45d08b95172e2e445c28105170507ce0ee8bb683c3076c5e241df83be07740ec8bb883bf076c5e341dd975e000c5d841db977a061c5df41d98332070c5d54199837206645cd41b9838206e45c541c1839207045be41c9839207647888f0f16ad07660058b648393065c5b941c3833206f45cc4199837206645c441b9838206e45bd41c18382070c7878f0d16a9070e0058b628383065c5b841bd8332067c5c34199837206645bc41b9837206f47868f0b16a506f60058b608373065c5b7419f83322ddc0cf81b91e123c1c5a741b980162d720cfc19716d506660cc819f1e163c245a8419f80162d7a0cccb6d032f29c45b4400b94da2d6a004c0091606002a0cac0091602002a0c9c00915fe002a0c8c00915fa002a0c7c00915e6002a003c00915c2002a002c005153a001a0c6c0051536001a0c5c0051532001a001c005152e001a000c001152a000a0c4c0011526000a0c3c0011522000a0c2c001151e000a0c1ca7314de2a220c0ca7114da2a1a0baca6f14e62a120b7ca6d14e22a0a0b3ca5f0015054e52d800a82a3295c005414f9472002a0a6ca370015052e518800a8293272400541479046001a09fc81f000d04e640e8006826f206c00341358fea000a099c7f3000504c63f88002825f1fb4001412d8fce002a095c715000d04a63848006824f1bbc00141258dd6000a091c647000d04863208006823f18f4003411d8c76001a08dc5f7000d04662fa8006822f17cc00341158be2001a089c5ef000d04462f68006821f17ac003410d8b6a000a085c5b1000504262d78002820f16b400141058b56000a081c0070b520012080c0070b4e001207fc0070b4a001207ec0070b46001207dc0070b42001207bc0070b3e0012078c0030b3a0002072c0030b2e0002071c0030b2a0002070c0030b26000206fc583001103762c0800881b715cc00440d98ade002206ac55d0011034e2aa8008819f0fc400440cd85fa0012060c2fb000902fe17c8004817b0bdc00240b985ea001205bc2f3000902d6177800481670bb400240b185d60012057c2c3000102b615c800081570adc00040a9855a0022053c199000902860cb8004813f0654002409b8326001204cc191000902560c7800481270634002408f83160012045c189000902260c3800480f30544000407782920002039c0b9000901c605b800480df02d4002406d81660012035c0b1000901a6057800480cf02b4002406381560012030c0a90009017e053800480bb01c4000405b80de000202cc06b0001015e034800080ab019c000405380c60012028c0610009013602f800480930174002404780b60012021c0590009010602b800480770154002402f80a60012016c051000900ae0178000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x353a11ec4c51ab908e6159823909a2353211cc4c51ab508de11b82ad03ba319c15042378352324a103c20705560a7c1398c64840f06a464841c1847a12240e08239040e08dc2634403881a29fc201894714f9128e75984c11d690f3e0f083ce857f2a0429e82be82ab06240d5817702a911ee53f853d09451136000847a87e306241fd815d02a90fbe52384ca849709ac0b1844d0495079e0f38a80877306241dc4359931a263c1f883ee86a7061c1a9400980120d62113c005044d15de1c98ae9072901c6036805f0721018603080710721066e0c6846302e607d40b2819a8aeb073c56181d085f70bec53e40bb831602ea284c509150114062808a808a17142c540444f889e29fa1afc35f14f515ce00087f68ae3258c53e456f931629fa2b6c98514fd15ae00288268abf260453f4195832a15f2079c0f314e915763418a748ab71a1453a455983161932051c3a501450b1600082c48aaf000c2fc418f831e24fa21bc43714f915560c4815486bb0d7453d436186c229ea1b1c36314f50d9e1b38a7a86cb0d9453d4553831a1c5a03ac18700e903b60768a7481df03bc53a40f581ea29d2018c185006107b60f68a78887f10fc53e4435886a29f221cc43914f910f621e8a7c88a3114453f445988b229fa22bc45714fd115622a8a7e899f06340cd41918322133a0f4c1e914f1019600180648aa30624379454d92ca29f22a5c96714f914ee4b48a7c8a6f0654529453393de2a02298c9e7150114b64af8a7c8a4727b4540452193d22a02281c5031501147e35c8a768a37061c30145118d7a29da287c6b314ed0bf635d8a7684eb1adc53b424f8f260bf20eec275049e3114623810714ee30946158c1503ba2fe43368bfa849f093c612450787260b641cf839b04060814545450585fe0c040b744fb94fe151c53f817d033d13c653c81ab02ee07621abca750b920d5a277c8f7167a23f2264c49f093a292c26444ed880205ba275c31506320b6c0288180898f131c5d1424f849e30ba199c3331db1139e1998ed6838307045e7448989122f7a270cd0d0f32343a26cc92514ed135648883e311f220ac0ba44d3860623e2268cd4903c2351a266cd1b1a1a2b7c68744cb8cd61eba264c30311ed128e173845883df07bc53c436b8fb629da12ec17914f109564fc89f5151908ee25f81a1094508262e0883e83c31f8453b41c38c5e1aca0dcc36b1501067e261846e833306142db419794fa117c17d4105873e0e6c54540cb9ba60cc46ea400b833213240cb819f03b631b40dc82550476002c08281c303c23134627820904ba2fec5fc8c3d18762f2c5e680cb0cea29d212ecbd317ce09745fd8c3d17ba1a3c53b425d97ea2f8c5f98c09183a3094619423b8476300c12e81071831095612e810704aa307461a800b189d13260d48c96833332a465384c903323262264c1db18d20a941578287835232520edc2870992093c61a81db04aa307a264cc4b049e30bc612424f83b6306c60c820903bb06f45ff41db837a08ec60241bd849e132426581db03ba131c0de44cb83822f42264c48917c1131e53c8ba1009e2e7a262cd55000e355a25bcd8f000a364225acd9d0606367a254ce4507ba391a252c4a514fa3aac4da8ea8894b3aa42568eaa86670ccc76a846d1da50cce53e833289273bd40ca8ef684af3bf40048efe84ab08ec60482570912070c5f2423b84aa124c0e0823a892712245f141a9991606a4646449182e607d40f7448f9a1a0a14687448997b60e945ee4485987630f437086db030511fe41589110b7e20fa182ca8113de27c443a830488fb062c0c0447b85c20bfc1624479812e060223bc46d14f911c62838a8088df0b9c227446d93fe147c540446b8d86060a233c215042e05ba229c68914e91136557824888930684223c16303ea074a125c26b02c6092a222c52304de091a21dca7d09560ffc21b443188c2118c0c0442d882a104c0b74429894e12bc545442787ba0c7a212c84f10b2060a211ca770d6e047435944218a2e0ff4286441f92c229f220dc26d03010fce04380ee87e31b7436f8a8c87df264c4c7898d1322060c36b86d915190fb674689951d1d0fae47f8b2112010fa61228aa904910dfe181849c869f127c575849886431164566845283cf0ce41a740b38a820c82045ca7906fe12fc19f831503ce02cc045818085e721dc17943e78ea61d441f2c82902e90f8e43a83e2826704cc1f1c82911f10f8632b887711f10cce1998a7a87bf1f6c3aa87b487b729fc25c849c87af1f2c3d843d5959607b21e7c65114921ed21e6ccc519b509c668682711a1d0f0e20383c18972125a1b9c3f706e50efe20384bb092d04ce0978133107d0ef6261831a87731bdc37943b7892e2bdc24d43b19d7a064475f43af9c2e0e8c70c43ab9d1a3a3c4cd899d03050ea619c8504874f0ce428343a58c6229da1cccdf11c050e2e728818f1ca50dee76f837a87132bbc284438587fa140a1c0c65d148e1ed21bfc4bf0631064e0c98ee886f7064c7734343868629ea1bcc98f131a2a321baca1d142a2a321b9c5170a150dae2858adb0a010da64c38a7e86af29d43e586510d090b36166835686b71e4c3c64359948628743ef8a6086af203c53e435589720c6a1a9c64f0c050d3e28b850484632b8c53e880f04610d3625f831a8693147410c8506868f)) (q (ReplayFast.packedGroup 6 0x1aee68687a31a1d1ae66fd82079c1638720dec6290f05041e0de8107040d1ade00182d88d6b0ae401c81c08d6736cc6e3404381e603bc030804303011ac674689ab1d1d1abe079804301dd1ab653d808307420d0a355ccbf03fa33021d9ce1707663862354c1810a5200dc31a46a39cde3a02350c7a503051a7e6728cec8d3b05a4121469b9a1a1e94687469982d210f2094c78902521e0a34aca7f1cfa0cd42d88e851d2a197a347cd71059a35ca1e4ce39079238ea33fc5a90bae16ac71885ad056a19fa343c7910d0d1a2e58488448d131e4c31b413b987a30ec09d814103011a1e3cb8a8c8d0b383c71046838972128233fc5b11cca197c33ace730ce73a1474a465f8b7212a40c98585050e0dec15746558f2a060a327cced1a0119363ca87888c9729d42e288410c86046c58584528b77182428d41998b76066208cc83f0232211a324c5c50d86114a323c4ab069d191628e85028a5717244d9883e88ef14ac23b4643823604642ad464194ea1b0430882ce8c7f29f42ff86128c7b1f0c2e087ba8c770a740f746398a7a152429846378e061e2a0a5c14b151911b628b846c8c6b073c56281d48c6729ec165839d06cd050e0a28143151518c65408541069118ae3d78b290f69188e2df81988c3b0a4c3da461b834a05ba30cc3a50a1d108e2118275023617fa2e0c71b0e3205d21fdc5c103310fe61fd83f902dd0fce01a83f28c2f056c30ac1790aa9048e3358a750f8a1b043088911059d047e08f81230a3d0ee638c83b886b71c0c1ad461394fa14ec2a588070dfa060a09fc54b027e107a307c907121e0de2306c943128a05d2305c7ff0ae5181e31287950c071e3459387888c0307fc10182d88bff26444c981828bfb100c1fa840714fa27f429045fb83c21ed21eaca7907aa07aa236c46d0a4113b61ff84ec87e729d414883f28547288c53f429d853a0a8c545437386e62a022fcc16503a517de1a185eb03a517d6540851d043a11c22f9ca7b0a3a01fc1af434986922a022f8c221043e05ba2f7c2c9058917b63ec87bd0f6917ae0fa81f905b117a60d187ae85370a6c3da417782ee1552207c411081e05ba0e5c1cb15a207322f3c1d50a5307d40fc818086430c8453f446d88da14a453e45e385260f7a2efc29102b607322eec6630a350f261e48a7a8bb7021c53d45d99292252c0ba45d79c42388c1d78e0b1bea37ea2eac283048117467368e828b9f39b473f42b39cc238f415945cb9c3638aa2e3cdf91c19170e6fc8e088b7b375c6f5458b9b5e370a262cdaf1b9112d626284b48b03344c693457f9a2634b22bec2a719f913466748cfc896f33a468142898512336a0d4c1a9196d0ac664e8cb6853f06a46584239993a32c2112c22509a23762112c225096e3712112c22504720a7c1588d78844b08946d842398af608e42c08d3e8af715e42bf8d288af3131c2be8d14898f0a9c2bd8cfe854f0a9c2bc8cea854f0a242638cdc8513099c1538cc684cf06a41448cb28393061c00982bb039106a613381a9193d15a649985e88a9f28bc43e44a5949e26ea249ca4f0dd10ec652785e28553293450940c985520322052c54f01490b4e2b482d2837b06f42c54207837a30ac10384a51885099e0de8267092630b2199c3b10665160e2c183328b0f0ec42c345b98b06161a2dbce8b1d3516d67448e9a8b673a2c74c45b19d123a622d7ce671cf116b67338e768b5738d415b45a99c2a389a2d3ce131c4d169670a8e248b47384c71245a19be238122cfcdcf1bc516766e88de28b3737446f24599855a36ea0f9cd3303e5165e69a81f28b2b342c68f45939a12347a2c8cd0b1a41163e6718cf48017002c669458d801633422c5cc2b04cd06f62c581bd1801162e5fe8c1684af3bb412b42af9dd6095a152ceed1de10a1e7758ef083b7076c65d423783b632e2005c1db001632f20eec2371941076e2c58287055e0a940ee81db18d5162e11b8ca48b1308dc65142579dde095a0c9cee103250cce76883328b0f3b3c19944e79d9a139a2c2cecb09cd0ec675383b08b073a941d844899d461222254cea10911103674f840c856f390c15b42b59c820ad21c5ce3f071612a4725438b8716395a268cdc1096f08946d642ad9afe0ab2155cd7d05550a866bd82a0896b35dc14f4225856212d425b8d75044a361225bc4b71b2512d625a8da083e735140f942739a8609ca11ecd410479131669e82388563160415884c51a7613446a544c5898a35622c0cd250aff34442beccfb0af7339c2bcccd9098f330c153ccaf051306a464d42679882081a0d4c4a503520a9c1448c63187e099a0d4c1a9191d1296614849397fa304a0e0cb9103810ae65c781c084af0ae412b84931df5095e12b8f0285730ae425284931df1129612b8f0087630ec475d84a51d610ec61d88ec48913122475c84a51d5d12261d88ec2881b103475b84a51d5910361d88ec0856f0adc2548e4e856f0e2c72d42b5856a12a472642b587163962159c2b309523922159c38b1ca90ab615682b3044a3632159c4b71b350ab625a8da885570aac15682251b150ab625b8d98855712d46d342a185420aac1128d88855712dc6cb42a1896a369214fc29f054208946c342a1896e365214fc4b51b4507ce0f9829f09a2354a14fc4c51ac109ce15b827309a23542139c4c51abd08f615a823d09a2) (q (ReplayFast.packedGroup 6 0x1f743a789f3054629e20afc15d02be15c23eec7a5010e29ea3eac02d09ae13dc3e9ca7b06ce2aac1b0409589f2135c27b84f3149600b43c889d501291efe05b8329030102560c482f314f613bc1ee87bf1556244c1b088f906061e944fe8a7d05960bec31587c303c21ec453c871d097e1ea404a81808f7f29ec043836285f729f40d284ab02ba0bec2aa8093030200dc0e8852914f11e4601681891496135c27b80e10f22274c53d882b09aa23e453a8913010e0d8a1ebc5c107ad1e460168a4b09ca13e427b84f30eaa1efa072c0e501c21e423dfc1a502b615540bf87bf10de277c3e4856d05d20e4453b83a514f205543e6c7db0f051f260bc8a788f7f15544f982a314f11eae48988f8891b123453e47a994f2011425f831900a60cfa3d3c6df000606023c8c7c30b821ec2246c571164614ea243c755144627ca016c02d14f50ed60bc844e85db000c0c1402d805a12fc53c4297902a15ca106c4b3020904f653a813d051a03b2016c2ed005a292c2b0856309ae13cc27c848d092a08320acc7c302c20a5a04ac09502b215540478244812b1d3c1da8555012a121c315866b14ed08363d4820d0e9e1f141c087db14ed08363c88a75006e08343b587a714ed1e463c882d9076a15523d4c7a502b629d412182930cba0f7c53b47a78cd60f7a3d2c15b0f430a44121479f8cba1e7648888f88c1720a43054211865a2a2a106c20d04220412246c1a509390a5e14b824285db00b42b0856309ae13cc27c848d05d9121e0f081ee8777244c1af43b582da29e2176c3b5095a12ac253815b0aaa05fc0ad81050516090c126826905da29fc0bc8a78876b1e442aa82d902da29e2151c17905450bb653e89fd0e9e000c4a0863f14461bbc53b402d949615842b184d709e613e4176848d090e129c1dd858d14f20ed43cf808702b60a4c53a81d50f8a00b4124879d03d51e7e3c8855502da0b623cec0a902090eee1dd865d07be29da1ddc08714e90ed60fb852907760ed4214477f87be29da3b8c42709de1d763358a7685db13cc27c875d14960bb42c681a50ee50bb60c48771011a021c53a82ed0cba17242e687b114f2068c3bf475d8eba0b623cbca750b920be23c8c15705b11e164a08a2113e51dce14987728eff07e42ba477d8f6a07840f847778cd629da3b9c15b008d1dc63af89e5010e29d432e84d48ed71f0c3e481ce8ec30e040f081ea8ebb06940ab855502da29e2336c66d14ed1d6e5118530842732fc660820b04260602235c6c108d50bf653b827516220bf204cc2430132091a3acc0cd03010e16540851707091d06037806904810b465408a2305a117d65408741082a17d4216474195021474284850b04360aea2fac2bb0be91afe0838c2486bb29ec1ae8aed06bd1ad653d83390cff14741af465f92260f7448044a394f205cc0fa81ec87930f2425186be879329f42518e870b6e1c3c32f42b989460f2435a8de11bde376c33f41dd857232b453c8c990d56077465a8cc88d2b128c34a45ab8946197a2c1c4a30b0516261e485aa85671ad41e482b2881b128c206438b87920e2a2bcc2b90b1112d634784b485431a3c15041c1857207042bc8d2c85571a3c15545998d1e166211bc2b9046d1cfe15c81dc8353070415c81a883b70ae40ed457d857207042be44c785720704263422583820ae434782251bd50a7e0e082b9053d15ee15c81c10af51cde0e082b90af2349a144c2b903820a22133c2b90382099a083c2b90382041a153c2b903820a9c681458f8016163a2dcc4a30b710cce25183328b0f128c2c3448989461222254c4a3095116be35a85ae8b5b1ad42d642b587920ad215bc3c91c6e0ada39ac6b51cc51cce35a8e648e63246c29b42cd859a29ea397c17b0aa91cb653e818108620b2c21c4047839a011c0e9472b87ba2494173838c81eb03d454f80f28e5302e40c04727897e06b424b47199a1a0a0c687471795021d5451285308d9330f43648c3a8e2b29ec6fb83af0d711c4e3aa83df0fb62ca43d74711928217fc2a5470f9d2a3a5c1f68e7d1d011c3674686df1d1d1c2e0be81ee8d3b149c34e47099b7e3784383cdc70df736ac6d946f79bba36ac2c546f589463a1c35e85b70b0e12a4379c1930b0a0dec37446f18f0a2cac3c141bd8fb61d4c0de46ef8f2a18943c346ed932a11d453f46eb87ba0c522c6c7cb010e29d2005c2b90b1a002c3558caa801708dc00546b59cba100c72f42b998be05ac63041c183821ad453a85cd05711a3e3478a7a879338ec71c83c9123a29d2374cef304ad199633286290a351b9653f82e70dc712e422746e1806a12ac01fc169039900ce4f089df0abd00c601f80330061067e0cf8a7e86e72a0429e83728dbf26ac4d481828dbb0f141e38a8a8bf307d42fc46db94ee19943148510877b0b9c1de46338d5a18cc0c046d9874a18bc1c846c787ba24941cb46698cca19a40ba46c58a3e0444287445794ea1b0c2e284571616156a326c6250c99192636286c71519115e3248a7483cb29dc36086250a3d078e0f281e308ad12b64da84ad14f904de4208137107d1b3617182c485ef10c417b46cb8d9a1b2c54644998956126236bc0a1030119fe6f68e011c1e19fa369ca230d111a2e34588468da30c9c0c046bf9d0e16dc32f86bd9d2a3a5c19a8e7b1d011a76043869c88c729fc0b9846305ed) (ReplayFast.packedGroup 6 0x29fc0be87e885db291c176426f84de09a4545480f9ba610946ea480d840a14c2405c4770a2e14ca404cd39052634da0edc1db195a32d2402cde91bce0cf453d40779d1a01dc747480388ee0d8a36ac6cf0daa060a400c21508161cba3fec0870522090c3fdcad904811fe631786c48d07244c3c880b906bd191654082bb0c89199e20386828ae329f42b88b390a95198e331866702e907ee0fd81f715151fde0c0841b010a1f9e034806f0fc202ea3ddca7f033e130c1738af508a11dee64c82b11992332c3558cab0471157e516853d0abd1de63ed86510a3d1cce32887ba84031dec53b87030ef20802347c0870485081619e8a7a840311ac28840c78402081416c40a590de249447b40a381460294063463b9a1a09fc687436794f60d9455783668a4b14940ca45959502146428445918b2a16446868d0f1a0a2b7c67c45af94fa27f420f4151867a13ba090c55b024215720a5c1510295083625e820c8b5b29e41cf839b0bd618ea15bc2b70b5d0a8615b85ac847b08f41504237846e33320edc1db199d16be39985ae87171ccc73a42ad8716386c71742ab85561a3c1568dbc8f530aac6dc4735855636da1c5c38b0e690ad671982b481171ea4045471181f61f9a366c0150d9905b659a816c82b314140b784ed02b118863888a7c8c2f067430b41c9801a0722302c477142101de241807687ff0ffc19b82c9089917763a686210c0a1772118c23114f508d60468234856315e415847f5944a148a3f9c409081605ba3f8c74f0a411fbe2e288448fdb101c53f47eb9c620ad23f3c7e714f91b3620786cc8fcf17fc37e85708aa31be42a8456d94fe2644409856c8b1316242d6432f87da29fa195c32b065e2a2a3f2c26705120f343558caa809f013c53c47e180be018c12347dd9c3a1f5639a8e2d0715172e3e585ca8fa32684747406f80da01cc123406980d201bc12347c98ea61d440ba470f8042007c09d8a750d9229da374ca7d1cd239bc74385b70b72064c374837b0b0a1c3c254479d8fb629da2e5c7b316621ec2197cdd3065e3752195cdd50656374a159c5cb05651e1e19c8a7a8ee70ce453d47478f3e0f9641583e48a132a042818af10a1119d63eb87c10f6919863d78b190f6d108632b86090e8e108207ac0f514e9196605f81808493090c03582488c2b33e42708d011a2d0936043824c8bdf1e1c588878a860f1ccc33a40919ba637540658307064e060416c80910aed177e74a84a88923124453c45db8cc21e720ebc03703f2075a279c901163623da266ca7d13fa14ea20dc26b0835119628e850c88a721b44388174884321c4316851a85db19ac15142e99a3a133467c8d0085870ce42a08420854721bc49284ee83130c6c572831882b30b8419b85ee82a71aec34d8182829b29d448885c90ab50256024805101d901de232848114fe06044cd82ec80671ccc739402d82b6114c16184f309ae292c0a68755012a13e40ac82c3029a02540168a4b09ae13cc27284f909ee01dc53d82a30eaa06942aa825d03120bcc3e48a7f02fe20ac43789d311f60f741cb82e90066054c53b89210bda176c1bc42a3810e1e920acca7d0bbe0a8c0ac8a7a85471ec42e0871d14f21f7415185548bbf0694255843d0902120c0c080370bbd163625f81d882b316340ac45db8f8e26c429b42fb874a057a03bc2c300ee13dc27284d7005a05343aa84f905f627f42ed87a485f7292c27783dd13e6121c53f8a2505ce0e5a03bc4e509e613e403b861509f2139427984d7029a01dc53e87e1095610dc21e80bd05f629ea03bc0770cb22504372465982c229f230ac9410fce29fa229c2c309ee135c525802d029a09741f142c38cd629da12ec5db0f2105b61f188f910560c320b3c08714f5053604a802d1496135c27984e509f213dc3aa814d14fa05840a68a750cba06940b383df14ed059e2aa8a7d0f8a1f443e58249011e12ac21e8773090206020a6ca75122229d43f58a7502b618540d2855502da06243e287c10fa21f3c121808d029a09740b38a7f05e626444c982c308d629da161ca750b7e1964229414d8cba06942aa817f03121ebc53c815505461e2c4f9814d05e60b0c08688fa8c2b19740d2818913a627dc4fe8911068a1fac3e087d1048602343ea8923123e0de43f28a7e85870f740aa86150f0629fc1d2898d05860e4a0b3c65d068a062412e816714fe0de448f87d48fd719741ef8a768fd329fc25d844e8eff11cc4ca8a7e82db056c3f44095949613cc27c80950fd6025427984e509f21dfc3f684f909ca13cc26b80950efe1f840d284ab0aaa29e412e816d14fe250421e8437017a0604294803703a11fb653e89410fce29fa3f5c15b0fd329d40d289e10fd229f43cf830314f212fc255849c8fd306944a087e514fd1f9e0d287e584ba15523f1ca7b05961f4a3f0c9e313ba292c26b84f309f2062453c861514fe25343ee81750b8219c43d885db02b11f7653c81ab0aaa05fc0aa81bd14ed18560d586148f23244c1b140e58ce203923bfc07702c229f44a086e48a5b05ac2964095812a19ac53b4095812a29d43c8802d1496135c27284f909ee056c0c482f30eaa1dfc14987c50486023426a851b074a18b40af47d582be0e9428d84d482bf0e4c5728390812b02543ea87dd059a057a3eec09503121e441798a4b09ae13cc27c81a50aaa)))) (q (q (ReplayFast.packedGroup 6 0x12d205dc085017524be3e787c106f11e4e3c98e8c925b3a5476488a89187345c2bf423d82d6090a0e0c1c10479220644085bd0c76230a3fbc24b0a3a1fda495c10b02e924a62d18e0f0b123884491c7eb123f39ec53f8a7d1cd20fb445146738b6219ca48ec3cd096d246e0198e6f1d0a3a0474a8e91123312a41bd4207840e0ad20e8c1d3153e074229bc7c70a6d07760ee88988ef71dec44c489d9bba2272473c6510fb6239a481cdb31205245e2708d168d7329e465686ab04490f267108dc70fd6376c15b86b907910c2e1cb86d907ba0c2a273c073071d0dee199840d0326139c152837b04ad10fe0b5854a887329f421f8ac50871157630386890305120e0c6881a8903157425a447d9d1a3a3c1d58483090211f248ac0050da918d631a81d502d6107a486c4851101242e6078a75193229dc61286c90fc922ae03080ba82ef06740bb46b9913a1ae43ea47459d0a1bd42db8e6f1cd60fb4455405780ae03ba265c7db099516061c58e848abb232c2c045518e8a154208bc1170ab9242629782ee920b29e465686ab098d236664c8a79195a1aac46c49039b8e23723bec2930ef9051661e81451875223e44782711a2d240627c84d704850ae60f98599057123ce13f84ce91e300dc0ea48ed9a5e09ca474ce8d0efe3a3a473c7430f8a1ed2471ccc911310ea628e83a88d9b0af4366816e91bb376c44e48db8102090246cc2390799235e10d821d02dd2356031807302bd234e01c883e914337ec705479391423a3a2a9c70313261bf43c9855291a31fac45148cf848a2b0c12348cd879a33ba465c3cd09a111e616c8478918f064c3ea82a51cde095c740837b1d22103427348c589ce0dea461c7191035230670588bf9bb622746fd43279ba60c9c6ea46f78dee22722cec85d000a054a15cce071a0a1a7c69782730e6a340468b859d1b9634ac6ef823d051636cc2d08dc70571223e677888e915b00cc76488ac917708f46778d2b111f33e430a8d01111d22e670587dc88f30e5c1c982db08f122d6695823c91670f346778d008eb30e5c03387589163303c53a8a77184a1b242be48ad9d0a22ae74a88a989521bca453c52f0a2611c22bdc57b0969228e2d880330ce719cc2d548a18902120c0c0489f8b8a210236fce8d0dbe3a3a2a8c7050aa105de10f8176889b11340b748858a26091a440cdab044915562c585bc876705842aa4117822e0b3a1d6c3b30302385c1d68e188def36fc6da8dc70ded188653e80fb01fe1bf4310480182b6200242ecd0d0506343a40fc99713322a32226c2bd0899207653f8e7b1d0220722c2c58506f51a5614987b08a2b221428a43c9910a0e2c1e48695103d1f96440885d0fc91ba644286e8900b22141e446f5910a1bd215cc805110a0ae22d5c8850b5516f640285bc8383217444081c08b4320142d04399900a0e620d4c85d035115f642e88810af9131e42e8881098d0a7e42e829e8af72174440857a8e6f2174440873685132174440828884cf2174133410790ba041a1e6c88107990a9e440885d054d163e440858e801722040058ce319ed064e442819286f722141bd489d900a37b244dc88119c122664408cde851720146f741f7851607dc0e948978ca211ac34646558f26195244ac15d0aa90896440880510ba36fc11246f3910a161c379489384e233e236fc77f03161b7a448ca810372086c15e488f9a323394268480d86722032446c08714f5222e2a38810911309ec54541998ba606622bfc57f04791fc654089fd0fe1221e1ee8925071d10be2918b4b101910ae215842f06bd0286050809b03a920860b48820910b221453f8edb145a3b72442cedb0a923b72441cd0705d118060f087b4818f1804063810488db145c540847708da2d3429142c1859e2c1c1604283850609fc0c0417782ba05da440ccd50eae335a427cdd3109e375243fc0331d0921f654083fd150215040f3461b834e186a435c581096921a632d8911105623ea433c5c30565123653e8991091921961ca8ab7072d188e181862290c712b424d457382ea114c2b9486182c2055242fc85d14ee309436482668d7f1afc42ecbf90cda2fea1d3c541074d1d3639a8dca8d3329f425586988693150419c851d05de2bec1a4474b8e961d340ba485b87fa165242cc5bf1056244442248558c5e22f213ac14304e9214653f840f05ce0ed2424c16b02d2107a41dc039108920e611e8d171a550cde19b816e8f371e6c2a9438d871a2bb41c748098e2a1f521f8c15d086d05ee0bd83f0847b202411e44b5901212d2139c80904e5165e404859683e720240f94225901208921c8c547012e0e4228ace7b14fe0e2c74283c90b6e39bc2d58e6b07da3a52049ca7f05ce11ec049844e832b14540ca465987ba1b1c033865887cf101c24e413f90560f9a095c571027e04ac0c1483787ea20d6255849c84bf098c12f81d880bb05f422d405980b201741c648318e0a05fc3f48a7880cf0e5c033838c905f23ec5a388fe904f12fc1db48259b9a1c22411ca81148e21bc298469f9a360ba4270869e9043149c121477f8efe1bb40c0481f9cd239ba3d3c6ed0f4d20767488e9307da39ac2e740779d1a3a3c4ce80769037374c6ea80cb0da1199e3338ad307851e9e3bf87a68dc729fc37184b91033024c22c48178972116a371c6e314fd121e52384869023) (ReplayFast.packedGroup 6 0x254c26685af0df21bfc24e8635094e10a4488890f120e183c53a83750fbe249c004828f0f6a25b44e487630f1616b40c0463591f220fc17985bf021229d449886348b5b05c42d6478590de1e1231ac8d30c691bbe256849c899b1334256849c864329f44fe874f0fd20c84408817f0dde0f7c3ed87a70f161d8c2b847bf8e9e1f143b047bd8f7a1f5c3da407194ee19ac15186c700e2057c27783a513be29e40d08529097e1bc43ed89828de307b40bf83d50c3b1f6c378428594f613dc2728afb14960a140438a750c3a0b3405582c906a2107c53b461d802e004400a8afb0899107e488865d0d8e13bc47d886913c227944e982f314f2068425f837f095a107c09284ca883718ac30e8446850b13dc26b84e509f215842b18afb1496106c53d80ab015a0b1c1428a768837005c008801508990a163aa866b0546233c46a82851232106a142c66b119e178c3ed8099030229e40d08529008a12fc19f834d0dd607b4054832d0f7e13bc0bf8a8b13be0a1248cca79034212fc2bf484d931a268453f84b908b108be53f86e3097208bc0c080410ee11f9e148841b0fce058c1f4481d94fa05a421d41df9cf639c4740881d1d2e2462036c84d1096077a02fc06d00be0e4a34fcced1a0e1a7a035c07300d60d8248bc4ab02d214a40d081d08e2312ac2fc440985ce019a153c6bf0af232d44718cef054e245c0e042e594fe0b9420487108de712a4379464994ee192430049c983f200dc31a4285850a1e2a44bc4a7093503f607e85c5112d207e40f8e8c8f4301ec3d049c7859614a24e2ca7d07ea10c434c49a389da268a4e1c3f50976127a379c5870de61614525828693830c5c575831c83230cb40c849bf801a0aec03f80748eb72a043aa875a90472a045108822912708141ce87d28dc30b643e945a185221b822bfc1f9008a0f521e6ce7d0b4229fa0e0c6bf0af232d44718239079a223c67284c70382224c2bf49bd8eae18aa35dc86b096a1aec4ddc63b11092136343884d03bd215e21882dd08b1214e42988568f4305a43d0432391120c8c10846d186621b422eac0810ba926de4a08a7e8e671f6c3aa8732936b086467c49ab8732168a4d2c8d70c89252e3ed894a84df106c194826e84233434687848f10ba09ec194821092971d4c315432791ba252c19380cb10ba21aa3f3c41b0fce0602430c5471349085610a8860934b0b9c02e49a382de119c43047338f961cca3faca810eaa1fd24cfc1a1106d08264158208933b11d44b0409b813609024cdc02d0a0920d61d281c88503068441a4203924a19ac27741ad835a080a13ec28104fa060230bc21b0c2d266635588e2812729fc29e8092932f3a74254485790ae2a323e8c7d11d19263e025818893170f9429540b7816202dc18d47e781021f9a4c4c5391515261e53f853d0dc90af61ee84bf14fe0af41174985852207141214983809e143a3d8c21b043a14123a5c53f00b9165e3e1874b0f610af653f804b008a14f417385970126109c15e8658930302c405b842683871f6c0e1497f94fe14f42cb497b897e1c9c10184969237381c38a85d70faa0ad448d4203835605ba0ffc1ff040606024bbc523169a148248ac7b1163a1eda484c7c50cba1ec22b7cd1704e508fe26886bf11b108a611f822905dd144e289890886d315bc5938368899f28ac48a427784ee133a4baca750b8a1b0c2ad49738c5e1e224b8c06f030119363ed864c92df006c4b5c019003a1aa24b4cddf051522c66078a7514ee309445886c912cf21ac27084b492cb12d42be84e110d51566312855892c70ff432349619036062c407403f852200fa220c4ab02d2149c220495f82a6000c42e42578c4a1e320c9c19304ad120e3f58dab090525663ab874f0a01255e314850e92a726b44c6853a92a31ea46e5493d806e15d2241ce210e6a24f470742998906203a0cac2990329253e58a878c91230a84448494d895a11fa400c1a5100102ce28e833901651a5634a8242929736d46d5889a9293222c494477582ea183437c841e855f1d0c32a8774850f0a1c1574891856a247a1a3c339068d0afe29e8891057d05160a28cf909a1185630a88b48dab30f436a8c3a928f2be428143079cd20c1a49fc107047124f66e5893b9bbe222a49cc51d010e091a0a1cc3d028630ea49bce711d023a5c25483330326095c462840d1d223a4c19a8e690b9d24d66d5889a92670ce4082839291532504243488f99ca33b425b888e914f3844710420f997e083c660489b898a22746df858a86f73a441bd44b599ca131c4358893096922266868d0f091e2222428ce8d0f4e3a3a2d0c38b0dd23a1419a8e950b6e22a22cbc013001e2142155c597055507ce0f982aa8b33165c2cc42a583e616620c9c19305490a1e0c9828685170a2c2d0489985163802445c28b1bfd08de11b889a83b7076c44d42739a6209ca3bccccb113115262a48a2d14fd196649286588c47196c311472f914e2a021d4c3a915011c464458a7e885f10bc540434986922a021d3c3a7150118063bc8a76880b03fc3884177880a05da2a8c9450aa10b061608a74887f19b430043b98ea2251438283b88467013c119417b82f610fc39749158e0a1f32442cc3d1876245409d4145843230f461d8145028609bc442481f903e3a3a3e6c62f0f9924c614987b08e6f1e4c74a44b58e6e)) (q (ReplayFast.packedGroup 6 0x13942b0856315f60f74493892101a2001c3ec87b50f8204b453a80590f120e94312815f1266141c3d3819105b1052e47d89110d0629d4294810d927a0602068ca8d06f2269c23d40c789ae13e4121824900fe266a058c66b0bc50286148868e80db0c0c24e4043808629e202aca7f08121132021c14b01420b3400084f709ae139427c85610ac62bec525804300da034405889e110ea21dc53d8a770cd60154181848b11f6244c1ef82930f8604343ed866b0e9e068406381cf006e106c16c410d86c601f4041899a80ab29dc0e48a7b097e068424e8a770cd612ac25384ad14fa16bc0b586f902ea0f940c288fb021a08bc0aa815f00aa1e420e4c66b07bd02c60218a4b016229da02cc4bf034213dc27284f90ac2158c1058acb051e057c1d080c7005a07b42828311062601640e4428f813a025c4cd420b923212fc0d0820b08f20b64189815f09e20274282405580aa05ba086ca770cd612fc0d0874f0fb6132c038849d14fa133425685af0df21d8c0ba878b021604240bf884308461b92068c9df0086292c53b80b18cd613ba036c2ed14ed010e021892514ed010e25f814b014213dc2728afb149601b44f0810d14ee19ac05883df05261f0c02181a1128229f4255896f0bf201c40c084d312261ab2021c2bd12fe024c269891307ba29fc15e82e70e56141402c8055008501b61ee814b01420b343a784f709ae13942b0856315f6292c53b866b0bda249c490806d07be243c14987c314f60d441a580d1010600b2068ca7b121e139427b80a101622484493866b07ba12fc0d0814b059a1d3c26b85610ac62bec525834b00fa020c28286a9099a034453e406d897e0684166874f0cd617b4493892107be0a4c3e187c706361f0c14981a1059a01b401b896b03f229f40e789fd051d0d4625f81a106350d2e53d8911122612fc0d08791018e0b6401b8045012a073c2458318863707d4049832114fa0de44fe831a86430684388431b8ae214ec2568284851f12b44e4406d81620f74166874f00da11e453d406d8302132c3ed87c7124e0f743a7806705ce29fc5118a7b05b20e4c1d2861d0f12049c3b2806d090e23ac14782f2816302e405886c6851f0424422420b83ea0c6a0a5ca4b14ea239c53b410d859a244453c84bf03421d3c3e28381121219741a288f909a604341a5849d14fa12b44fe83e314ee1a9c2dd8775057903462f683790579028653d80a101a2028448984f709ae021c1af40d1922229d2050ca77041629ec4e9887710ea27843a784f709ae15842b18afb149619ac53c81a1097e0284181848b11f6248449380d10fa6031c26585c103a2052c0b5874f0bda00dc16c8165012629f42b8835107bd052e3b583de81a3239c53a40a19496082c53c866b14f6277c4f084f709ca2bec1908a4b041621d43a7887714f219ac4378e0714f6274c4ef89e11b7e000427b84d709ca13e471485610ac62bec1cb87d3074200b4265807114f212fc0d08a7b0e9e170424e84a7014208bc32640a194f60e6c1cf8a79034212fc24e8429051e129c53e86ef0c421aac3a78d230c7e203c001853705b2239c1ef87db1822052c73d84a305ce05cc025845b02de02844ca807d0ae20d743b180d1106a1e221cbca79097e0684335812308ae01c424e84ad0c7d0c8653f819f09f60b9c0bf80710c3a0c841d086d886a31f1c1bc431b82e207ba117ca79097e068448c853684172bec525831b11fa134c1a889fd07e229dc2d68a770fb61d3c525831b11f229dc47e892509a60d444fe83dd09ee139457d8a7b045e1d3c57d8a4b0f6a1f1c14d862b124e24842f683f113fa0f7400084f709ae13944ee87d3073a0e84016844d06f215c40b586f90eda0f940c385dd0a36186c0b786930d4a00d40ea8375135a254c419882d0c26000c2ab820b05b108be4f9894114fe0b9c0338397073a08ba2d6ca750f8a29e432081a1097e0af424e8941095a25d431f453794f216b416c444d94fe0b9c11743f195f601c453c435194960c6c2698afb14fa01c453c434b80e229e218dc66b14ed02ae1f88a7c80032bec00080aa85d307843c1428582d61bfc0e9414b94f60ebc6fb86bf0af2076c6568cb511c633cc46c8cef1a0e0ba4005859111da0aac2cf83990b46326474e8a7903420a0424e8a7d1cd2129c6d583ed0b12050c39a85b11b96377c4458e0f1c421fac0198e851d2a12a41998193118a10347488e811cde1f5438a88dd1b8e36cc45a82a7184902ae00b8011002a1132038c4bf050100264fe878480030a1453d800109ee135c27285610ac62bec52580ab00120a1453d82c7015613dc2728a4b06a201c2004c009029619ac53b414b94f60e843c88a7705461b1c0af84ef11f60e9404b887713be20ac30e883102e900261648a7d015a02ac16680010c1e0b2416380ad01560b34000834b001219ac53b400980120c6c4158b3d14fa27f43a7894112a60e7c1cd8a79034212fc1bf84cd0dde10a453b8775000e21dc27789f3124214dc0a5431b8dc6060453f84b914f20684294804514ee1efc18d83de801329e425f8a7700120af427789e113be0c82307c7910c1e19ac53b460f94ee1b1c27788fb13c221dc415817514f21be40d084bf0dde16ba18dc29314ea29fc37184b90302025401b831b005e03b2004c39b073e1d3c2f68a7d03421bbc29489fd1282) (q (ReplayFast.packedGroup 6 0xa3413d8246809b1abc16c404394f60b2c44940019496010c0008a7d02d229ec57d8a7900e2031c0588a76805b1e7c18180708003010c27b84d709ca13e42b0856315f6292c0268303167a20ac4148a7b000229d46088291010e028449c869d013205ac53b8c250cd60bb446a802d00aa0a4434e8e691c520bb41d78e071bee021c04c893911aa206c6df8ce50d7e15e40ed8cf1060600b402c8291130a090c0d8849c80b31dec34f858f0b22348c47682ab0b3e0e642d1858919323a741f6806b14f232b446c837f0d56223c2538dab116a1cd46d988251b8e222c46e8e0f0e2a175c3ea87eb1cde0e2c74385b31d2a12a41998193118a103474885d10566170c2de858b096a051435d405594fe11ec37282e702fe015443b84ef0ee21bac020865880ab29dc335830d0bb229e415e84fb11fa277c4e987db0f1615c408f87a6805b12fc53c400194ee013402c8877105620a41868001011a1992000c4e509ee29ec0268b3d00b221dc1a2808b00aa000425f8a788003010c27c84d7119e061c00084f705da139446a802d02de031459e8877068a0f7430d882b10520c3418185610ac62bec1bf84a70632017c1378901036a288c0f6817f037903160258a7880ab013459e805910ee0d141ee8a7b060613dc2728afb149629dc176808b00a9017e14981b70ec1016632e8a7b009a20ac414830d167a0c0c02184f709ae139427c856115f6292c2ec83e500be0a4404389390d3a016406884f9008629ec5258afb0ac6158427284d709ee013402f82910d3a39a40438099105620a4186865d12720284672858f07ae326439f81db19e216446fb8e9d1b7e0c0c6918e2907da01ac53c8cad0d5612fc65a837f1b56238c25381b5054a1a7c47687351b96166c1cc8a77184a0bb40838e0711aa23641d7881b111e168c6ef88b50b12222c7078e210fd600cc2d980c51cf60b9c1ef87db0cf603240278045019d032653b8a79097e1bac19f851f01520322068ca7f0972197453b82ed11aa29e423d81a1057a1bbc1a289d30fb6152c0f287a6819f0b6418540c9820a1b6202fcb3d01920d1443780cf167a03241a289d313be0f9441585d90cba20a4186830309720b9c0688b3d01920d1443782e70972381c18183ed00d620dc1f3805e81a3024c372817f14ee29e40d0828109f61bbc3ed84cb03ca1e0c3c581250db21adc09540cf94fe39ec1f683af1c0e339432e882b10520c341eb8c990e7e076c6788c0f0d7e1dec34f858f0b22348c47682ab1d3a36fc1818e2914ee309448586c9111e29e465688b50d5612fc14084b50f5239a46da86f71b96209444c859b0516383c2d285890b62246a02fce691c520ebc6fb8d2319ca19744158829061a0f5c64c873f03b633c460786bf0ef61a7c4768dab0e6a163c2c882ab1b7e372c2cd83990b46162474e8a77184a242c364888f14f232b445a86ab096a1c2437b858b11161c5470787d51c4239bc3f580330b663a1c74a84a90666064c462840d1d22174415985c30b7a22046ea8cf9105a017c20f40c999ca19744158829061a0f5c64c873f03b633c460786bf0ef61a7c2c785911a4623b41558df71d3a36fc1818e2907ba23ac06488eb040629da064ce07075e29dc612890b0d92022c4478a79195a015445a81a10d5612fc14084b507da1ea41bf8dab1cd236d437b858b1b96209444c87150b360a2c70785a50faa38842c48e6f0fd600cc2d98e871d2a12a41998193118a10347488e810ba239ec15982e70b861b1c440805f19f1031670384ab1cd236ac0198db31d0a371c74a88dd09521c5419988c680d7068453c405f894e08ba02cc16b024a1a52026ca7b009a19ac53b404d89f2135c0218a4b00b21e7c53a80a102d60a4404380990d3a24e427b85610ac613bc47c87ab07ba0974341835f00e603540c082cd012a00dc076813d005e033c026842915162704258819105ce13ac53f8495128226542ba89b30a99016602184f709ae13e42b18a4b10ea21dc4f28a7b00b20b3453b80b114f206840358a4b13ca29dc53c84f909ee21bc53d80b10cd6016416689d313c200042b08afb122223ec4938921097e017c1d085eb005a132c0688a7714f617ac1cd8921124e244433589d313ca27841b882e714fe04b40b789bf0be6035c1e580c501920f42068c14b0cd6010c27284f915f6292c03f8901104205ac33a83df0ae21f3c42680d0829705bc282812d0579017e27284f714f6022c53c84bf07ba068400084d706c2057c363805f00fe0e94173802d0a5205bc53f804b03d607b41ea81e102fe0bd2035ca75010e24e444987d3013201ac1cf839b0bd6060401b84bf099601142e081eb0aea02a4214412d897e06840c2804b06020bcc3b08281024a24bc2b8408b873a0b6c363405994ee29ec4e989e100862bec5258a790162022c5258a79097e010c53d80b103422bec02c86ef02d2031a045c8490116031c038408b949619ac53d89d313c2010c26b84f9109214ec0508a75122223ec2f18921124e0f7427c84d7008629ec0508a7513ca29e40d0800115f6090c124807f005a14140b782bd009624bc1e7808a80b312b45258a791366010c27c84e509ee21bc53d80b1089226c44d681a10cd6274c4f084d715f612fc37780c702d6056c2b8850500fe233c46a814b1496279453c84bf0cd621bc53d89df09ee) (ReplayFast.packedGroup 6 0x1d8e0be87ba8e9333e427085bc85c30b843754739846e33940058cf10b21152e2a58547136d131e26389668e670784272473192221974278472b810e147410d87a4890f1c143c142e9802a003446b87a0833b19ac53b415d82fe0ba2055ca7d02ba067405589c703a10e7653d839d0fc510de34584868777210c42082cd077501e621b80788813186c2044437817a10da393c92507d51b8653d83390dc11c7e703871488df14f4237471b8f6e2c843dc44019bee29ec2e384008e2f1944389460794ea172409045ed8e861f6c30340bb84da0e8405d42c380020b0a172ca7f05ca17b2286c51d05de0004203850c8b1722746df858a8e23021c04c470b94f20c0c27c84fd097e0c32384ca2b10a915ae403856b074629ea371c7ff02e91b5e7348e6f0dd2292c40246bb8342209a2e5c65d0b9513b627686468d6f1fb44c3446594fe1fcc3724445810e11120ecc33908c906f60de81d88d5b166c6d58734896312c444b46a780e229f234eca2512e51a5617082ff06291a4e34f88ec8d1f21cc53d851d05df11c457d82ee8b1b06842c643e192220f8230bce291bee36fc3d4859b1b960e643848e690c2d08ae0b5822a8cbf150419c84788a7714ec53c461794f637dc1d78948804f00a401344f38eb2116207ac3dd0cbe13cc07a44118822185a346c1f502c623ca2cdc59b1b7e372a307cc25020e1dec46c860e8d0f346c4da8d048cf7248409245e78522217401b85e6858f29ec16386268c6f18dc1e78663002a235a332c2cd1079198e25f81f084731afc11c464d8f62199a320c75714961ed231bc00f002e235a292c5490a4918d626784528c4f008c00e86e114f50d6653e8807132214020dbc359036d179e68687190446179a310ccb511c5187653b866312ae05d2309cd2311d914062808a7c8c1f086469188ba8bf73b2427e8ec68bf32504411407580fa01d22f9c9fd0a8e29fc4a0854a8bdb20040b745dd94fe130c4bf45bd9a0a346a2ddc0410eb10dce540833906e5009e01383148a5b14b453e45af87a60e6c432442f840a0ce421745ad8b821cca2d5c78119f116a63e78a3f0e61165e2a4855c838332b453c8c9903810b0623582c08aff1d54299457588ee22341af45658bd6057a2adc3a50c01155e1ec8a8a88cb14f4232452d82d614b45a5854c86372a0429e831a8a9715242a085328a7705c40fa81ee814b291c05245378c1a15b2160c7c5058114960bf82650f99146e0c186550c4e1e3a128c251127104a63ed862f0251144e0a080ec887b05d41f2843c8a0f36fc40d859e8a0314ec592854c89e323ec5a288f889d71bfc39c44959222125225ec4031502208c523886f0979070635581c08583184416041eb94f207e40f544e58f4618da26bc2e101a10f363f587d5056e0f32266c5170c65052e43a88770b82052a260c82314fd12f62fe8a7e87b7100c4a083da8967292c335862a894319a424ac3e511f50a361e3828c84170e7410582d882c3058400b88d70a320922243c83b108e12b40e5447b94fe12e4203847a88af2a044a087f087f303841f283f883e3141424b41ef94f207bc55381f0889f29dc31789250fb619ac28f436986d229fa226c5d90fe11106256834e887b114c064442786721482211cb391089107e25589c2883712cc25e8a8a8477141411d404d809a0d8a204c16f09da2252164ca7d059210ea17bca7f07ea0bda06bcdfb1c2216a42c485b101ae16aa1fdc75707f510061d78e1c87f713f429843f98e360fea05dc09701750fc6540894708e10f460bf817d0f050f3e1808726879712ec203849e87670fe41d943c194f212ec385439785221a721c9c52f131105960b281f503a1087e10f82210a0909162938244861f0b9c18743898b921f2c3464237846e32fc0ed873f19322b5c660437994f2068c38f433d9502291c2b2428994f60cf443c40c38cda030a02fc28900bd03f607d80fc857f0afc54041b5836a29ea1b8c57f14f103264a180c886a3130c430434b8976267a1a3c5131501070e0e18a76832b0f1c0ca431f868e2a020efc93703bd0c7626089b886372a041c485008633253c3c5421588020852188c023003e084a187c547071d0b6e43b85ba848f29e4188830f05b614a40f6418f920e063a077c03901dd02be3ae85fa80f310f412381d2805702bc015807880830c7c0208314857b383c2d182bc861b125c56984a0861729f44a089fd0c7d0b3e54089770a4229fc20183c0857b39a470385d70e2a2242153c97715010a5e0d08303097e125a147ca7d0a4e29f4164881c851b12bc292421780fe085c12140bf817e0d32093c1271255066e135819a850705a429387fb1041073e13681ce85030fd40c0843105961102137c74f13fa14ca123c0470dad07ae02281ea848b0214122420b8506058c12041e988ae060a0e7c085048100ee0f7803b03b107263d98b2d0f5d06f656881e8836f1f142ad82cf0b8a18442ff41b5810a0e841b141b187ba13ba0c8c045012a27020a5ca470e9e03942cb41459502291c43787f516961c5a096c5d9150104ae04288ce824b1a1c3a1860281af3a5474280330fd60ebc71040d588ee147429940d187ba109c553831c819f206422740c98ffe0a5a063ca751222115a062ca810e92288c16a40b1928229f2035ca7f10ae060202fc2a71169016638c821280ab))))) (q (q (q (ReplayFast.packedGroup 6 0x140a249c19d0ff110e653d833914ee10e41fe840303420ec453f80091d9228ac3a18e291cf629d402785ed0c5e04a465686f1101e07d444286e9182215e43558cb511c61dc43a48e691b7e1db42708cf90b2637dc1f682af1366326474e82391b5623342cc8c251a02167c2be856f0ff510e61d88a7f001229ec19c83c994f6147428141bd84c209940de42af8bda1d0c3ed82ae876329ec19c853d0a1906c63ae81b0870312b41e54379822a1d12144cdb30b3e0e643a687070b46383c1e4411d94f60ce4078853d0f3a101c4ac81b90f8a0e02078c79d01e22a043e2874f07010446027817f03d9035e76480d681fb013c0bf858c81e31d0c32e879d0f8a03c452587b481e31e740d08a7f0f8a2444418811d14fa04440788403128a1efc2208303105e1ee408583790ad208ca078c83114ee04443ce8a7f097e0684488811d14fa1f1407e89ad136211044318415060614143f78187080a14cc47f87b9021608cc31a85e50762153c390828901e20de207ec83114ee04443ce8a7f034217b408e8dab1d3a0af44188a7f14ee24443e280fd0c121e740d0811d14fa1fbc1f284cf1c0e33e4270811119321cfc3b685931b5607743b887490b3232b43558e9d184a24fc4668d01104a348c1c086151d92185a202c9270cf50e2653e81830aba10e420242bd94fe0d6467c84e119321cfc3b685931b7e29ec19c83af1bee0c2c157865503061574764860f0c061a242a48db3074a381c0af8dc703ba0e843b8868705321664309859f11ba20041cc82bc82231e7453f84bf0342244408e87c502221ee2157ca7d0c7e0d642cb8492823b0ff43234111821629f42e489b307721c940888553055e0d6408e411182221fbc1c4860907c9047632a81830c06184408e8388855f1bfc3e284030c1a125c30483030a5604dc4aa82ae906329ec3ce87c507021fc23f7c82f16721fba33dc6a50cf5162e2c58dfa858b32d4162468994561a22160c10105811fbe08a87ee905f045444f41fd809e07f41ea482d8e9e2a023fdc8c30ff5209e17989fd115100263a78a4700112096270856e8873152424940cd819a10e2411c8dd0f09207623b863e900b237437b884f100920664a88706900336cc4004815919a24723fdc74d127636cc1cc87fa80b729fc2a3805a90231c3c40d4805890a2592400c7350cd11ffe69187e48ff7371c46e80d794f637dc06b47f993fa052c454449987fa1262038c3fd00e11e964d987a48c17108430547f5950214f4203850a84df2a044a0826e8fe7231474e840c8e472a04137852310ee17622b4c5690e451fc610c83488b4305bc30d85a08fdb00cc71487ea8e0f1c1c3cf47e98eae12ca3f2c271107119fe6728374880310043ea45c79bfa171a260c40307ea1302276c0870cfd004e009800f034a13b23efc4ab02c911362268a8085ef29fc25d82f68fb30c0c1ee88f68faf0c0c48988f880cb07e402280648f831d24672869e8f7f12fc18647b79b661e02305c17508a620543054395852205a425581a103ad0e3e1c78af107290a8e32982a28f67292c47b44cd94f612ac0b284cc8ef3291c3d042c1858229d2262cdb509891d1608788428ddf05e419bc33b066d1ba653b89250cd61f6c3fc40a7860623ea04dc0a70135017625d805c835f06bc53c40478956011a373ce8d134e3a3a367c53f05151a9e49f88ca825709b409546698f3e14fe6df8dc6814b19ac05245338ca6244441741b38a5206cc16580c10869147e20189410d4d0ac61588779195a08e20dec1bd14f11286367851e892711dc4fe847086eb247441c877b05fb09c43cd42e394ee3094364829e858b1aac471427587161d14374425584aa0dd429941098d56232a003ca77000e1834314853e800f25045408185000e0bfc3dd8a7a800f100c4a1894512822a0429f8a7709721ecc5258a790cd203843db882b0f0e29ec3df84a1120e21a427785630ac21f0417182c5059a29ec53a80e114ee2a040858109035e1bbc24e84a7108618bc588862505fa0a2408d853d10f61b64249839f020a09d400386e68f8325045408a7b030a1eea3dfc4cb0eae14f428647bb867214f446b850c8f6f0e941ee8b130a7a0b9c1c68a7a8f67100c4a08a8109720c343d8831b14f51e0e16682088a7f14fc4be89790f661d5c3c187db14ed1ece4a084030f5e29ea26cc4d913051ebe540853d075114fe20187af12822a0429f83a914f51ebe4a0821915011eae47686ac8f53143c08581c88f4f14fc10c850c8b9717042e5479b99f2232a39dc9930e761e6a3d2c5c9122221023d0c66b07bd1d8e680856e80b71d8c53f405780b6015a083c1070ef232b449f46938b1e1a4a0f9c76d0ee216443a481f283531d940d4479f9bc2222a3c2cde111310a2e6f0828a8e6b1ea46e6459b8e6a166a3c0c7351b9909ce68c82728ef7346445a4237846e33c23bac23719e5002e11b800a83b7076c678477183b633ca3b6c1db001512de3f284b689a31f9426846bf8fca33ba158c6bf056115e635f8578820f041c158468f8d1e2a021d9c013076511be2378a7e8b1b163453c42c3858621f22fcc5f9150109be1378a80852b216c540428d852a0a321fcc0e307f10bbe1778a8087f7100c1fd4161801e05823b5c45304050326414886d01911a4e2c8869283e723b40f946938d2607ca3b2c1070af1) (ReplayFast.packedGroup 6 0xe642d185890b62079c4008e0f1c421fac0198e851d2a3a7437941e7993218544668cad0471032e08e80ca824706840ab8a8114f60ce40038517073a068425f83ff03ce1504091826f009614a41ea41e794ee2a043358a4b07fa068425584bf06fe0b0471485610ac636ac53d851706720ebc6fb80070fbe39ec53f8c990e7e1db47648d231c0e33e42f684e10e861f6c3de82fb0b26077414d87b5054a1dc44b787c71d3a1d2426686e111da244c1e2859b11f60e646df89270b461d3440f893b1c1e38843f582b704ea16c43ea86f30e2a3a5446e8e851b8e00cc6d98e6b0c1e10cc0f381d10a5e07ea0abca8107fa191a0a5c7430fb60a6a091c5f1058503964818714800f001c0728a47149629fc5408407079e177415f40e594ea239c53b40c79496107a003ca750cba001c0638a81148e1d3c0a580e51502291c3a78a7505a218243cb40c7818e29f40038a750772048c525811d14ea19743cb891107f21824371898a824729d44738a76818f048c52380c6824729ec1ff83fd0672031c5258385079e235a063ca7511ce29da003ca75000e2a043e28a470cba0f7c53b400794ea19743e28007148e0f7c53b400782ae29f47648cad1a46068453a865d14f60ce453b88e7018e048c52580070c6239ec0918a750cba031c3ed833914fa0fb4734874309c215e465a89990ee21aac64c8239119a1db42c88dab1d3a33e414c8e291b7e0ae2003c381000d055e53a81a112c6292c4738a7682ab05bc216815702a90b06490890711f503fe53a865101fe0b021adce0707910bee07b82998202203c14c855d06b60e842a482fa8793175c1b98e0e8713381c2d385a31c1e0ebc6fa880086e714fc3c2430b99f21bdc46e880512ca03fc1c442cf90d63094353426f812e0e840af424f8fb618720cfc205084d040e68787a31a1903ee0118021103503de07b80fb101d04060808103101d045600c801b1035042e540874f08ae17f427d40cb80122a043a780cb148e17cc4fe804f028a044c53f84fb0986100c2908a7b040a0452065c00914ee36ac540874f0fb619ac0a28a47022629d414d8a7b033e37dc74e8dbf184a29fc26186ab009e32b425180cb02160fba065c4e1182215e4540874f0fb621d43358a4710ee18f464c82b10ee21d2467c8239119a34042b7876d0b261664102814514f60ebc0898a7f05ce381c71489fd1d8e29d439182f30a9209bc2be88c30512032c4b082d90e021b64127419f94fe0b9c2618a81148e27f43a78a750362148c16785fd0a920c043eb80cf033e11640bc86ef0eb2141403e819084df30f444286910e02093a089ca81144609ba004c0090432044a17ace691c0e0ebc49442bd948e052c277411382261ba4004830b14fe1d5c53b8113034212fc51587db0aba1ec40c7c49710c60edc2018358822737dc53d8a77061629fc2f684bf034215e43b68cf909c2164c74e80091c0e0ebc0c780fb0226203c6608dbf195a36ac65a88e30ee20bd434382ab0b361d341cc893b0b46383c71082bd06020f2215ec497076e17ec73482a11c52248a0c7ca7b067229dc1858a7f0bda12fc0d087db1d3a00243ab8a75009e17fc6d587b1092e218c1db81890806136c1ac863f0a020af42ae865503062c945058a07059a2c9c51386030aa61cec39e88530fa61a443528a8d0746063a185c1a100121ec41e14007800e0ce429e840706160dcc40e850a8617258c18540d79c520bb406b43c98c6e104c46b43b194f637dc1d7886687131c3c14c43799d9229ec38f87d5071614541b986d685eb1dc43438612855f3a3474787d10e1a269c365428586720b640af42578f2a095a126ca7f05ce39f416c86c70db21b1471486df11a1043e3f58ec9114502ce09c87088013043c0048a75009e02cc20a828509ba0932142c7f114f502ce08780b314f5093625f854114f60ce40d083d5123207d42f586e102be025c04e85290a0a02da08ac3d504be1592004c10f076229fc00487f114f5043e25f8a7b08720ebc7038dbf0af21db42708cf90b2638a46fb83b114fe1aac0d0828501f603dc089810f101e04543e189b3077213ac656810b1d3a258c65a8e691b56238c3b887490b32167c1cc85a30b120abc3a6893b1c1e0bd208ac285087238a41d88c99022a093453b4115850a043c08a81a114f60ce453a8441052e0de442082cd122613b217ace210fd6247c4138ec8855f348c476424d87fa39a42bc82b10ee21d2407b80fb101e000c0d086ab14f60ce41d78e070eda138467c85930e8637dc53f8a75009e19ac3ed85d3195a08e44668d010ade0aac35683990b4616241578ec913fa291c45484dd09d2288c179829b0e0a0bd43c583a50f32057c2f582d903da022412642af94f60ebc7038dbf1bee3a74241891e850b29ec19c83b114fe0a144d9838908060ff41578a76871329ec19c8a7f09260f22142c4391c0e15e43b684e119f2164c1d88a7519320ac43b887490a1a29dc1fe8e69082a100c0d08a7b06720ebc6df87431c5237dc53f866b0bda1f6c15785ff095a26c44d68b39093610141c483030a0a36ac427807d0b32167c1cc85a30b12153c4fe8a4709ba15c414d88fb050a17ac3c8454f9b563a7453d83af1b7e37dc764891f0fd63884707893b0e9a348c476450d94ee068422083b114fe17b428689630615143653d83390a3a)) (q (ReplayFast.packedGroup 6 0x1f43e1877880fb048c53f8a4700fa044c03e84bf024627f43a78a7f1282291c0038a7714f6067c062854b03420004065819506e2005c53d89fd0e9e2504523819f0a9619ac23c828507ba1f6c30c4017897e06840b8853b03ea07b40258157013a094c2168155002e198a0abc26f02be08bc258824706260e3203ec007024629fc53b8a7d14f60ffc25f80c502ae06843ef866b148e052c4b782d90372081403e84bf03420274131825904be012c204407d82be14d41328545037a096c025840900fa0d0c13081768373291c3d0874f0ede0a9a0bbc1ef078e0f140fd415794f612ac00083fd02ee0b0c110823a818b048c06287c30ef229da0a4c7d10dce08b415740c58372031473e84e119f2326439f876d0b26068435581491a46381c6d582a51c5207743b8874911da166c0ab81b9029229ec0d083bf080e0f3c17f87ba82af3b1c74e841f14fa39a453d8157075e18546d987810d9e0e242c48df71002383c71087eb006619cc7468e8f0d6211d44b08dbf051107ce0c082df09e506e66918c990e7e292c0918a7703ba07cc3b8874911da36ac2cd88e71822000476380c51cfa1aac0a48cf9000e381c335814b14f637dc1d783990b463a7471481b902ae18546d988011c1e38843f583cd056e1c5444d8c25049a06843558c991a461f7c4b78cad12ca1c3c140424d9cd200cc74285b70de63a547468e8f0d6211d44b088dd1b7e371a0dcce291d3a348c64c873f024607740f987710e9223b42cd83991c0e0ebc2d180011d8e031473e86ab029229f473583350b1216c43798e951d0a00cc3f58e211c1e200430a88cd195a08e20abc8cd195a08e2062c1230e9e29dc3ed86d30bda203c0ab8a7d02ca0fb44a089fd1cd229ec1d78df71a46138467c8c990e7e1db42c98dab054a068435581491c0e291c06288e703ba0e04608877106b21d246568e9d0daa23b411c859b119a0e6430a85a31b6620047078e21054238a43f580330b6630944b289350e2a1f547378e871d2a12a41998287118a103474885d10566170c6df855482cb292c000811282af06840a4841f02461d3c53b87db0da617b44078a4b03ba00040898e6b1d8e36ac3558c991d3a29ec1d78e071bee348c2708cf90e7e1db42c982a50ee21d24476859b0732168c7148589195a08e446686151b6620047078e210fd600cc37a8e6f0faa1c5446e8dbf1b8d05260918a7702921f0c3bc414994f60ebc6fb8d2309c233e464c873f0eda164c6d582a50d56048c3a78a7f14ee055c5118e7b000e381c3358a470f4212fc3de814b03ba1f1c3b8874911da166c1cc85a30372048c523866b14f606843a78007095605944b7849f076e0b6420183fd0606203440586330fa6244c166841911f60b0421b81cd124e09540a488d2837329f473483ed195a3a7411c88cd0c2a36cc4008e0f1c420a842d88a7d07da39a42f6874f0fb61b4c4078e071c521fac0198e851d2a12a41998287118a10347488e811cde1f5438a88dd1b7e371a0abc1230e9e29fc525800114f60ebc7038df71a46138467c8a770af21db42c98dab054a1e843ed83ef165207743b8874911da166c1cc85a30d56044c74e8c990bda1b4c4078e6b1d8e39ec7148589195a08e446686151b6620047078e210fd609d43ea871511ba36fc6e341239502048c19c8a7a8247048c5408157080e14f40dc41238246093453b429b8b821c6a0abca8102ae1fc453d424d8e86093212bc2cd0a55055e12b8a7f02ae29f40918a771bee29ec3ed85ed0e8636ac3e18d230e3632b43928553101e138467c800b0b260a9474e86ab1d9236fc2cf8e2907320bd449d874d11da1d243ba88e3196a1d94612415784ae06840ab42578e86048c53b824d8fb612ca0f3ca4b0795048e540812303ce29ec19c87a684533a3474786b108ea22120f3cd231b56326439f876d19f213842c982a50e86079c5408123080e14f47648e07053629f47348a77184a1f6c08387710e9223b42cd8a7b1bee0ebc11483990b4620047078e210542093453d83af1c0e36ac6918c990e7e048c0f3829b184a041c3b8874911da37dc5408407045220047078e21067236cc53b87db1cd21d0c2f682fb1b7e348c39f876d19f213842c982a5020e1dc43a488ed0b3637dc1cc8e0714f60ebc2d182a11b8e237438a82b51d3a0ae2126ce7d0dca05fc12b824d00061c3474e87ed0ce5093654084070976024c19c8a770fb619ac29e8ec91d3a093215cce2906f10a6e0f381230342107a0f3ca810246079c53d83390f4d0a6629e833904de101c1a882850302027406080bd0a0a0ef402586cc83cf079c53d42299502183c3d741e78e862a045258123080e14f425d81a10d56001c173829914ee19ac3ed814b0f6a3a741148e69150238a41d78e071bee348c6d58c990e7e1db467c84e10b260a943a181dd0ee21d24476859b0732168c2c487db06723b242f681e705f636cc4008e0f1c421fac01986d70faa1c5446e8dbf1b8d08a6372809302fe2a0419c82290ece1e341d286d9050a17ac47842998672292c29e81a1000e29dc335814b12de133448982e70976068441b87df12de029c16c86c6832b12bc0ca40e581ca1f52091ca8114f629fc0918e7b0d561fc46d58e2914f60ebc6fb8a7d07da39a464c873f0eda3b246918e0719f213842c981dd054a1dc43a488ed0b36) (q (ReplayFast.packedGroup 6 0x194435d80130a0a01fc2f18820820330946df88b102010bae53c8a7d148e0bac54042d19b7e1dec3598326849b36fc3a6877b057a36cc168824c85d7292c175427594f637dc1d7827485f7339448e827285eb0e1c1be847085e706841374127824e016a175c1a112c50b7e16f876084df00044b1424983b606e2057ce7b1cd6206434287eb10fe16d453f8a7d15021464057817d0316064c137807780ee0eac124829312e90b7e14987cb03a50a6e2da86bd053509b66d986851b8e1fac46e88a104d90b466e3832681c7226c46e80e305be12d2057ce6b14fa20646d986851b8e1fac057887f1cde16d43ee817d1c16064c6fd817711ba12a408a873681c736ac6d98dc705a1038607180e10cb61352171c75704321f32168c93511ba2044263410199ca303c53a855505a204040c6863b12190b7e0c6810109090b6e6df874c85a333942aa80fb022a206c42e82d085af24ec38380fb022a217441c426d8b4a1f742c4826c85a31c3c11242c7981e0b8c53a42c38fba258446042bd8df61b3a0a5ca7f1cf6052a139c56f05fa09ca136ce6f057909161368244856725043ad41df8d0a1fac15b85c30566382c3ee8e71043e094c19a83ed1cd239f415c81de857f39c410f42bd843e094e1108252857300cc2da82b587da39f2157c40703b10ab619a832e81bb037436e423b9d02064c74b823a814b381c1d780a4810729ec04183a106c909366d9838906b60932052c5a301490a6e0d4829a8397107420b81ca84cb00cc737817d043e0992144c2c70301098e317860284b721fc74a84a90b4a1f742c48e6f04423a041bd425582f60a220a5c87f07da052a0fec7eb0b020adc2da892c829716c413140af9cd607f453e40a58b120952004c00914fa001c052812707fa20b2052c25b001229f40038a770cd6068425584bf055a0dfc0528787015e13c400c8913099902be12d81a114f6002453e87df0296145c3c380af12320602052c0a51501052e0048a7d0296001c3a18a770cd624943ed862f099e068415687a90ed50ab65258646854f130c25140af94f629f416580ae8297002453e8a7f07ea001c53b89250cd629fc0048a7d029621bc25d81a1095613220a5ca8114ee19ac53f825b001229f415381a1095625bc0f3814a854f096c0048a7f150229f40038a77124a19ac25d81a10956079c24e84c90606081427889130999096e53b825b05da001a129c1a904a50a6e11d819284b7001c53b8a81001229ec3e187430fb60a6c101833904b50a6e438886d0535096e5408a7d07fa12fc53d8a4b070a1ec418641fd83fa1af4254817704b6064a14ec6ab0c410a660bb8192851305dc143407d8d5601f213ac5a31276162434285b10fd622b2087c5a30d0a1624087426382fa3a541318286848f16d4123426f8bbe05da132ce950326098e254817684ab1a1412a4261832a0a1a12dc3330b6a00cc19a8e7a84b339bc0fe42558b621fac0d4887f04a7064c74a823a849b16243f585b110fe091e0d48e95050e08ee2548194845f3874156422d8b9e3a4a110c38b0b65087e1c58e86806700cc2d941fd80663a1a0face111c4507ce70785a683931db42c941bb8b1e164a0dcc76d0b21002e00585908367163c2c841a99d8e16e20cfcec70b0d0656763858482fb3b242dc417b9d92161a0bbcec90b0905c65238a8082cb07cc53f415f837606ca026c04d14f5055e4d28a8082ab068420f412787fa1302091c65705b504762768a7a822721bc347410b801e0eca07ec561032903363f88a808197031425b40c78ce20fe2062c2b10d7d02be06687e280fb06a4471405d87321692004c007001229dc03e820310da21c433580c503c2072405784bf03420174003807d14ee0bb45408009040608143d38a7a80bb01740fe8127018d03160038a770012031403e81a1097e02bc101887100ba07f407e80c794ee19ac492874314561ba431787db0aa61ea429b851a80bb29dc492805c818b06840038a77124a01f4175804f00b902be003807d14ee0bb45408a7f02fa1ada055c66d09e101f60048007028a29dc10180070e8629dc33587db0c5e24943d4863500f9027633587db0c5501f653f86b7115e0f42004c007001229dc492805c8013291c5408a4b023a002202eca770cd6070a02dc4ab034212fc323837f14961cc201dccf909c21d8a00bc5270739001e53b8123000e1f0c3bc40078246291c091803b002e031403e800700b601740be84bb080e11ba02eca7b015608144fe81a102fa151c25d82e709f60dc413785af08a2100c3bf857102d61be4179818508ca02740af82d7071a17ac16c83d903a211a4257805c815701f408580c480bb068414e81fb078100ee00b80c500b629f200bc1230e9e291c00380c500fa00ec53d894113fa067c02e8113097606841b882e70a8e101c1c083c3032a1d2c00b821f132a05ec14c405d8246059401dc123148e29ec02e87c300fa29f41fa80c502fa151c25d81230e9e02bc53b89150cd61c7401d82bd07ba0b9c40b838d012e10c202eca7d00fa06840638a7d14f60684062807d0976048c3a7800714ee20dc055866b00ba29ea055c66b14fa12ac1fa820515da0cec23687d9061e0c040ac8097015501760d087df00ba0fd40be854705ce205c13784310d5214a4022877c80bb0fd42a382df08c2017203eca770246) (ReplayFast.packedGroup 6 0x16e0aa834b1496134a01dc201149600ec52383fd0b2900ee100803b14f6292c52383390a3a140a01dc05b007629f437e84030402101c53f89930ae211dc0788a4714f6292c1d380ff8e8628ac0948a7681e3016c0038a788077080401d8a4714960a5201dc05b0402292c7148235049a00ec53d8a47069100ee53a8a7d0f8a29e40d08a7f08422c84488803b0806183414b84410b7e048201dca7f01fe045c4078dab09c215e467c81c914f232b414e87710e92166453a8a7d14fe108435580f1145629ec7348e9d148a29045238183100e07342b68217102637dc1818705136626b42b98c990c46216411c87ad109623346df81251a4600ec2cf862f0732309c0fe4121826e048207fc0ff14ed045e53a84210e86244453e8b21148a29040db87c5037a045c1f286f90aa21c142b887ad0ed20c62126ca7b0402292c5238407063508d602d800714f107a607f81e8839b068425f818e836f06dc53a41218242192c0c1414b839a052a10bca7f1456201c2b6847f0e0a182a10ac99d11b9081e70383af040d083e1f68a7c837b06f453a420180b607d20fecdbf1b56303c53a86151b6620046e381cd0616052e2c48dfb0296074c3f541f594ea239c53b41bd8b8a192c3218422825f0ab4734405b94ee004c02d800114f62bec0de87af14fe0fb473d80cd19f20ebc703851d1bee15e467282491b56348c1528e291d3a292c0ed812f1b7e32641588ced0d3e3404476859b0e9a0e6416b85a30d0a1fac15b85b102fa064c0bb84a91d2a160440482d114f2339467c86ab119632b411c41bd94f2016c53a8a4b0e6220ac09f865d037a016c57d8a7b00021eba0deca7f14ee12fc3ed876b0c5e080c26c84cf037a044a0ecc91d1c0e0dd41688db306b620240fe41d3875e229a0e7cdab056233b411c83751b6615e40ed869f11da1cd467c8d0111960b441b98dfb03ea0924152859b0d9e1fac1d781a2839b0ebc2d241a38b4a1f742c48264828f093c53b40e39b5636cc6e38ce5181e038c53a41339a460b42098c7a30d41035e6728a8b1112083c240408b826229e202dc05b080e076453d405b80b6022c0668a7a80ff01fc282408b94f6348c2bc8ce503b63a7402d8a79195a0a7434f88ed19f233b4680808b14ee147467c8e9d00b629e465686ab1a460a5417a831f0672142473483770706105406b8ce50af20a746768375058d035e2bc8ce5049236ac15281db053a1a7c476859b1bee0e643178ced1a021f6c53a865d1b661cd425f84d9002629fc1f68e7b14ea244467280d7062a232c1818505047201fc64c825706c1022e7038295075e39a46fb857919ca09246d582a50b36004c53f83ed1cf638a41cc810f100220e4081869b101e0b6c49d405b80b6068453c405b94f629d432e805b026629e453b84bf1232150419c8a470fb6178c12587f7050a022c1d2898304bd04ce1768a7680b729d45238e9d002629fc1f68e7b1c5236ac2bc8ce50492076c67c8df70266381c1d78d23054a29e435589631cd229dc38b805b193236fc676869f1a0223b42cd874d07320b5c34287eb04b6382c6fd82d1119632b411c413591ba03dc187413385da29da098c1f9008a07b206bcdf71b7e36ac16b82d101ad03966d582d106e5036e3c0866880ef0ffc4bd4013802629f403b8a7901b629ea03bc077002629f453a8a79008a007400c84c302d214a425581a10eaa0b7a03bca7b002629e453e807701b72a041fb834b0f621eba057c2e70a7a116a03bca7914f629dc5238a75122229f417680130a4e271405786ab02d232641d782e71c0e38a46fb8c0f0af233941248dab1a460a940ed805b0d3e23b4356839919da194419a8dbf1cd63a740aa82f306960fd40d08699095600b442f80a708be07dc102837507ba06d4033807701b6150c19540af94ea19443894077903209b202dc579195a0a72009ca7b01ca03342bc8ce5049236ac0728a810026348c1528a7514ee194c4888e290ac6158457d8e9d1bee29ec53e851905d639ec53f8dbf14f239ac0ed8cf9025e32640b480710956068402d802d05621ec40fb8e07040a33b434f83af068e3404476832b0d5a1d344b482750b4601dc2c4869b107202ba097ca810fb629d4329891114fe172417c89bd09661f2c1ab894b024208d43a8813f0b96187c24a87470ee604d4099812f02621294493869705de26bc345831d0abe0da40a3820082bf173441f40e594ee0bb453a8e290ca237dc53d82eb1b5639ec53f8dbf14f229f42bc8ce50492076c74e82f30342039453b8a750ca20bac38940e599320ac4676869f0b32348c47686ad0e9a0e6407285e314fa085429381690592068425584bf042e074c0e681cf134614140af898e81cb39ac53d83af1c0e168c2c48a7d02d237dc6df8cf90bc6340402382d70d0a02943f5847d0f2621fc07b8719053620e40728e6e80270bac53b8a7914fa29d40098757049a2a043ed86610346258a126c57919ca09246d58d23054a29d453b865105d624441f182ed1c5229f453d852714f21aac0b480130eae39ec53f8e6b03b63a7417986bb05920c0c18080a707c20b04233892707ae33e464c8cad03ba0f7c33a823919da1a7c3e7891d11960bec40f86ad04990c3e67288dd0dee04542ce857a861b230c383401394fa0a5453b82eb14f2004c53a42fd8eaa132a009ca7d14f6)))) (q (q (ReplayFast.packedGroup 6 0x1ec401d4007808e29e40d0866714fe004c25f818f007629d432e8911000e29dc0f4821901fd001e009800714f1011e009803b0eae29d4540804700ee21bc52384bd005a29e203bc013000e29e2023ca7914ea004c0238a7c80b7381c1d78684808f01fc003401394f202340238a810076087453d87b1010a292c02d8e691d3a004c03b8a7f07da39ec6df83af1bee15e467282491b56348c152821919f2381c0ed8cad053a33b434f86131a02166c3a6839905ae38a40874085802601dc53f83ed1cf600ec0238a810f62023453d83af1bee15e467282491b56348c1528e0703b638a40428c990c1e0ac46d9869f0c261cd406d859b057a07cc34287eb056e16c474e8071060e03c2042c03b0eae027453b4077897e00ec0238a810f6236fc0468a7b06720ebc6fb8c0f0af233941248dab1a460a9453a865d043233e456d8e0703b6004c3ab82e70fea101c29e8a4b1c5229dc61286c9013a01f464c860f19da1a7c30986ab10be0424065859b0e9a2004168839903e61a146fd87eb1c1601dc1f68e9d00e239a40d1407794ee1f6c7148a8114f60ce46d58e7d08f6024c2dd83dd03ca3a740ec8e8f0d6221444d4846b074202142ad88d51155016e1fe8076808f023453d83af1c0e15e467281db14f232b414e869f00b600ec69188ed1b5637dc67682c70d5619fc4008685049216642cd83990b46292c27c8a7514ee194c61280130eae06847148dbf1d3a178c04e810b193239a407182ad02d2011c1908dfb1012048473d82e703be0a04080809719f1016e53c803b0342016c10d821d09fa198a02dca751222291c53b865307c638a46fb8dab181e15e4672824903b629e4656829d0d3e166467682c70d560bec2cd839900761d5c0d08dbf0d92309453d808d0026178c02d8e2914f21aac5238dbf1d3a0554734810a80b729fc73d83ed1282288c02d82d510ee16b40e08e9d1032029473486bb0c8e25740e5895b0606057a085c08d14f60ebc7038df71b5615e4672824903b629e4656829d0d3e166467682c705f6166c1cc85a30b121d3448e8c2514ee004c01d87571a46027416b867f19321a1407187eb10120542084cc0f14ea29dc61286c909a103c60be84a904aa292c14c40e59c0e0ec2046c01300761d5c0788a7f0bf20864046882b01ca292c08b8a7681cb0234415803b00261d5c0788a7f0bf21c2c53c87b100e239a40d086ab1c5236ac2bc8ce503b632b414e869f0c2636fc3a684bf19da086467c8d01049216642cd8d23043a086c74e8663093610b4025810b1932183c11c8db3057a232c16880e50211045e31a8202821729e40d084bf14560ee40df843d067e07b4316815c811b29e4009803b0eae03c453f85f90f6201c473486ab1c5236ac2bc8ce503b632b414e869f0c2636fc3a68ced043233e468082490b32166c6918e9d14ea1cc45258a47021629e401d80130eae03c453f85f9043a068410d8a750e62292c331842d009612fc3d88863093608645158adb0cba24442e487cb0f2e05343d281bf038a071c09b8607011a046c19f82410e66060a085cc990c1e08e46d982bd11960b44072810994f637dc0a540f181e200ec3d8866709f2292c53a8a790eae004c0938e690d5638a46728579195a0a74676821919f234046918e9d1b5629dc22786e9058e0274360870d1196326453d8df7039e0b4408085c681e3051400940e195020494298407f950227f43a78a47122221bc070844d068a148c45b812280b70acc540403b80762a045238a7514f2016c53e80130e9e001c43784bd0059016e53c8a7500762a0402d89411222291c32e83e30eb621dc3558dab181e15e4656829d0ee206e4084800719ca1a7c2cc8ced14f60ebc7038df707da38a453b8c25058e1b242d682fb1b7e32640e0859b0e9a36cc15e83891002371c34287eb056e03c401d8a751222197402d81091c0e2a044a08a7b075e37dc6d58c0f0af229e4656829d0ee2001c672869f19da288c3aa8a4707c61d6c43b86ab058e0bec6128a770d9216b40e088010d0a36fc6d98dc7037216642cd874d057a0e2464c8905123a178c06a83ed1c5204ac125807f103639ec46e8e9d022d03c667c8e9d026a20240788a7b075e32646fb8dfb03be348c0804109950221bc0b685f880ff29d401d8a81148e0a8c7038a7b075e37dc6d58a79000e09c446188010d0a168c71487eb056e24640948e691d3a0ebc13888c31bee200434287eb02a204cc404405b94f229d401d8a81148e016c3a7800710de12f40a2802d14f9016e53c86ab002600ec0a28dab181e15e4656829d0ee206e4672869f0b3233b453f8a750cba2a04523891114ee309416386c90bc60bec48e859b1c520f8c53d8df71b7e0e643a68e9d00fe3a745408a7714ea36fc5238df714f638a43ed814514fe0b9c0bc84bb1cfa1974488818710ee134c02d81b1068a0c540208e69124e013c02586db05ca1b0c0a48cf90b3a0294084830c80ff16b40e08db31002371c0cd8e690696042c03f88208337381c53d83af0d0a168c3f582b71cfa29fc05281511d1a3a3c3588215101105e64fb89b10b5103c673d80f082a339bc10f825305720fb40d48e7d047504a60b4819b048a0a02085c1ab02f2042a04bc547012e0e841c8888702a104965a58522822f1fac404811682431fac08bc2b701e316041238a4b04a5) (q (ReplayFast.packedGroup 6 0x2a02046ca8110ee1d7c2984089801615fa042c52508a9019e2ec887701c1007e0098a788037023c044824080130024003401394ee001c00d800919ca18ec3aa80870fb6291c33580410016004c012801f19f206ec04c818d00ce32640b185e90e7e090422381db04fe36ac2de86030d3a16640ee86251c0e193c40783af1a4615bc41c859b0f6e36fc04286b310461a146fb88bf0642122c3d882071c5239a415b816d0295006e3aa8009010e1f6c523866b0082002c0098025003e33e404d8e8d031a019c0b185e90482023c13f8dab0036180c312880f1a4636fc70383af0c76339464c873f03b616f40ee864f0ade20e43db86b310461a140dd85990b3602146568163062237dc45f83211c16081c73482b70066309449f88cb10d615542e1822f04b2036c04680e31d22063c35181951cf624041e140678eaa291c04e40258a4e02c406a401f84d6058c120401b8012021c0b1851f01aa026c3fe868d0d39004e0128a7f09861d540058a47019e1d540038009004a18ec6728a7f1cfa007c00d886f1bee151c29e8cf9002629f473488e9075e381c1888d2300fa326465681dd1b5608dc612869f0d26193c49f88ed1072232c2cd880110d626ac03340cf94fe18e429e840301c2118c53e404185261ed2012ca7f05ce001c0048a7f02e6130c0678451148e100c04387550016035404d82930ef1002e5118b33144a39f40038e07004a36fc7148d2301ea29f47348a7b1bee0ebc53c8cad0012339453b8c25046e01f40878c990d3e1a4c355893f11da051435688191356016c2c487eb10fe16d4005801b003e23a4078815e8017288c73e80f51cd238a45128a47004a29f453d83af1c0e37dc0038a79001233946918cad046e29fc0058c25021e1a4c34f88ed0d5a26ac2c48dbf166629dc03e86ab193224fc0a2881900b61fac43f85b50ef2130c1738a1f142e15240a88093020605b40c7804102fa065406d8e8d1d1e1f4411484731352131c4af8c1110d61f3c32485ab119503d653c800b14460d2c53f40d186460c94108404187ba0344375804b00820cdc32c408194fa0b9c0b481d7010206042188435059629ea040c08102ce1d0407a400b94f232b40038009184a339411b810f0d3e002c69188ec81231aac1394047927e0a7c64c85ad1821002e512802514f60ebc7038df71446001c0048ce5001608dc2a48a7f05ce040c2828c25021e1a7c15586ad135636fc6d5874d14ee048418083371c5239f45998d2300fa3264355893f102a04d4359815d1ba60244184804682cf236c03184e680b3076c34f85bd00b218820b2c023003e07fc13b410394fe12ec20583b481db309453b8ce5028a20e414f81031375027e53d842b02d217da03eca47013901a6158864f11663394034823880f707240dc84e119ca076a02fc0370a2500ee1d78e070af200ec3b881b9054a167c4d58c9900fa23b43a6815d0d66017c0e0403f895600fa035ca7d0a4e271202fc05f00d30024655406780b604ac1508207033d01866d58800805f29f414785a0805714641744025944629fc25c89d913be01ec01287d90cd629da012c549144629fc17380070346019c03d802513b2277c0308007006e0c0c148809f00d200ac2ed80ed012a00bc18b402b800e00dc148806900550186511806114fe28944e689dd0a92101c0c0800703460a4453f82e708b201ac0b2847309fe137c0b3409f810e29ea034c7770fad00ae07c8051005e0c5a012c007052229fc067816300d2137427e83e9081e00ac04f802503a9059e2b88167047901ee5118a7f0002199a034c21d000e01ec06784dd0131019e59989d9013a29da030ca2314fe289417389d913be001c2a481a301020a4403084ff09ee137c034806f0fc20e3c07a866680c30204173806700c203d4000866681eb0c0c3ec866d01e9049e43f812680ff24ec45f807e8347002453c419b8fd605b40d1407f80fe074c0cd410190fe16d404b818f02ee036c0808e8d1d1e1ac435186ed0585049e07786a3024d064e0778127824e064a0d4c05b14f5066e2c487eb0b6221fc04b819a834716040d4419f8b62067a046c08d034506a606d86a3011a3a440d1c7f3031d067e049887f02bf057c0c7419b81b6064e0bb818f850e292c0c9417d9b5604aa0bdc0db02020fb473e86a282f324fc0a2407994fa12ac0b480790d3105b670383af117105761d78e071046016c3f582b7117e05720a5c2590295057670587dd02ba292c0a8414b82ba052c73d8335041d05462c085b5012605440c9415f81b606520a5c221029505762c085b501260a1c0a8c195029b036c080812f0d45052e04980db04c1052643f80da825f04bc735400b846e002a0a2c815026b1f9409a41379a461ffc09ac79b0ef504ce07d811510b904a60e98128825713142c541299bee22fa03fc3af00fd04860d78120824f3a4407f412594f232b435584b482470ce43fa4121948e0bf208dc579053a29e2087ca790eca0b12085ce97033d042674b817a82033a5c4cb40ff9d2e1222078ce95033d03be74a817a81c73a5419940db9d2a265a062ce711d01029673785d0812f3a740be40939d3a06a2046ce9d0b0502164b485a280ff0a2c2d2407d818a220a03bc0ef14e9011e1538a78807701f453c4013803e006c53f817305ed001e0038a4b002607d2003c047000e) (ReplayFast.packedGroup 6 0x1a7c476859b135616246df874d184a24ec05680730d661fac45f803302da096406d8096800b00440038a7b0672047428e8627059a021c05c8913005e26cc10481b11b560a9405e80cd19f20ebc7038021003a23a407d8005004637dc0158e69032a32b46728e291b7e141c23d89ab0772162403f8a79097e0c0c414807a80ff04640a9811b0b7a193c47688390e9a1acc45f812902da1fac12c822101b6025a008ca7b000e04743958a790342021c53b866b0a3a021453d833914ee18bc3ed8a790cd6136425f800714f614740088303016e1f4c05a80be8023001c53b862f0fb619ac53d811d010e1474341802f019228ac4928023004206c46d582a50a0e36fc148872b07d613c44388113149600440358cf9030a055c2038e7b0cd600bc010801d11d203ec6fb8a7b005639a40ca8cad023a3394714811b0d3e193c476874d00fe1acc41c877b0b3a08fc2e08198810b29fc20380710d0602142788a4b028e0672042ca7f05ba101c31787db14f219ac26c84bf060604fc1aa80c1010901c653c84bf14f608141a08203149607c201ac035000d00ae003811d14f629e4395802b0a0a01c20aac3fd02a903de4de860e81e303dc43f86df01e1055620381a2829b001c08e82910226080c53b40a59cfa0292062c5810b6a0534049401185fe0042054c11d052229ec0438339033624e407e81670a7202a406241499496047471480ed10321a143f582b70292068a0a3ca4b0c9903e629480f882831d34672881505ae06a2082c259057205ec049402f823a29f40a08105000e00ac0a3802e8283050453d41498932004430d4141828229f4003811d072d050653c821b043a29f41fe81410eae292c04e8a7682830f3c0ac410d843613d41e782ba818b1b7406241058522001a081c1d314f5037673d8126818b29ec08280de815b32b40878c9914f232b43558178814b16d406240a1857e29f473483ed057202940c940818a3a1c4203dc0b713020432039ce07075a1a12035c1750f92121a034c51d0141018e0a0844e80c329f400483f514f6149c34c845d038201ac003829102d2021c120806300e612ac0cb81a103ee02b40aa8061040a040c1a180dd0aed018653e834b000e00246d58ce519321cfc0ed81b91a460a9453d808705220a0c67c83f506420e5c0e0807b0b7a23b42cd80ad0a4e1a640d084ab1bee05c47148e6b0d5601a441c806100ba162453b8203035202043f58443029102b6003800914fa1464208802b015900be0178a7a815b29f40b4800706961684056843a80f3068403c41c1800e0e5453e41bb8fd60a840d141138432044c1288a7a834739ec53f8a7d1cd20fb40844129904604a20bbc00b00ce06ea0a4ce6b14fa29fc73e8335021103c62d880f080bb37dc53d83af00b901ee53e8d0d0e32088c03d41318866068a097c8cf048608ac0984083840a020a085cd23107103fe00580e281b329ec043828d01b20f1c1b1404b80960114144816e81df0a440fc88f0818b03140c980ef025e08b407f41098b62052404940f181b6024a037c06f06bd03be0bb81090215025e0bb80ef01e1024e0bb8097012500ee01d800681db046c07641bf87e629d2012c51d004a2a0202fc05f14e900be0178006837b079c0b841bb80160c120dbc205036d02360b8808c80630c040184091801202420dbc2cd06cd063e34f86930f550216042845882ef05dc0c741b1995a29e40048738832b32b453c800919ca08da0bbc195000205da00fc01f1501019e0338a80824f0004093400b80162a020c9c00103250406000810080ff000403f407d80fa2a02084c0010211025e000809681df000407741238002048a0abc00102ad033600080cc835714cc54041a780021eba0d2c00105dd068e2968a80833f0fec540419d80020fc20cdc001063d059e000872e82c300041d4415f85da2a020a8c0010c89052e00085f4826b0004285413390ea2a02090c8771501029e4a08a8081330004281407b8a4e1cb2020c7db0c521e22009c09912e1000653d8007014e29e4009800914ee1d543ed8a4705da381c7148dab075e19ac02081211b7e37dc6728c250eca076c67c807b00160004691807d054a326435581070f82193c47686ad0e9a26ac16b805b0fd60adc1378a7d1cd2052c73d8a7f10fe16d41f6813314f212fc00084fd0f62125a099c93909ca258409986b3026a32b449f414b8c9a0aba08fca770c4a047c3c440b3902602ca05cc0b906c5051e53e851907fa05840d2807880df0264037413394f637dc02d88bf0335029e003811d14f6021c28e8219148e067414889190e56092c3fb814706060c0415d8683014e13c40994147823a086453d80870a3a233c1348291123211141258001051a29e40d08a7705da197c25880d482670f7432f4079800e0a4403c411d8346001a086c04f028d00c60d3803081f30a440d084490219034e0f7817f0bde29da028c1fb01a50126024805101f102be20780ae817302e408e410390de2a0207ac0df150229ec012842f06c5038e5408755011210bc40140df94f6147419c836281ab0f4c2ab401580123394612810f0c9e1aac0764011948e292c5408011002a10b43df8a7881a710a40e8406f86c61abc0378728819f2004067893a8123339404840cf8266230a058ca770c4a1282047c0a901a6037c54540898112))) (q (ReplayFast.packedGroup 6 0x760178011019200bc1dc800512be001c31d871902ea29ec0438a7b0672007400888130a3a29e40178807018e089c104804f0da21e4425f818906ee1ec40d2401d802229ec28e88c902720d8c4898208802b001c25680050e3229e401789b301f10046002811d14f632b467280cd19f230943b280590022348c4764011802229ec08e851d003a048c0d88dab195a033467c8ce5000a30943b280590b320ebc7038df7005639a4714859b100226ac02d81ba8023348c08e8a7b0a3a007419c80270132100c0038011005e008c4d9812314fe033467c8ce5195a3094087864f010e00140158a79002a20e46088d0f10ba03ac001812e804f008c53d811d0a3a00740918a7f0362001c0088dab195a033467c8ce5000a30943b280590b32043c3278913075e381c6fb802b1cd229e40178e290eae184c691859b135616240d187eb00b6200400a88391822257c4038026804729ec08e851d003a048c0d88dab195a033467c8ce5000a30943b280590b32043c32783af1c0e37dc0158e6914f238a464c86ab127e09cc2cd89ab0b12008c02d87eb0345008e6568a7b023a033467c8ce5000a30943b28059021e193c53c86ab193224fc13988cb1b5637dc4008d230ef5007653d811d019a33e46728cad184a043c32780050eca016453b87db0cd6001c6d583af1c0e37dc0158e69032a29e40178e291496348c6df818f11da1d344d582d70b12016c3f5801d0eae26f407b84cb19321acc0d786ab127e179c465886b025605b412c82b90126040415a80da803b38a453d8d231b7e04740668cf919ca32b4612810f0c9e37dc6d580050eca0164476874d05ae016c3f5802b1cd20ebc7038195031e26ac2c48afb034e068a008c02b1cd238a453d83af1c0e37dc08e8ce5032a32b40088c110236348c34980cd19f200142bc805911da36ac2cd89ab0b12001c28e8a7914ee00543ed880100b61fac0258e2914f637dc6d58cad023a033467c8ce5000a0044608857900b2348c476800714f20054400805b0fd600ac73483af1c0e065408d86930b3626ac2c480870a3a0ce41b1839b073e06d40178c9901f203f411c84a7004614f429c8a7f1cf6035c1f685b10039008e0158e691c5229ec1d78e071bee04746728195195a0044608811b1a461a4c0668cf9000a15e402c88ed1b56166c4d58589000e29e400a880100b61fac28e8339036a03e40aa84a701fa068411f8c99184a021c1b1839f042600bc0b081350bce158c4358143098a04ac112816d02020394011404b83460554019c1230fd2069a011c0a11cf900460088a7b023a001c043851d06720d8c1cd83a3073e1ad416681b5000a00ac53c802f004629fc01987570ea21d4c09f81a5131614e407c894d00d212b4214860d02d6046441f80550a9a19e433e85ff0ab229da019ca7b000e021c0118a7f00221ad4166802714f6047406680050a3a0ce401981a50a721524003808706c60e6c1cf81b514f203e40d0852901fa233c2538429011e01540694033805e008c53f83ed1cf636ac0088a7b023a001c04386b5059a001428e8339036a084c0668cf9075e381c6fb802b1cd206c46568a7919ca38a469182a5184a1d9402c88ed0b3626ac2c485b1004e326430781a1127e20042f388cb00b621ac3f5801d82560072013ca77005e14ac1dc809d07ca23d4477862906a619dc300402394ee29ec20381a7043608743ab851d0246292c32e8011000e021c19c836307360e7c35a82cd036a001453c87db013a190407c8681004612b424582e7009620f4368834c8047047453d80870a3a0a4404d816314f206842b18561097605cc2488a7703c205942598050803b05b409340119b7e29ec08e8007010e147419c8363073e00140da8213019a33e41d78e071bee00ac7348195195a29e46728e291b562cf44888c110af2046c02c864f1a46063c47689ab0e9a162416b805b0fd6004414880068023008c00e8757043a1ec4008811d1c5229ec69180cd19f23394656811b0c9e37dc6df80050af20164476874d05ae016c3f5802b1cd20ebc7038195031e26ac2c4853d0345004601383dd07b2004453b8c2501da2394265809d035e326407c823f0bce03f4253886b028605f435c816d01ca096405080a4804f047410e8e2914f6348c0668cf919ca32b408d864f1bee36fc002857900b223b43a682d700b61fac015802705ce068a013ca79097e29ec066838d004e028c06140239c5229ec4888d23023a033467c8ce5195a046c3278df71b7e36ac002857900b223b43a682d700b61fac0158e69075e381c0ca818f1356162453c84bf0a3a0ce40da8007010e00bc357804d00de03cc474885d031a006c04d821d006620e43598a77004619ac3ed88df0162203c45f81bf02da02bc06e4023823a29ec28e8007010e0ce4488804d00361adc03787b1043a1d5c0c680770d5e348c6088b3d1b7e00140da821306c6033453c8a770cd61f6c00888e1137a03e40df820b095a235c30183bb09ae1894212401d94f6047400380870a3a0ce41b1800514f20694009836d06de0642008ca770cd629ec1d78e071bee04746728cad023606540c789ab019a33e4002857900b223b432780070a3a1ecc277812302910016691802f0042007447480fb0046047453d8df7005639a40d8819519ca38a40088e07075e36ac152800503ba) (q (ReplayFast.packedGroup 6 0x1aac714881b0a0e26ac2c48cad008e2054048874d1276016c3f5810502da22fc09b86b28007304406582670122166c3a689ab0006001c53b802b1c0e0ebc6fb8dab0012339464c873f03b606cc61281070d3e166409d80cb04ce02442cd89ab097e00440058015085e06843558e290742348c09b8141024a1fac09582b702da03140828e7b1cfa39a41fa8025002600fc25587d300ba00e403682cd12b620fa001c917103639a449d858900b61fac082816d117e1acc69181448003001c008800b002a10bc04381a10002001c0048a7700560684008800b002a10bc0438291013e39a409d8df7075e339464c873f03b606cc6d58c25020e1a7c2cc8e070d5638a400180070022002c00a842f009e021c0d082ff001a0e8402a81b700b22534019400d800e12fc17f891103420a4400a8011030203e402284ad05c2062443486d1009207ac032843f0aea1a0433240039822032c13380910b3626ac2c48d23026e0494400806e800300040068185001e008c03280670aea0e8416c82cd01f200f425684af0006244425f850503d600c40c4843f0da2009a001c007007a00d40438291037e04f404a8029041a0622000c00714ee0684008800b002a10bc0438291013e04ec027801d0fb60004003800914ee00ac0d080110016005421780870522027c734813b1bee013c6128e29193236ac67280190e320e8404181b500aa03d40db80d90462100c02c8a7f1cfa0b4c415856705ce13ec67c8dbf00d23044026894d0d8e0d3c2a1802e8003060407c8529000603bc25684af02b605bc0398025002603d41ae839f07360b3400085ff0c4a00dc4a6891900d500de0038037000606840048291001604f402f80570836144409781110f1d01ce73e8009103637dc00a800b0022013c00e8a7700560ebc6728c990e7e076c0d98dab184a041c34f85991c0e1aac7148dbf0a0e26ac6568047102a0142038ce07075e26ac2c4874d017633e438c88cb0216033c02d87eb020a05b40be8d2310d501be095805b040e05b408240518d56002467280910e9a014409b86b280d31cfc0ed81070d3e193c2b7874d1c0e0ebc0d985990b3626ac2c484d10216033c0d486b30fd603c40284001800204c2033c00101fd01960008176803f000400f40638002023202ec001011101660008066808f00040238a8080ab0004071400b8002002a01dc0010075014e000807c80a300040ae404f80020382026c0010355012e000819e806700041ed8a80805f000419e402b8002057a011c00102590076000813280370004090401580020bc2009c001014d00460008170800b148c000c00114f632b408e8ce5019a33e4327811a800329ec19c802f000a004c1dc80111456147453b80010e060b8c0d2838706ee0e0c00a84530035000653b866b0022249431787db0a1e00143748a7b06720474066802f00260ee4515851d005600040088a7b067200bc002801307720e1c1bb8383002a114c00d4001834a1d5c4de84b3023e180c52081350296060c20181851026114c45e80b30466053c24685e105520004302401b94ee19ac00889250c5e1f6c287804f14f6147453c84bf000e0c5412e83030e4d0056008837714f60ce4002851d005e001c4d9825d0f061f4a009ca7714fe00143ed840714f6147401940059b56001c00e8051003a0474003829114f61cac0438dbf002a33940ca81dd0d3e15bc6d5874d03620aac3568a79034200446fb802b1cd238a4203802300960efc525814d1a4633e441c82d700ba004c3ab84e3000a006c53c86ab193237dc656811d19ca040c09582ce803716243f5804d0cd629da002c40714f212fc0d08011000a047453d851d0302026c251801b092229dc34681e306d6098a028c051000a047453d851d04321f9a028c02b1cd238a40d8811d19ca06540ee869f002a15bc15586ad1bee0144400805d0b12014c6df8015023a33940ca81dd0d3e15bc3a6805502161aca02accf91bee1e7c081858b023a29e43558c99195a3394691886b119624fc61240538fd6068a028c0150215013653c81a114f60474395840700960efc009810d0eae292c1d08a7b010e004428e802b1cd200bc3c884f1105629dc37481170dbe39f408440138ac6129c08e829114f6021c002851d119e0204009827d030209e436e877306c5012e53d87b10602122c0a84023880e04741488a7b0e56021c53c84bf03420044002851d07ce03e40de806d0f62141400987e1068201d43c880aa803b00ac7348e2903620474672819503ba1a7c00a856f05561ab46df8dab0e9a37dc08a893b00ba162448c8cf9000e29e425f81a1011629ec39586ab193200446568a77184a24fc08588cb0d6622fc08187eb02aa01c4691886b0aaa100400e80231cfa0312013c6811079008e0bf801114f61474515844b05c6069200ec02b03450056008800514f629e438c885d000e018c0138015003a008c53f402781f2068407e8037094e179c25f806503d603442b180a88047101c53d851d0246069c5258757013a29da00ec01d030e19bc53c800510ba011425f8a7b0672004428e802314f2001442e8045097e29ec19c802f12be264400888131456001c0438d0d1a1e09ec247851d00a60cc41968329044e15ac45280df078e03541c98695034a29dc0e181ad02220b8a011c1890f6206941c38383062d) (ReplayFast.packedGroup 4 0xa79000200540298a76800300043358a768003001c0048291002a002c0088a7714f6021c000801b00c6013c002840314fa11dc03c8169050617540204001800e00246728c990e7e076c0d98dab184a041c34f859914ee00ac70387db03420a4471480150016021c1d7800d000e00540058011085e007c000801714ee00ac70383af1bee007c0048ce519321cfc0ed81b31b563094083869f0b3200040108507135636fc07d86ab1c5239a42c48003195a24fc048874d1276016c3f5810502da22fc09b86b2801b29f4030832102d2149c1418a7f1cf6348c1208cf909ca23b4327859b1bee26ac0068043195a1aa449f818b1b7e203c028400d800e0024148832114ee22141cb802b184a1aac7148dab0022012c0168dbf1822258401d40038012326461281070d56339440a8cad127d00060038df714ee00ac1d7800919ca326439f81db036636ac61281070d3e166470386ab1c5204ec00089131b7e000c0038dbf027637dc00a800b0022013c00e800919ca326439f81db036636ac61281070d3e166453b802b03421aac71480e701d200fc734800d0e3202ec67c864f0ade166c0388cad008d00360038009034200fc7348dbf027637dc00a800b0022013c00e8a7700560ebc6728c990e7e076c0d98dab184a041c34f85991c0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008106000088040000000000000000800048090000420200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008106000088040000000000000000800048090000420200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008106000088040000000000000000800048090000420200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 58, 76, 79, 87, 90, 107, 174, 183, 187, 205, 206, 212, 219, 234] 0x40008106000088040000000000000000800048090000420200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j16.mp hpred)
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
