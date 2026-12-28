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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaae32e8a4711f90aa653c84bf03d50a9e74684651d1d0a96771814d1dc90a863af875d02610a7e12b89e6851f1d6c3ac8130851b29d43e586510d0507c60f88a78820b0414098428195020864140428994ea1f2c1334287901627ec4b042818a32142213ec9b314f909d643a813084e71d54540426f8a0a2a02133ca7512221974341425d940227a212dc3a1073a04ca0f5c1eb14f1095e4a6894f026109563438a7484a7247c4918a8c849f23041274251921624145464115822a225c127c8c5026908fe3458a74847b1504280423b901226444b142398a0208de1a28343025d04564498115112d08d61a0833f025d08ce7828f14831306246b7422f831235b2116c1891ad508ae0c48d68845306246b3415182a23222113c151190d08960a88c84842f0544641420f82a232020afc15f18f508160af8c788407057c63b420182be31d20ffc15f18e505ce0b98c5c83e705cc62d41e582e631620efc17318ad07760b98c5483b3002c62641c9831a2fd20e3c18d17e5070e0c68bf0838306345f741bf82ea2f4a0c2c185178506f60c28bc0830f061c5da4191830e2eca0b7cba5032205bc5cb41b983222e4a0dbca730bbd06ce53985dc836329cc2ed419f94de173a0cdc4b905ce0c520ccc6d10da62a320cbc8071322209a033c067025d065609c860d10ca180a0c7cd8105d2360a0c4cd63000235920c1c7910f261e543cb813510a22154546418183ce29e20bfcbcb179a18620b9cc51027a314a0afcc6f18e2056653c817f0e0e29fa0a9cc5f158e31820a8cc7d028e31fa068cc3d1876303c55f8c108017002c61b8c2480170654068818d17ee062c5f4818917b206145e4815902a6057c0b9818102a2002c7898f1116b1002e0058b6682a305445ba418183022dfa0b9c1731719057e0af8b9c82a7054c5d6415983062eea068c18d031605d40c28187181630345fd8bf517ca2f9c5ee8bd517862ed40c7816f02b22e545cb8b91170a03445c1418f974a2e840c74195831a062c0ba8c211846303c6088193180e2fd45f38bd317962ab45e641939822303c5fc8abb17f506460c88b81026e2e0a0c8c1591709063e34f8a76831b2fac09f8bec831705d40c48bd682eb062c0c6817502de05645d38ba917422e545cb8b91170a033c5c1418d830e2eda0c5c185178906260c4818703062ee20c4c185178d061e5d78003176106165de8139177d060e0a981751755054e0af81531735057e0b9815f171505ce0c0817316f906060c081831e223c3c5ab418380162d920c0c15116e505d60a9816f1731054e0af81531711057e0b9815f16f505ce0b981751e1e3c345aa417580162d8a0b9c15116e105be0a98159170d054e0af815316f1057e0af816f1e1a3c2c5a9416f80162d820afc15116dd05660a98b7702b2057c7848f07169d057e0058b5c82b305445b5415382a605647858f0916a105660058b5e82a72db40a8ca7116d1002e5368b5a80130024581800a829f0024580800a829b002457f800a8297002457e800a82930024579800a800f0024570800a800b001454e8006828f001454d8006827f001454c80068007001454b80068003000454a8002827b00045498002827300045488002826f00045478002826b29cc5378a88826729c45368a86826329bc5398a84825f29b45388a82825b297c005412b94ae002a094ca370015049e519800a824b28c40054123938e002a090c9390015047e49b800a823b2094003411b9046001a08cc821000d045e40f8006822b207400341139036001a088c7f50005043e3888006821b1c3c003410b8e1a001a084c709000d041e3788002820b1bb400141038dd6000a080c64b000d03fe324800681fb191c00340fb8c8a001a07bc643000d03c6320800681d718fc00340e98c7a001a073c63b000d039631c800681c717dc00340e18bea001a06fc5f3000d03762f8800681b717b400340d98bd6001a06bc5b5000503562d8800281a716bc00140d18b5a000a067c5ab0005033600385a90009032600385a70009031e00385a50009031600385a30009030e00385a100090306003859f000902fe001859b000102f60018597000102e60018595000102de0018593000102d62ae80088167156400440b18aae0022057c4cb001102b61f7800881570bf400240a985f60012053c2f90009029617b800481470bd400240a185e6001204fc2ef0009026e176800481330bac002409585860002049c2bb0001024615c8000811f0adc000408d855e0022041c2ad001101e60cc800480ef065c0024075832a0012039c193000901c60c8800480df0634002406d83160012035c189000901a60c3800480cf05440004065829e0002031c1490001018605c800480bf02dc002405d816a001202dc0b300090166058800480af02bc0024055815a0012029c0ab000901460548004809b029c002404980e60002023c0710001010e0368000808301ac000403d80c6001201dc061000900ce02e80048063016c002402f80b20012016c057000900ae0298004805301440024027805e0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8b41c48e4c845b052472c422b84560e24724422b82923952112c2250456063c6c6422b8732366a112c38b1b51085e10b8225031e362a112c3991b31085e1c58da68407080c10b818f1b11085e1cc8d9684070e2c6d242018402080c0c78d8684070e646ca42018716368a0c4c18904020ee46a94201875e35820efc22f03be0ee46a841df875e357a0e0c22d03820ee46a741c1875e35720dec22b037a0ee46a641bd875e356a0dcc1b9044a061c6338202837306a464941918322085c10081df18c906460d48c9082ff07041c1817f037a06440dc83b68807103453f8403128e29f222aceb309823ad211cca810a7a08e20aac13d035605dc0aa44538272181c30144518272183c30143fb94fe14f41b642c580020b121bec13d07f605740aa4365948e0e6a1a3c13906f90cf6135816306ca0d82175c13d05d50cd64c6898f067a0cd2160ca750caa0b02159c139056508f654083470479065e0028196829712d40a58467064a133a02fc66f0e9a0652028c05100be0e42227ca750d0a2c3411f444d91f22c7c480444b839e2b0c0e840bb827e02ea224c5091501111e2808a80888b142c5404443889e29fa003c0070fd510fe00087f6887b258c53e443b930a29fa0a6c14d147510e64c48a7e829f053c2be40f381e629d221bc68314e910d63428a74886704fc3264431886e29f2217c13d02a910b60a3871681db03b453a40ef81de29d207ac0f514e910a621f8a7c884f10ec53e4425887229f2211c43d14f9108622c8a7e883f052c26741e983d229e220ec13d0de50ad600382b48837259453e441992ce29f220bc96914f90fe60a78a528013002453043f393ce2a021f8c95f14f90fbe4f88a8087db27b454043eb93d22a021f4c50315010f9e35c8a7687cb04e430143e38d7a29da1f0c6b314ed0dae35b8a7683cb00242c241c394fa26cc1b58342830f07940e18c45188e034453b8c25185630540c38bf90cda2fea0e1c1c318490f7e17f8301025d0f6e5408a230eaa0dda0baca7f0a8e29fc0be817487af23dc59e88fc850f0a1c53e43d5880204ba1e8c8cd11a62a321dbc3b71745070e0e18c2e85f70bec76c43cf85f63b5a0bfc17f179d0e0e1c18bde879b091c564824a8797059c03c8248879334343cc8d0e878b385c4638e18878734343cf8d0e8783244417e88f9105604c21dfc8450b9a00e453a43bd860623e21dccd490326351a1cfcd1b1a1a2b7c687439b8cd61eba1b6c2e708b107be0f78a7883b305e453c41c7897e068425141bf8b8220fa0c9c7e114ed063631786b282230444540418b81be038c41e417589860db20b9c1370b6d057e43288610261054e1cf839b151505466e983311ba9032e47d8b4111ed002e0a983b902a2057c0c28c6d02e6071c0df800b02ea062c0c68c4d189e064c0ec8bfb17f230f461d8bcb179a032c33a8a7483b32f4c5f381d917f630f45ee868f14ed07665fa8be317e6302460e8c25186506fe0df8c0303b2034460c41c783b203440e38c1d186a002c62743b98352325a0a9cca9194e0ee40a98c98877306146348205044e07ce0d48c94830b07cc1dc81c3186a06140e38c1e8773312c0e18c2f1849070e0c28c1b1832064c0c3c16f17fd06160b781bf180905be0e183b9077a06140c383b702dd0ef60bf8bd087730e0c5f043b794f22e840278b9e875f35540038d568733363c0028d90871736741818d9e871339141ee8e46870f0e1c53e8eab136a3aa21c3cea9095a3aaa17dc2fb1daa0dd476942fb85f62a021c2cef5029e3bda0e4cefd00123bfa0e3c1bf181207241c1818b17c906fe0e3838502fe06fa1c2c38317c505fe5e5817f14ea02245e641a9991606a464642859a1a0a14687438397b60b3c5ee4381987630f437086db02690dfe41589110b7e20fa162c2e105fe0b121bec86b0c16180a1bdca7d12ca2cec4b34097812e04ca1bbca8113ce2d0c4f743758a360dce1b58a7c86e3141c540436f871a027c1c9436d85ce113a1b5c9ff0a3e2a021b4c6c302690d9e3448a7486cb2abc12443638342058c0fa81d286c309ac0b1824a86bf1184231813286bb1054209812e86a7129c2578a8a86a30f7418f434f909e216409a434b9016242443189fb1125039e53b86b701ce1aca1a1c96114f90d061368132867f0a5c3d8433d8dba1b7c54643359326263c4c68991026a1b5c36c8a8c86673a344ca8e8e8643234446b8134861f23fc5908900861b0914554824886170c0c24e4309893e2bac24c42c18c161a0a0f3ca79058212fc154831503ce026c035813284eb21dc13a43078ea61d44182c82902610bf643a882911f10bee7698ed514050be63ed87550f690bde53f84b9093907b656581ec85eb331466d42f39a1a09c468742f1880e0bbe25c849685730fdc15c42ed880e12ec24b42eb8dee1bca172c49715ee126a171cebd02963afa16cce170746386216bce8d1d1e266c4ce813485ab04d4402889a85a70ce428242d18672141a167c63114ed0b366f88e02829339440a48e52857f3b7c15f42cb880e1402164caef0a110b1e1fe85028587197452387b4858312fc18c42a5854a3ba215fc2a51dcd0af64c7898d15190aee50e8a1515190ae628b850a8223142c56d8500820b044408242b78f261e32159c64f0c050ac628e82af8432141a156c51d0a0d0a06540853f0501)) (q (ReplayFast.packedGroup 6 0x5ac630417f82fe168c53a85cd0465178677981c88bbf199431483e48bbb29fc17385db8972110a01ac035095617660b481cc8baf185446b889085732a0429e82b88ba726ac4d481348b9f0b3c31783908b970f7449283968abb157453e45bb8cca19a4098458d921216322dcc3e701b60f8208dca7d026a148c403811b108d16de53a86c30b8a15b458584348adb15b453a45b5961a226a159c629056512b64da84ad14f9044e4208113107d16ce36686cb151901de03b81328afb37b47008e0f0af916c62558a7c8b0b161442345af8c5e1e3a2d6c327026516ae74384c90aee16a674a8e97054e39ec74045a78ff210fa2d2c0870b21064668687a31a1d05be314878281a305bc06881908b4708cc01c817e81df36cc6e3402f81e603bc028802f0265168674689ab1d1d167e65f81fd1981167670b83b31c31166e09984e70b3300dc2ac45979cde3a021e6c08104f20f322cacce519d9164e173853d072d16460b48242864334343d28d0e81d7385c1908e1881cb03ac07288968b1f05a421141098f1204243c140fb913603ec449458d901a03822c5ce39123238ea2c4cd71101a35ca2bec4a909aa12c471884b3045a15f22c3c2cf0719160e3c885828b0b2c24422455b8dfa264c1f841418f26156a09dcc3d187604ec0a081328b071e5c54645819c1e38822bfc4b9094115f625b8e650aee15ee73985799d0a3a522bbc3b707120a9423181f3057e089a2bac795026915ce6768d008ae3185444e40e394ea1714420856501c62c2c1b3456f8c120f92087c343021e105a16ac80b01c320fc0708846822b0454127861505a915b62e286c306cd15ae2558308838f12ac0e345699016283c449452b8b9226cc41f43738a560dca2b3c6150a51159607180e10869157e53e85050a45157637e89ab07e1156e381878a824b04945464559839e2b140ea4145950215040884143828a050c54545579502150415845558f5e2ca43da455385261ed22a8c1a5025d0dae3ec87df0579039e073836b01c614122a7c7350e5e0dea2a6c71b0e3204c22a5c6250f3a1e1207fc0ff0202001a2a2c5c102e5150e0ad853b82f210ba29bc15b033a10ba29ac60d141e14a2299c66b14ea1f1436086111222095207ec0e901fa0f9a296ca7d141e202c21e42eb8e320baa294c80b099d14963358a75121a184c36087cb04a90ade38182b68a4729f420b8419100e148637e81348a3f241c48782bc8a37250c4a281308a1f1ffc21f450b8c4a1e54284c78d164e1e22283c295151514164c889930269140e31084528a03100c1fa840714fa27f41f5408b81160ffe30c8a7483db29e40f681ea87ab0ffc1ea44fb944629fa14ec29d05462a2a15cc2b9150113d6540851d043a0dc2158c2b1150113be3ec87bd0f690a6e14d87b489db05dc21744eb8822103c09744e983962b440e644e783ea07e409944e18522056c0e644db8cc60f9226cc949129604c226ace211c460b6470584d19bea37ea267c909112513367368e7e8457398471e822a8997386c715446d9bf23832230cdf91c11117e6eb8dea88bb36bc6e143af9b5e37221c5c3af071511666898d26841f083c67e43b999d233f21cccce91a0507fe0ff8cda835306a465b4229993a32da100c1a9196106f664e8cb0831f063c1dc8dd8831f063c1cc8dc4831f063c0de8201045235e20c7c18f1b6106f622c81bd08c234fa22cc45708be34a222bc40d08ba3452206c20f08b233fa107c20f08ae33aa107c1ff081a33720ffc1dd041e331a0eec1a903fe32ca0d4c1dd0352327a1c3c3dd12550e1652785e285f7293446d416f82de11b20c8c16f185606441c38c4283bb05bc0ee838518590b8e17182fa88cf0b8c23343b7876e119a264ce8b1d35131e7448e9a897b3a2c74c44b79d123a6225ace671cf112ce7338e76896338d411744a99c2a389a251ce131c4d126670a8e248927384c71244919be23812247cdcf1bc512266e88de2890b37446f2447f844a36ea0c4cd33031111f669a818888f7342c68f44799a12347a23bcd0b1a4111c66718cf48017002c669446f80163342236cc2b03b905be236816f180111b65fe8c1683933bb40e442279dd60722102ceed1de107ce7758ef0830b061465d41b9830a32e2005c185001632f20c3c1b91941061623681f3044e08140c3818518d511b60dc8ca488d706e465141c99dde0722152cee105490bee76882fa88cf3b3c17d43cf9d9a0f3a231cecb079d0b8e75382e2876f3a9417143899d420eda1c1ce9f070508be721822e845b390411641499c7e05241c48e4a8293052472b43b99b820e660c78dac844b35fc11242179afa085a101cd7b04050e2e6bb8200831f08a41c583991aea063c6c243998732364a1c5c38b1b4106266a2818883bf350c0ef41c19a8207021d7cd3d037908a62308229075e34ec1dc8d4a875f0ebc6ac44619a4a117e688845d99f61166673845799b21036661820f995e07fe0d48c9a83bb31040c841a9870e06a410781ff18c630fc0ee41a98352323a1c3cc29070b2ff4609417f972205fa119cb8f02fd072611981c9070a3bea0e4c1c91e0508ce1198387070a3be21c3c1c91e010b8e1718ebb070e3ac2171c2e31d890ede1db8eb9070e3aba1dbc2e31d850e0e1c18eb7070e3ab21c1c2e31d8108be11783891c9d08be0a48e5a845b) (ReplayFast.packedGroup 6 0x135c27284f909ee056c09e82750eaa18cc14987c5048602241e083e5059e18b4128428984a20b3c1f283c084a30e4c572839084270c0c01e40e581ca02d452584f309f2056c09e82751212069421782fd054227cc0458a7881cb135c27984f9042628044fd8a7d02c20c340728a4b0bfe29da072c1a509560a442178423006201b4072421389ae13cc4fd8a7d02c212ac21840e5814a04ca05ac0b513a6292c2fd40b58052292c27284f909ee13cc3aa81a502b610bc0ac80b510de277c072843b05d20e4453b82cf14f2055408bc7db0f0503960bc8a78816b10bc4f9808b14f101ae28b8a7c805301ac24684870052292c26b84f309f2056c072815b091a121c0148863027a292c26b84f309f217ec09880b50bfe29da072c86314ea24341de813d0782182c144834b14fa069410984ab085e186424e81590582130425c89d1139a10e201eca79008a12fc18c803d055102d643181a5085e02d4186806d07760a4430c808913f614a205ac90910c628042f4406b805213e427984d70ac61584243848d07fe27444f1815b149601ac0d58a7880d701ac431813d085e125453f8b4914fa094425285fb121204c405a880d022e1094055899d01ca01bc31a40b59212133c44d80890c1a090c12280b5011a0cfa128c4310846028c406806f133a266c0998003026a235c44a85770c2a02243038a7504a2090a31ac153026503960728452867f0ea454542518a9a0cfa035c863027a0694217806b05261ed40ec8a7f16921f743eb8a7d0956108c4cc899704a20b02035c8630c6a17ec098853514fa1864255806b03a518d61218249011201b41a58618858323e42fd813105260a4453a82c10c1620cc44945b18f8a185c21b43ff890e292c27984f902b61d54431890911f20c0c0d2842f14f2022c25f89f3093a27ec2d8408981120ffa30cca7d095600c430c84308bd314d43068a7d112612ac40684308bc7174c00181328a2f10f459184168a1f1d5451189f289f7000c1d68132892b0764217448d9052121c4318a4b121223e2243c66b14ed0b0e0bc8442849b26c44d68a8c82a7000c09a4029805212fc53c4083902a10fa014c0830052292c2b0856309ae13cc27c824d092a054a0b6c7c302c207aa0a9c48d02a61d3c3e282c30fb629da0a9c16d14ea00dc0a98517090e29da0b6c63504b605b4217448d8776056c53a82430526197417c8a76890f19ac17c43bb82b60ed6148824286a71974196c91111f10a5e414850e84d30cb45454153841a08440a9424d834a12720f5c2970485020e01485610ac6135c27984f9091a020a0b6c16d14f1020e0f584ad0956129c0ad842f02b2056c0a9828b04860934134808314fe05e453c41eb8c6a10bc12d816d14f1022e0bc84fa810729f44fe874f000625042af8a230bd229da014ca4b0ac2158c26b84f309f2022c2468487094e0ed42f18a7906a60eec043815b052629d40ea87c50052092404181ea877718d4217816d04b5020e0418152876b0ed432e82f914ed0ed60438a7486a707dc27383bb076a0d4a319c2f914ed16ae1a883d704cf19ac53b408b89e613e431b8a4b0116178c0d285b4811704f42d5808b010e29d4133865d0b9217343d88a79034618ca31bc21304b50a2653a85c9051118d60ab825a8b6b0a4c2da463383f2112a318c66b14ed16d60ad80308b571d7c4f2808714ea19741e045178f861f240e74213834a055c217816d14f104663368a7681c3211c07081190269082e65f8cc10416084c09943698d820da2038c24300e2091a27ac0ab02650b1e5408517058d0a7e5408a23053d08d65408235082a13d41ae4235950214742248445043608d227ac23509e9168e0688c248b17244c1ee89008afb051c09a45778b6a225222ac57708aa16aa2bbca7d08aa3a1c26485fd0aed08ce22a858b0b4637846f78ddb0af9061e1198cad14f232642cf8187196a3322315c4550aed12c62c584b08457168c2c5822a870711541c141498b160522235c23308d50e2e2c4838a8407162410142178b12085a23fc58908fd06e611981b8835308cc0c3417f82fe08cc0d4418584660612107c23302fe083a206c23302fe10320c7c17f046616240c78dea840305fc119820088af05fc11984571a4d07fe119817f03fd0776119817f03b90346119817f01a111c60058470876f11541db42e388aa0b8a233c45508cd0e2622a8388896b168c25a44b38b4612ca116c58b045908be2c58e37045d18862d18e628c3f168c732461d82f610ba018c1cd0062074a30dc3dd124a03d6173838c81e703d454f80f28c33028c099460f897e06b424b46059a1a0a0c687460395021d5451283f2855f2a042a082ae8c0330f43648c3a8bff1d5417c87db16521eba2fece951d2e0ccc73e8e808bf720ac2fcc90911f109b60d0849c84970204136824a8b4b05f40f745278a4e16922fbcdbf1bc217d66e385f39b5636ca2f8c5a30b1639ac53e8dbf1b6a371c6f08def1bfe383c7108e31045a399473985a91cde398c0a48e2d1c3a382c6fd8ded0bdf37746d5845c8b53115474385a90992119c1c485ed854a118c15f85e08bd71e14595878282df1f6c3a9816e8bd31e5431287868bcf265423a8a7e8bcb0f7418a45e38f96021c53a446f85d20d42005c23308de002c2cf8caa801706e400545a39cba100c72f423398be))) (q (q (ReplayFast.packedGroup 6 0x19a40c4418f8cd2063a2bec57d02651446288851503ed01be53f82e707f601bc221414f8a2a053a34dc23704dd1a561ee85cb00aa1192183c82b060d1a461fa868f89561272131c26304be0602023c17d08b501060208047071901561cb805507191a2e53a89170b9210da344c4bf05c91a1e6e685f684bb2a04431825c8d0b2a04523886f07e517866fd8e11095212c425b83b7054a178415f846307123a547428063045a1a0e71084d50d030f1470345959a360c6c1e485948bcf12342f381328cff19fc5a4867c8bc7179c2f1467f911622241f8467d911622241a14677924a19da33dce911d260ccc73584cc816b3a34747899d016916b66e98dd502a216b2135c26b15a60bc20ecc1d90eba121a33bc5bb026220ac47f46758f7e1f3454645e3891a178a2edca7f0bb612e4339c06f084119c625c845a8bb7176c53f450f948e143a13aca4704e919b66e9834f1ba919a669c82931a6d06160c28cad1969199e6f48de710cd02d674680b51d1d19961f88b490685198e36786d502690236121808d048916e6043829104862b64120457f80720a440ea44198c5e16e2135c4070afd07ee53e843d167210620fbc1fb03ee2a2a05dc60b07c90216099826b010a015c02d804d017519866ff8e951c1e3a14710822d00c5197e64c82291992332c2cf8cab037905b60af816c8013289c004464f8292193670e8e1f078a381c230464b810e090a324c335089d17562ea83148c8f175418c464594ea184c36083668b13218c2c4461f9a1a09fc687458993f60fba2a5ca810a32129223dca07029911de23d84771a1a343c6828adf19f103c621a80f1086d04960958124896b292c3d943ef95020fac59983ee86d7374c42b8dd481cf29dc1b580e6896725bc15e850512e6152a117c22f0969080e11784b28383070410141b9837233320c2c185199d12d630f84b4844b187c73a4217842e16241128dbc8c87085c6dc41e7842e36da01ec03d03cd18860618620887f204421f41d9966a076231bc9170c6d150e3a6860d09b5120e0ce8542847708ec53e40b5890602d21baca4b06ea273c1b8422988d608a2320c90d0ca623f21cfc747073d18fe52383528c7b28041f6463b944a0fb2204c409081604ba31cc74f07d518de30b86359016283c44e4633880e29fa116ce310459188653e85050dfa10f220ec6f9083910ee53f8991102610ea1cfc60d073d1866405852a896312c4259460985ce29fa303c33314fd17f626584e1151507fe0ee81ff05ea167c655404f809e29e2026c04d00a6091a2fcce1d02931884716814880bb24241de405b80b60184123405780ae017412345e994ea095458283668b6b1d4c3a88130803f008400f813b14ea180453b457b94fa39a47378e8709920edc15285e1057e118c2fe83888aef219c47c890c8a771f6c53b4517852613ce3d98b310f6113866e9832f1ba910fe28d87fb087d132e6ea832b1ba508ae265822a86f30de470344cf86a60c16415830489831ed43ed8a76894b2a041f48af1089112563d78b190f6d120632b86090e8e0e7a079c0f314e91196053813280b3090c02c8248887333e41e48d011a2d10961c4861f0af50cb6330832c83af00dc0fc81d68683240458d88f684d709ac1a043c394fa1bec1a1439f90e218b41f2433f9a1a343c1e187a7151909d63358274863734741cf8cf91a010b0648488630bf60bf4098427590de24941eb425386362b9418c421390c617e20c8c191064204d2108ca751222172421a420d90c605b648688f8806700cc01d80ec82a7084c47e4129841a084454540b588ca120453f81331336054a045ce211d2a38c4742822d00c7187c739402982b609d412984f709ca13cc26b8a4b005204a43aa80b509f2022c0318862811729f443182c107ae0f7409e808b02da02242fd813107ca0b3c316839281171ec42a6871d14f20cfc045842e8583069425584230902120c099803709c10aa63e389b107f10a26167825080c7094c03184f709ca00a43aa89fb14960f5c1ee89f30a1e29fc51282e7072d018e27284f3084a018c14489410bb90a260b08a7c84eb094c525890905f9094e3358a7683b30bf447c882b054104b6043834a825302d40148a4b09ae13cc27284f909ee1d540948a7d02c204a453a865d034a04b417c8a76825b10bc53e87c50fa21f2c124806d0956108c2da8481026504a653a891114ea125453a815b0512069421782a9027a1f143e087d10f9e090c044812903b204b453f82751322264c129836914ed094e53a85bf0cb20d9a094c65d034a10bc0ac813d0f5e29e40aa808b0f1627cc094827504a6035c47d42898cba069409e89d313ee27f448882ab092a1f043e8824301120a24491891f057a10e453f425387ba0554160878314fe0b3c4c68253072504b632e82ab027a07640968a7f057a247c14444958cba0be453b421391f20f74109448d88e6265453f42a982b6123205ac4e509e602d41548424891b29d40d289e1091a29f41a9830314f212fc255849c891b06944a0843914fd121e338866f026110e60ec842e884b27744f08a4b09e613e409e8a79058229fc4a6833f026219c42fd43ff810e0224267433f94f206ac217815902aa05bc53b42c1835614ea154c06302c229f44a085dc81cb05ac1f840b5816a19ac53b40b581ca29d405a80291496) (ReplayFast.packedGroup 6 0x3a342f18e8e887f004c0078660817f02f405f843e842f11f410b469d8d3a085a23fc47d08fd0a9634e847e840b0a9410241f3854a07ca248c6d309211b7e3698e008db31b4c6ff41b983721b620c2c1850db11a7e698869e8daf332c36b45498a9228b453f41cd839a29d234ac9250d2918ae3158a8085a70b4c540444f889e29d233fc6df14e90ac61588a80885712b421542d185a22a02310c67f14f9177e06386208b131624540440590ca177a0cec405033910764a2841c847f08fc53a46b78d6e29f2175c751128a1c1417541b3809e06ca0d8c04f03611b1e03086c68ec7018c2bd45b98a3a16e208bc705022d1d8610e807b048516a661e8c3b0b5204ea3afc2910b211b863708e8e822f18bc08b45af94561c142d744578a320fa21c5c45707151d763e787c105791d663a187ba8b6305ac121433d8b6229d2042c33d0a3a02122c8c5190b211d2612786368e8b231444c42f585ea0e6215fc389057d17ae4be89790bd51bb60e98a9f03a1061e0c386d68cbf197c36b46db9bba1b6a1e7c6510fb61cea15fc2e307060a941e78205057e07222a1c6290a850506285814102691b9e0a385ac8b53001433145598ab207540b5834289db0e04373419d833a13b2290c52106f5132674285a9099239bc73583330dd90e6e3ed839a886f089474241b7809e06da20ec7450839037e06f84368e6b326453c8cad0b3e1cd2365c6cb05e6345a3a3c4f909ae090a3a0c69d08fe07021d4ce171c320ea41d88a8a8e7f00dc0ea473d9a5e1a7a39dc7430f8a1ed223accc90dad10a67348e071c1e12a42588a7d1bf61354705822d1cd210a40318e8d1d1e16842bd84750e7313ec2fc42d38a3a0b4a354c3450d51177e30685de8c47376c36d44538c46114a0ccc1990a091cd60de82f48e0f086c10e812e8bef014c03082508be300e441f45df8e8e177a094ce171c3217bc1d883a90251154673585f70da637fc7038e0f095212c473d8a7f0aa217c436d8e171c32167438388d701691cb63a982b28e571c0c4c986fd0f2610b2122c2451586091a392c2f519dd1c8e17a83b88e2f096c04b47159ba637541b588531519123e70b8e190b3a123a389c3cf057d1c466da8dc6891f235c247470f9bb61b6c6fd470d9ba60c9c6ea470b8aa21b6a244c27f000a06420e0ce071a0a1654697869f03ce340468b84891b9634ac6ef81c10da636cc2488dc704651b2e67786ca8ddf018c76486ee8e1307046778d2b0d9733e421c8d010d951c1e7038e010de11c0670585f8812f0e5c1c982db012d1bd669581c089eb0e5c02a84f485c30b841c646f3981e29d453b8c250c02083a378ce0f09521354258822d096e018c377ce850ddb3a541c485ec8dd714bc05983968c5714bc28983708af312dc03185790c551b762e288408bcf3a342f38e8e8c9b37f4705864d0dba387220ec705083913b610f84ec8dd30e142e846bd8d7a04ba230c6e508c11b9e6d5818e8da31b4453e46e588ba117a2e1c7fd0105113e2e186c3089d169e40885a6884f109c53e462d9016224205dc7530175042e53e81350a0a042c1bd40df81be095205dc62d017515a630b85688b9b173448b880b107d17be2ce81330bd3385c1d68e188aa336fc6da8dc70bdd13ee70b8e190b3a13ec07542b38c160aca1b3ca7d1012154213fcd0d04fe343a0e6c5e906ce17340e646e39c2e0ea470c46e1932e266454646df8cb616fc21b46dd85b237d235ec237058919ee53f8e7b1d0219ea231c463057d1ac6486885b0ca6249447f466790b6249432045e185261ec2214c6bd0bc107fe21486b103fd062633386bd031115ee35e857a88ab1af422a45a98d7a16a2119c6670d7a08ca2f8c6bd0cce17c2315c6bd0c55117e333845e8923199c24842cd8cce0b320bfc6b102fd083e3588429041d103635884290819115e358842908ad034635880d085eb10a417a4471885211c2005c4290016338c67b42a58d7a0a9215fc6bd057d1b6e3338dec8db310a467046d78852337a369c6671bdd15d61b9851907d515a648b8568885f1e4c2ba415d82ba10ba368c1690a3210c20c7c4290cce1ac46df818e8bdb1af423385ec8d9f0bcc67c45e78bce04fc2e946cd9502044410d82368d97346467283b8840310a435882010b3e0bd2364c27b151518e654089fd0c7110ae1b9842b1016105a363c0ab00f204ca0f2c3d903c91b1640586a08c7b2a04431863c8d7b1af453f8edb145a3b7235ecedb0a923b72141cd07063508fe12a8b07047d09fe141827f026513b60ae84ec885333543ab8cd6884f10a4564842684db12fc13646bb80c63a122a8ca7d1322105a0d3c1a70aa11ae6486889c88b311641c546b787fa14642c746b5895a126a359c16102a907763588a77184a18040ee45a38b461ac65fc811917f50b462a082d08d5f24240af844c8d5b079c6e546ab922e185c448458f94fa12ac2c742b18a820ce428e826f15f60ac2354c09d07191a9e3a5874d02611a961fe854a8d4722445a088948d43242444d46698c5e22f2330ca7f09d60b9c161457d82d605a41a1448f875a23442be437d8072211219bc1c11a2e34aa0efc337025d05ee0bd837c838319a40e041898cd211dc68381891a3611fc697848f03be0b340f384931b9612c46ef84b71bde1984315438b8cd20e2a34fc66903bd11f6334847c8d3b)) (q (ReplayFast.packedGroup 6 0xc0c02e83010d420f7c187883f0b1a290452281391242170411b83c305d61d1425987330835065e0b783fd14fa26cc2038a7f0806242409e81930cd6203425f819714822914175819907fa29f44d9840714fe105457d84031212149440684bf11de141c41f858d108e14e42e0829700960d7411b8235043a0d0a0ccc8ff0fba0c1c31484530fce0664129841b0df60d3c41e854f0e4e1ee20cbc66b027a064c3e8855482df19ac29284bf087e29f44d9816f060601743508a4b069105be21f813d032612fc323849703c219ac25f84970e3a1f645228a410356183c53e89b31212149440686cd046e29fc0a2811105d628b40b784bf11de17941a4808f0fc505be47f87dd060e094c314845309b605bc3dc810903320d3c41e85c70e5e153c09a862112f6065a323c193038510fe3358525087e01743508a4b0a9510fe09e8193038e070e3358a4b087d04f640681c3027a101c1fe83cd14fd145e2a2804f04a50f3653e89b305d60cae5a0886502be0c140df413d83862d04430866b0a4a20341958303060204f4350830310ca21842a68b410cd6152c525839b0fb616d43d985c10e6e20fa09eca7d136620fc2e0815f027a1f6c2da82eb14fe1b3452585548657203429281c306560cc2037c3dd097e01ba198ca7d1682219c4d98331149623d4088883f0a7a170453f82eb02bd0cc643288610a9a19ac1988a7d13662d0425f83dd11d620fc2e086af05d601ba198c0cb105616d41cd406f94fe01bc0cd432b8a4a070c4338861168221942a6832b065e292c0e3432f90ca21842a6866b01960c1c1cd432b901a12fc1ee88eb11da1f4c33586ff073616d419589b3037d0cae28c866b0ac615843ea839b0a2e09bc3a185b50a5e17042a2883f108a191c256832b065e0cc40b383cd15151bfe3ea854a879b0f34099427d8432150413741c38cd61494406827d0806101c1fe841514fe29f40e1830300ba0c0435083df136629045228139121220fc2c68847061e1704090823707861f6c175874509661ccc1bd43c38a820ac41a1c37507861de20ccc9b30a0a06642e386bf01ba20f2073c3d714820ff453e89b31212101c53f8403009e012c1ae81390fba1bdc1bd85050b8e20f442880e6838b29f450786ff13660d0a0ccc98d131e06620e1c7e5097e09f457d81e507fa29f42038a7f080619ac406890913661f6c1758507061e1f7418381390a8618a4229845106ba1f9c0d682530936070c0e282190a121ea41a7883d0b8e14142a7841b0e4e1ee20e2c291038a090a0e1c1c30e521cc43dc4507880e29fc1fe8a7d05d61f6c4d98909148a29042018525101a12fc477883f0b1a211c2e0829700960d7410e846e852f29f417589b30cd6179412982e9109e0a5c3a285b508a6141409a86fb083511be490892507ba0ff453e89b3080e29fc20a8afb080612fc1ae8237027201ec315874505d211bc195832f0d5212cc035841b06e6283c0b58761011a141a0f2c53903c91f9e02783e08fcb19ac3ed843f8fa2155213ec66b0a4a12fc21f830300ba292c350854b04fa0d22350c21b043a0f7a1a4c58d121220341a484a50a960dcc53e86a10a5203ec3bc86fb07e218842e983fa8fc708743df4359941e1b3a1a4c35906920fa221fc43f0fc312fc38e849714962ca433587db0fa21ed23eac7570fb6155221fc4bf0faa068424b406f94fe012c022853d05ce10fc0378351046e1a523eec909060a23fa3ecc7d107351f5652587d107351f4e04c80a106a1050e1f1814305691f463a8866b0bf60c1c357469b84321464359869a831b1f6c0c6469b8a821a6a0b3ca7d02ce0c3403c84228f9b29fc29e843e8a4b149453b47c98e3a125a3dfc4bf0c1e1eec24b4525948e19ac2ff444f94ea19743e58525089e14123ddc1ab025d1ebe1f68b4d07d51eae3d88b1d0f6d08c668b869e8447088c118826e822f28ac08b47a994fa264c086837a8d87030c37e82268cb329d42e286c308690cf653a865906791e9e02c81328cff29d448b867e8f4b2a04523863c803b006c00e479f967e1aaa00ec019003a166a3cecddf09211bce6078a7514ee309437986010f2711641e4838a8f1b2a041fb853d04dd083e1c5820f079211623c0c80b0da11dfe256877d901620fa3bdc3fd0ad519fe33f815e827f16b409f866c8bb30a442ec43ef89b20fba22fc45f08ba11640c8800304fd0816312878c839308140e4417b843e05ea2ccc5ef025216623bcc0fb01c2226a3bbc50503f51dce4d6898d082d1dc625f8a788edf190c6e546e7806e112a14cc6e70cd9053e14c814e8ae323142b8476b8df2041c1a14009948a249c0044765962a1e323a2c51b052e04c2389c6130e891b2e4fd86ca8de312b41bf45c39286170a2f0c5e104851b4e6da8dab0ca91b3e098851b0df20d0a217c37313f61292113c743085e1dd20f9c1f3044d1aa62a086a8855b0ce415646cd8a7a1b3411c443988721bd2331cc3d0cc630ea19eca75122e16fc19e463581a206f2266cddf0db1091e28e8087048d0e0e31a82cf07460942171ce711d023a5c1c482e3040a072438983831d223a4c1538e690999193e6d5865488db11b432746cb9282143a364c6df0de119866728ced07321b2a32ac3af0db636fc22e438b99ca103422c86cf0715092e0da824a8177195405d45e39a1a343c14286c888fb) (ReplayFast.packedGroup 6 0x1160fc804503d902fe2c1884d030501ae05f8909060601ac088844d14ed044608887c300d62184432854d14ee19ac0df4111817e0c0c035829500ba084c540811107fa101c1e68a7e822302fc17f830100d60c0c14a821315021c1c02e886510c2153442d8e0710ce044416e8319038a115c28c8cf909161e3474e8e7b1b56348c672847109e61f2c60885a308d606146788477054a34141098ec9019624247148a77184a0e6c49089270b6a36fc2e08173195a1a5c65a8c3d046a08042ca866107721cf437a81e71b66372c3438dc7090a12440a882971cd6109c3648e8f132e266433a431994fa202c4d982eb06550b7605f82ff060201ac181829504262a04383805d10ca21842a6886714fe14f4137851914ee29f41cd880b13661d44195429793661df214ac66b14ed05be1af82dd084102fe0b780bf00d60a5420183f507b629fa129ca8113f6094a14ac0bf097e15da142c60b0d1509ee0b483b484d3178c191810a84a713641f5424390ce218c13e41c587fa218c34d416f94ee05bc43381c500d61f420f0c909060a11320b7c1c50e8601ac05f866b038a07846df83dd011a38a425f81a107fa141c4848ce508e214643ab87550fa20c1c3a887531d9205bc13783e904fa1e34430815f1a46304429c856119f2153428b85c10a8a168c65686970baa11ac65a8c25187a0b6c0c282350402042c6788ced0cc20ee423c8d0506361a7c37a8459042e190c6da8dcb0d0e1214248832b0efa22046fa8e9d0aa10786484832f11f9071653b806b0cd61f6c2aa409b8632026c18a41c3832610fa0dfc7db0eb1064610c8cf88243218c36540e7859a124a05fca77017e2a04035866b0bfd02fe0738a7715f602fc3ed81c282173434687828504fe09ec194826881cf29f403580e71502218c08584030b11042e03584bf0f921f6453b40e7921201ac53b866b01ce101c53f83cd11f219ac03583070fb61552073c06b097e1f243ec80bf94fa202c4318330811b216c295406b948e2a04217840714fe0ff453e83331cd239ec20a84031d3a3b245228a411c52292c17580e706060c041ef8dab0c3208dc4d981391212202c53a8c1102160b540df832b108e01ec2d186a102621d1432383c3024229dc612846b0c56170c05f8cf91b7e1f6c331818503220714259817f001633941bd806b046a11e4678816b06e60dd46768243011a14e414a85fd1a461d02073ca47150210bc1fe8a7d1366039c0f0410b94fa030c06380cd0df6264c38187a9021610b2073c8e911de23d45238a81085e0ff453e840714fe0bac2018b21097e202c1838305089e114c0738253069e20f42e3850506f6153c393852514ed078653b84a512421f6c47088ed148e2a0421783fd14fa101c53f82eb082a104c2018a45148212fc30c877d05aa202c53a85c1108e0a5c025835d046e1c1c09c846f0786151c29c84b303c112962528909061d12965238a81085e0ff42038a7f079b29f440583cc885f291c5408a4b02221acc2a58a7d148e2a0452584bf1212202c4d986bd06060c0435084a5085e147434782eb06561a6444d85290df6188235eca4b097e068424b46b3843a1a8410d860f0d791a3e3478a808d330cac3bc468f94fe1f34366466f90b624943ee41518c461b4c386815104fe1162323c30312120c3a22bc70708ad186648b86188c832a043a78a4704b9151e48489b3037e1d12023c547008d18ee10a86b2808f0b9c02341118c822ca431d811114ee2a0433582f887df2a044fd83ee8c8329dc31d811115021d541cd463b8222291c54045e595021d5431d45bd83421a420dfc82b037d16360398240873f19bc1cf457783421a3a295c9250cd60f5a292c7db0f7106b60d687ba8a0f12b424e443f82b20602088c11114ed0d2610d8482846b167c23a42119d3a0e2209ec78516621e1a088c525097e04f453a87cb0ca204440b78867046a292c2bb864110521a2c108860b0d320d2211ac4bf0a4a04f453a811102de024c1fe854b068a1a843df416f8a320ff432887cb02de292c3ed84b50aaa1c6c38c85b5105205b20b7c3e90d421f6c0b74111901a04f453a8a7d121a08d408888670a0e10fc39682eb0519141e09e8111101a29d453e890d046a219c049872d068a1efc2038a7f05d60a32227ca7d0df6264c20d411194fa04f453a880d121a08d4088843f0ca22bec3e587db05d612d438d815f0fc110fe5258afb0ca21f2c037864110c221943ed83498a9a12d211ac3030a55044609e8525022229fc1a48403101a29d453e890d05d6113c03582350e5a0a321a4c4bf0342125a1a1c62f049e204c51588bc8223101c29e8110846b29d4486815f110608d2146c3050a5508d62de828c82df05bc38e849682df1d5c3dc413d901a05bc09e840707fa0f3453f413d82de0d0c47688670cd61494406813d02221bfc29e8a7d14fe0bac11a413d868605bc476813d10c221942a681930cd6203425a85550ea21cdc1954343901a0d0c1fe816f080e0f3453f43438a4a0d0c1a4854b0d42071a1a4c16f0686149443381110a7a29fc4068a7d05d608d21a1c13d032619ac52580cb060e155211ac9b3065507861ba806a835714e454541999bfa39a43268e0b0292388c11682030ec5065e53f853d0bb905be09e81930cd61494406890902de100c20383fd082a29fc53e89b3032e)))) (q (q (q (ReplayFast.packedGroup 6 0xed620b8b2508350eb647d8b4511f10e1e2018a810222291c4378386874712b42af423f8c2208fa1cec05900610e1e2808a7e86373a1425e831a85ef100c4a082f682c3058400b87070a3201621bec37d108e12b4274437594fe12e420383fa859714f416540e98f1603a43c1435f8c2a10ca0f8c3df092d07be53c81ef154e07c20a6ca0f0f2e233c4d1814c823b105c256811c86b7136431c4357895a0c221a9cb3910890806255820082bb04bc1ea815c84a72a044318252869724243be43478602183a198c917141226c43e783f8865712ec203849e863b20343c0431994f212ec2d241ab8a5e06aa18ac541012d05960b281f50dd9087e10f822107bd0bee20183fd080e29f453f89fb10c6143a0dcc1b9197e06140d48c9915ae3302177ca7903461c7a0cfca750072067a174c6cf14f90b8e06686c285931b345404213948e084a023c4c3008d0aee25d85bc84fb09f4540418d831a29da0a7c3c7029d00263ef8008855b0ab454042a18ee629f214fc55b14f9090e1718242851f104410f861c850f2a041648446824b0c0c09242558eca1e2a0e6c4010c7502ee42f80ba812b21dc2b7406784aa0a4c0e64031884600c40e94027812a009c033402d863e00b418a4275892e2b4c250426d94fa25044fe855e83d32a04147829e83b32a043d783eb14fe100c1774193863a2a9c18f407783420c0c25f8496806300c403b416f8b6e04d20b3cad103d1054e3e2843504aa1714308850482730f741eb412b9502291c43785e51696180a093c9fb063104961748314823f160c3a18508823b068424d40fb87ba0d44553831c817b0f7c17840a38ce6110a041c0bd016e02e433b407f8ffe020a01fca75122216da01eca7f02de04ca014ca7f05ce176a001c3530606048a000c07f0146000c53e84d709f2292c08e80a300061adc57d8a7d09561b44052800109ae13e4525802910c6197448683bd058a29e2014ca7502ce0204099807b034e2bec0018a7d09561b441ad808910c601fc40680011496006401480fb00322bec0018a7d09561b441ad808910c601fc4068a4b060200f40b484ab0522075c53c403d94ea197448688fd11260f7401f89d5007903ee097807b14ea1974486889313aa03ea08ec27b14ea19743aa84c081f71ed40c9815280ff028c00186b715f629f425586d1014a05a426b84f9052601641e5813300fe068453c407f80621f2c53a81d714f100f63da81930079000e27c80a301f6292c57d84e509ae13dc0008331105620a4150886313f6202c1ba83d707ba000c0b582bb14ea01fc431811c80ff136418289f3073a040c095808906ae01fc3d886b90ee2069c3e087cf0656047c093830b151a0e5c25587730c11000e431882b10520dd41eb880b13f60a8418181250272218c1eb83dd13f60a4404382470a4e01c453b82750a0617dc19781d90266250400187768273047453a412590560c0c13682c514f1047630583470d720b3c45183a304a103ee198882b10520a8459e8303014613dc26b84e509f22bec525834b10c627ec405808901f6226c1ba83d7023e04744318a4b09ee0004051833110560dd41eb83dd09f2135c1a58089048a27ec4058b3d11360c0c2728afb052209ec3a3816b14ee09d42fb826d0272069c092894114fe0d7c17383ad0b95049640589fb060615f405784bf14f1047653a860b099e13644f988a102560a1c1c3892d05f60e7408e82c514f104761eb88a1024e04ac53a811f07ba0c0c0fd867d023a26b441a89b111b204941d687c10c9207621cec16b02061782143c9fb10c60a8426c89f30256202c53c81a1097e15dc03780af04da105c081875d0f5509b626c828704da29e21bac66b14ed0cc652588631212113453b432f873a0b6c2e542bf8dce04ca15dc2910c950a2e181849c83b329fc191835e814724244318a770fb6028c25f8a7881471d3c525828b0f6a1f1c47c8a7706ca035c47e8925124e248427783bd057e0cbc4fe83dd09ee139457d80a306621d3c57d8a4b0f6a1f1c277832f13ba27f440582bb135a1dcc0ec84168577248415d806f14f10cc64f9894114fe0b9c02a8397073a0cc21afca7f05ce0cc20ecc9a107f5028e4fe86c502e6202c26c81d90146049c546432f95f6048c53c42bf94960a2c1de8afb14fa048c53c428b8cd629da12bc2d5026907664fe84d913e506560d08a78824712fc2bb40af895a1272056c7bd0fae1ed2022ca79034212fc02240a39126226c3b6867d024610f2000c2bf0122023c431800109ee135c27284f90ac2158c57d8a4b1212076419780a30cd629da051c90910c623f41ee8397014602b425f8a78815b218c48488fd07ba015419885fb0b560c541458055005a04cc1cb80ad071a0b3c43180730dd602bc3638a8b049228040ca82570a1d0a2e09086b684930a2c124433194fe176c25c819b026600b42d5432f90c6292c2958a76865727ec45088a3111a27cc1f284d8858b12fc2bb42bf89ee0b12121ce7b1ce23a0433d8e97057d060e4318243150102fe05f884b03050b1620982c4865333b4683859486470b9c02a4287895a0a1a18dce95038b0e240e243199502291c43183ea85bb0c0c42242978dc23a3214ac07b04f508061fa84bb093d071623385ed08c6292c0f941bf862e2bac18e417390ca14d2088ca8114421a1201ac2910069) (ReplayFast.packedGroup 6 0x4d4403837f0669143e06e86dc83fb013c0fe81ec847714440fb853106e1089e081823b044d142e31184d686b329f440583588a0f0dcc2af425f9b66097a281c72505e911866df8db50e160a046e384d71c1e12a4341831a875f007c2d6422b88c208aa12fc4c504bd022e25b808a81b7036c06c83ae8a030ff4091424587ba013c12244f3987a083a269ca810a7a101c22244c984ea100c08e44c184320ac222bca7f0a7a13ac210427d84fa2a02229c12f034e00d20e2c5f509b1022e04581c485e70bcc19b431b896208b418d445199ca04020b2c4ab02c90d6e1ad8a8088930c0c1ee88f6888f0c0c48988f888330824672832887b712fc13a43c79b6613021d7c7c507b5075e1488169095606840eb439591f20c0c135438f871e2bc41ca423f847e29d21d6cdb5075d0d8606c8842867712ac36841df8676077a1a7ca77124a19ac3ed841886470c0c47d407980f216320d7c1af14f10c7e703864c85a714f41914281849a1242138c6350e45097e26c824d9b7e371a122c2db037d04c618285a7026108e630d866b09d108a61e9831e8387218c43382ca827b1e240e1813c835b08a436b8cad0379059e0b38a78832b0dcc4fe8370821b1164105872282030bd419b84a501f70bcc26d40f58b3e11d2072c225099215ea00bc4e7074a0eac0fb40138a7a03d2004ca770026146c3148008802729dc4a08a810026292c05b8943128a16ec00480171056032a00bca4b059e14f430d886703c1004e53b813700120b3c4a08a81002614f430d8237069229e2009c0e50806250400b8a81097209d40098a79035a1a841e340e59282100c09b82c8801300240d08a788013250c4a08a81080612e4004827501ca25e44be81010f0616d409b8757027a25142438a4b093a1a44256830714f20d2429e82e705a608dc10a880b1212032c1b980f7108e03ec200810d069d04063ed8a76801303944be897900121d5c3c187db14ed002600487db14ed00264a0840302e203942f58ce5047225045408a4b12fa25e409e8943128a121c6d58e290606065467c8e9d1d9225dc6fa880b1212017406583ad10ce0f74703853d05ce115c53b821500aa002453c892106e6167c07b8101021a1e843cd824d0801040673482991b7e348c64c81a9030a309406883290e7a1ab4266800b08ee0a9422182cd1c1e12a42588ced1a0232b431a8723094a36cc6e381511bf613540cc8e0b045a1b94031810108b108e64a08a81080608e41a48a7884730c0411c419580d629e20b8ca810a7a0b4a072c0e50fb629da072c195080629e453b80450502250454080e51496250c4a284870a7e25f44bc8171016e1d4c3da878f0aa60b9c023876704e2057c228808d027209141b084d309e905c62018a7914ee25045408943128a121c29f851b060a0b9c0238045149617ec04684e910ce0f741c684f504be05c2140c94104322a02072c941150212e42018219050209d44058941150214fc201844906e6111c5a4834505fe0f7c0d3861d06ae0392080c61f0e72114a07bc0f702021a8a274ca4b019513964058909108d136e67c872281a3034436b8cad0c6911c64058a0f0f3e15a21fcc47107f105fe1d4817e89b3378436c44d79bc21b7a248cde10921133e6ef86de885b190c21644c58c8637320f3c1e7085913060f38dcc8967346434f44a59a321bd20dcc1b919e106160c28cf087330614679400b830a002a0ffc1ff07310ee60ff83b888d707fc67742298b4608a221fc5a308d503460688228822304445404127824e2a02154ca0b055110363528a8084df2a042a08221068a09ba159c86b056508561378a8082ef18a43a984da82c308540bb400f801e05821fcc477087e1a721d4c0d108d5082667c83c907f1081e0dc8ce5001633c423b41298252081c10483a8877710343c94295810e147410d83ba801b00540068707052912863358a76893f07f42bf443180f20c321bec58506f900c6218803082bb069c0ae4431814a10c20f5c16b01121db40f5423d90c608f2242ca0f0c590c3e492830e88df1edc59087b8886b1d0c3ed850a83a31bb421a81d088bb1b6c6df845c8547021c03841e58546079222bca810a321e32159c75b05651156515866888a739a4737857b14961152227c1a10d11065e3198196889b2a043208b4d0f49102653f84090bb9060653e86f90a59059e0b38180888710b46d581e68637018c18d427d8a3209f221fc3290e7910d62e68a748867292c47e426f86e22bec137442f8a8210ba0f2c4c503c910be19c871682e305c453c440f802e0044540840f047110460168132868313d421040f387ba162c1a080f2869310441a4442d890a36fc6e54417984a034432f8735082d064668d81911a090b86097823705c106f62d181bc85c71f1430b8a0f05c5109e0af8568866b29f440389910769054e19a8152884732d423a441b9a461cf21dac3b514f9105e10c8d230e1104464a081108827219c226412d811204b2200c66514f90fee53f84c30f990fe66828d1a87d700b427a42b995020ce415c420d948e08321f2ca7d02e60ba21bfc37f0a350f6e30b868c87ab290419843cd8a92050211fc369047d0b2e1658a80878f2a041658867078d07be540853d050d05c60b881f503dd0f2e43282b2847f1f1411f43c78c8e0bc21e1c7db0c5e04220bbc1770a6d)) (q (ReplayFast.packedGroup 6 0xf7c10a80b10d520b6c188859b03da0e9c0fb40e59a4636ac64c81a900160f2467c8479054a29fc21a89090cd638a43ed874315020ff473d8ec91c0e292c2b1856109d20f3c110829b0f6a13bc2098927182236fc2cc87c7035a32b414b83991d3a06f4104872502ae1cf46d981e70d5a371c14081b301fe1a4c6128c3d041e193c0e0822d045e03940a4864d1c3a1b9470581d909a103fe3a18e7b14fe047c284836b017e188c07f8e6b135a139207fce07099e03fa0b9cd2319f232b4107415784fa10e20aaca7d141e0d9c2828520807f00fc0aa8a47149629fc5408407068e0fec164415594ea0f3c53b41419c0e38a40c4403f80d629d401f8a810f8a291c32e82f914ed00fe53a865d0f8a00fc52382f914ed00fe3a18a750f8a06040aa8a7d1d9232b469181a114ea19740ab833914ee0f3c01f8533149605cc2ab8140830311bc29d41419cf614cc53a865d007e1f6c19c8a7d066639a43a183c9087e32d411a83990b3e32640de8725001611dc6d58e9d19f205047148dbf0e8105ce0d8818082af29f453a89110cba1f142b48173067a185c507867f0a36037c113415594ea06843bd8a4b079e29da097c12f06ba055c0aa42219242241c47d40c794ea1944063823e8383381c0e042178a82088412c82e0840b286446a847a83fb0f7406541d98192050600d866d0532050415b83a10a920a220e0c4d5033e383a0d9ce070946124c70782d91bea097a0cfc24d09ad065600d80c90e2a28640a0419185ce14f42c385ea8117381c70784a31cfa29fc73484b10852188c7348a7d003203242f3808a827b3094138408b891e022a08ac86b0a85008e68787a31a19008601180210b59032606080c30cd9006e06480cd0cd9006600c801b0b59037603f8a7715021d3c3358a4713fa2a04431805d03b1020e2fd825280ff01fc10c808281b7125c35a82e508060cd2041ca77032a29fc21a83331cf6068421f800b19f20f2423c8e9d00fe283c202806b079a04846d58c99082e39a4764880b01b606b46d98505073203740c884c5010636fc09e821703ce381c6e384030502177c3368114832b068403f86a105e1060600483390a7a101c0c082b90a0e11120c0c77b04d9059e18f814882bf243c15440dd8732064420d40d981ba036441e413b8f2a0812098c22d1d9215e208ace29046501fe03f80db897e0684405890901b5033e0d0880b141e0d5c14f813a8107216c0d084bf124a1dec32384c880ff01fc03581a11a4612fc0fe8c991b7e283c0af8e7b14fe0f24090872b1d92033c0af8a7f00fe068425f81fd0e560484484880b141e216c1cf8167022a15c41438505026a100c1fe816d0262020c53b40cf9c0e033c6fa8e29027606042a089091016283c02785670bae219c131825083030ff473480eb087e06b41cc859f0666002c3368e9d1b5632b40c481bd0e4904ee0d08909101608f403b83570ef1033e027823a80ff304421f800b19f20f2423c880b141e057c53f83331cf629d46df84bf00d6068464c81ad073201fc48481211d92036c09d815f14fe01fc0908339058e39a4764843f00d632640d683990412167c6df800b19f20f2423c880b141e0ccc73d80cf0806177c7148a77086a19b474e8dab08fe32b40de87251a460702067c1a100d60d5c13080cf033e17441c281b3080a146c0ca413b82e604f420183fd1cd2177c0c08505026a19b41d1843d1d3a00140b58dab1c521bb40fa813b184a348c2358740830310d453b413d901612fc0d0806b1212036c507835704c2033c0cf851b0ba20e140d984350ef6157a06dc0dd01b2099441e407f869e0e7c02784bf0342057c53f8a2b027a141406d840307fa01fc0c084870cde29da132c2dd0d6909860d0807706ae0d2a06dc90900d60684405807706ae0d2c10980cf01b508ee1688515097e0ce40d081ed008a07d421783d307b208ea0b3c4bf009e059a09ec7430c4e1e5409e41c38a3e0aa415e416784c209940b34195886a1d0c3ed819482bf06840d8840700ee12ec484880b141e01ac0af877d019e067c2e88385036619ac28881c303de0b9c1658779068a0f341a3829f0aba115a109c85b061d06de1338138800f1ef43eb8791000d06c6256832a82bf03741b040f78ba6148a06dc2d5107e06dc374819e81ab035432e81a105da0c0c20380db068e084c1fd82c881d3216c3a440db8e86035432e890d01b614ec0d082ed06560c0c2568213095629f44058009141e0ed437884010abe25d44b886f901d2130421340d58cba14ec06a8a4b0e7503563a18a7f089a29fc07b8a77086a245c06d853b0e8606843bd8a7d05c604d4282816d0f8a0f2c182837f06ae100c09880d508dd04c60af813082db29f44a2818081ff383c25484d5063503de29d80f714961f1425a87b501aa1d2c3a6830502d903de29d87c501ee03543a1846e81ef06841e684bf03fa245c06d8a7f0a7603dc53e83d5141e202c3e2874b0e9a1a9c182815f0a36169c0b686370bbe0a8409a8a4501fd03de2268511034201ac1e68a7d141e202c48b80db0c2e29fc29d87c50f7206c41c2872105de041c08180f7030103fe07f83d081ef1dd426080f70a09144610982fb00ed0f363bd856b080619020caca7d0abe0cd41e681948a1f11746fd40f5996a03d211fc0c9047d01fe414886d00fd0dfe53e89110a1e) (ReplayFast.packedGroup 6 0x5fc23a406f859a126201fc00514ee00fc046405f8cd61f6c2aa403f800a00fc53b8925003901064848212807f291c5408a4b01aa01fa00eca770cd60632003c8871be900160028a47003a0684003800514ee00fc0028a770cd60074288403f840229f4335874f10c60454041402f82660b7c1a0401d800a1d3c53b87db06ca19ac0008a4b0e9e097408a81070581001e0d0800514fe001c511874f148e18f4090877b14f9001e002874f14fe288c52580010c79001603580051502001c203801d005e14f405f8174805f0684100401d807e001c002801d14ee1f6c54081a114fa06c420380770e8614f44848261141e202c16a8405005e29dc3ed8a810cd60b9c29e833909a60d542e585cf07ce0f8433c80dc805f00bc2ee837502b2157409d87790ba6038407b83f1090a04143b680d308dd00be53e84350012055200ec005000e06841004005805e00145408007007e29f440584070a7a12ec0d082e702ea29dc0238009132a14b41da816b095a0a3c376830b03ea0072017c0050342001c540817b007e059425584070a7a12ec1738a77008e0c2c00ec66b149624240fe84130d5213d41ef802c800b2a0401789091496001c20384bb034229dc3358405000a29f4507880b003a219c02e843303c214a444d80af00de1be4310401d9502001c0178a77080a19ac0028a7d1016283c3a18a4b07361f6c20384bb034200745408007005e29dc335800514fa30944058a0f1bea348c6d58c990352002c67c83c908f20a943a18a4b030e0e64104873d03ce0b346df86ad0fb61ed43e389091d3a00fc05882e71c5215842b1853d0342167c764830309160c8c0fe85cb00aa32b400b85d70c6a073c14c87250be2133421c89ad1b6602b46e3808a803b02bc00e80cf03f9007653e880b141e0b9c48484070a7a066c1cb838d009e175c16783e107c601bc0c5819102a90016484803f149619ac05887db05ce1d0c2b08563080e14f425d81a10956059400e869106160c8c20981fd0c36172c02a84f50d2a0b3c00b859b007a107c33881bf0a120adc00283ab048a0e9421a81e30f3204d454583e30daa0ad2017ca8112120ce43a18a4b000e101c29e84bb0342167c01f82e714ee309433583cf01620e6c202809d14fa283c405802f14fa202c5078dab150236fc6918c9903521d0c52581870732082439e86ad001633e41e48479054a079c3ed866b0f6a1f1c4848e9d079e304419c82d91c52101c7648e07086a017c0ec8db30f3a371c2498623033e383c0cc80090dca0a8405680af02aa062c61e8172805f028c1fd80d706060c8c1ef81fd065e172c03e8041069a00ba06bc0af00de13a4067c76b060902b63ed866b1212292c29e8303064608e41108927059e047a04ec2e7097606843488165003a0c8c12d85ca812f12bc0a7405f993210e43928cad0379001e54080ff0a82242406b809714fa202c5078a7f034212fc0038303105220ac35a835907ca1834432805f06720e0a003c4bf150203fc2a0890901ae025c53e880b141e29dc53f81a1007e02b45228a41017e100c1508007012e29f44058a7f141e035c07f8a810a8229dc05f84030bbe105474e83c9097e36ac1998e691cf6068401f8d230602087c1ef8237042a027412883551b7e32640d48187073232b45408541013a094448485d70cda37d4005859f1d9203941898c25019e18d42f4811a81cb2a042a0809d04a23b24354836f0622033a003c6b501ca04743be84010f2a18944c7816b0b660d7c1e8849f000d046e3928140819f24242eb866d1bea32640d4800b030e07b41cc81f509ce13ec2d483b302821aac6128c1108d502fe25f8a7d150209d410f8287019d02b63a18a810a8224243358a7d1016057c056839b03fa104c0658221124e070c0b686af026e034c130834b108a0d744d680bf013a2a34102839281ff29dc20280d7012e29f44058a0f14fe068425f80ff060620a441586b505d103fe25f8a77080a1f6c1e48a7f086a33e448480d7012e29f44058dab141e0ccc7348e7b0342167c7648d231d3a0394714812f148a290407f83090806177c3368dbf023504be7148c990352002c67c83c908f21f6c3a189090cd60ccc691815f015a061c1cc8323124e36fc65681bd0e4a06543a0411b993206a400584791d9232b40c383990e821c9431a8c2481ff1d0c4848a7d1016283c256877f09ca0a7c16a811b026a146c426884b01a611bc3de8a8d14320532072ca7d1016283c35a80db053e095a06bca8114fe29dc04b80e5097e19ac57d8a4b14fa202c50781a10e861014056839b01ae150425f8a7d1496057c484866b15f6202c0d084e903fa08842098927038601140b686af026e034c3bf834b108a12744d680bf05fe087c5468a1908f6235418a8251013a04ba072ca8114ee12fc3358afb1496025c53e880b141e39ec53f81a10b3e32646918e070e8610141e780ad030e0e6c6088e9d01ae36fc6d581a90732082439e86ad001633e41e48479054a079c3ed8a7d1496057c3358e29066639a476484e90442249c0e18cad02da06f4357872501a610e41a58461135a047c3498c2509e5035e18180d7105202bc17440b18e861f6c14d409794ee242433587db0e86068401f816509562a041fe859f097e0c2c3bd85011496158c2b080e506020a6c0fe84130a82067410b801d012e))) (q (q (ReplayFast.packedGroup 6 0x19744888e290ac6158474e81010e4636cc0a881c11bf6030405e8e6908b205a4162806709561224181832303f208840e88927135a0cfa07bcc0f087e339405a8dab054a06140358c99035a0ca439e81e7059a381c6df86ad19da34040af80dd0b3e38a474e800714ea14f461281dd028e0ee40808e6902a236cc25881c11bf608b470580c11cfa0ccc03180bb017e385c70c859d021a072446b82990dca02b40b381048183381c6fd8e0b038208b406e84b10292038435d80c1019211f42ce8605027503660118a4b1a462bec000800702e229fc73d8333195a33940358c99035a33b4046808319f2340416c8dab1b7e10fc0c283290e7a1ab405a82a503ce167c7038e291d3a06f408087231b6605640a88493038208b411784b7017e072405683891d2a10dc0b3801a817b381c705822d01c208bc73484b70a3202fc0e480ad07123a5421b85f91c2e38642ce83b1045a08bc25b80bf039202b41c48e950d7610dc734816702d2060437240bb893217e425880f6803f36ac6d98dc719ca303c00f8a74804729d401189110cba02ec165840f068a069c05e834914f102ee523839510c5008e0038a7f0242008c05d80830262326467281ad19da348c74e840d1bea29e42cf843f030a0ca439e80b51b560a940f382cd01b2114465681bc81b339a47038a7f066639ec7148dab04be046c70b8e190b3a235c14c8dbf020d02ee53f8a2b14ee18bc49287db0046048453a865d1222001c53c81a102f6202c109885b01760c0c4158307060a146c2d78705097e10ec35a87a906d21afc06c813501061c4a098c80b14ea24440b94023887e339405a8dab1a460a940908e9d000e29fc1998e7b14ea38a40c28cf914ee29e4656813119da0ca4680873d03ce008c691843f19ca3a740908a7714f232b40988cf919da167c53f8a750cba001c0ab8a7514fe29dc08b41579c0e103416c8e6902ae04040de81651931055e0038ce5087e04c46768d01030a0ca439e80b51b560a940f38a7f066639ec7148db3098a0a0408d819f00d632640de872302a1008e6fa8117059a381c2068e690046055c19b825f031505963e5816c804710fc67280b51b560a940f3800714fe0ccc73d8e29059a046c12f833700460c843368165099905ee1fe80770d61045e32e8911042602ec3378307022d05ce3e582eb02e60a32090ca7f000e048203eca7514ee18046128c0f19da01f453c416d94ea186441589110b92191440589b30cb205cc282828d0a361bdc1bd40b99b5605440cf400781722a04003853d14ea29f41fb8a79028f2a040b68519058a1a840bf40b994f229d453e800710c618fc18183f505890226173853d08b5019e32c856d05260222003ca7d14f2064405c800700b32a0428c8afb039a09bc1ef82c4800f29dc3ed8a750ca638a40ca8e0719f2245c53e80b9150214640c8818d1b5639ec53f8dbf14f239ac21f8ce5016a061474e8afb00d606841628d23195a061c64c86a10916017415281bd19da0ca40b4859f0d6e025c033817b05ea040439180a500b2110c3568db302b205440a3819f0526154c07087511bf6001c33f4195831a29dc3338a74817306440008a75122e063453b8a7f0ca6218c17e80b7017106460c68a7714f229f453a81950eae064454087db092a068c3bd419194fa29e453a8a770ca206420caca7d081a29e453e8a7514ee19440c8c44f060608320c7c755073502260448590803730946df86f30035063653c8a7d148e05b4540418b9c0e36ac6df811b1c2e38642ce815711ae0a6419b810682a336fc25280ef02a1062670580190e1d06062d685fd04ee09220bfca8107fa000c433821482db292c0b6417b99ca0bd407d409f813e0c5a0b6c1a10ef502d60c280d480cf29d448b86130d82019a02cc0b505ae01641498658803f1954311801f02da0e2a05cc2b303d1007e6d58db31b8e007a05bc0b9016e196c1e0414794fa05a41ce4137834e04da00fc64f0c460ebc1dd401b99ca303c53a86e5003e006c0a3861f09d905ce53a8657050905b60a3801b070105ae22c83ac82cb36fc356401f99ca1b9401080190b5a09fc00f415f899a0714010801904fe0cda00fc01f031d0436672859d0bd2055c08641598be60a020abc0230c3e13ea0a4ce07038237ec1168e0b01c21aec2d0815501d602fc2fc81c91cde052207dc23101f612ca0aac063098e053e1998e7c822b0a9c30340f780c639bc05f80f702290536492885b0685052674080ad1d2e0e220a0ce690b2d0476058811c820f1dbc6d981b31b8e12c431184b70382041a09dc5f908b2131c1158242807f001401f8a7d10b629dc4928647027600fc53e800514ee249442d86470a0104ee3208403058904de525856a8263167c211412f815a072208ec0ad03e5038606e8e0b0962038408e411f9c160324387407d8b3e01f208ec4b7045a1bba08dc4930b0212c40984105820a0e22083c0bf045a041c0f941159d2a07241c480ac820f109405641059d2a039673780e481ff089425e40f7844a3a1a031c063097903960318e8681c3384471140dd9c1e128a06bce0f1c45002e005847881ab002c23b40d39d8e0eda067cec708c502fe76483b681633b2423340ad9d92118a04eca47150100be0178a7e812f0cec53e40958cae0252045c561012d020e2608a8080ff07fc0d6846a80fb) (ReplayFast.packedGroup 6 0x9e0018037052200ec013402f9446013453f8a25139a27742a484070266000c063829114fe0b9c210803d005e11cc27f84df00e1015e09683ff14fa12ac18e403b8c62111a013c0f9007600ac18b402580060a4453f80a302c6015c26e84fd061a13ac0138075004a0752038ca7d03f604b42d8405b944629fc000826a80af0874001807b0146137403840559666276402f8a7680a301cc218404d944629fc51282e713b2277c0018549018e0204148805109fe13dc26f805700b601341c780f304d5014604082e700aa0144079800104d503ce1818449023203ca052c6b7014a025a080ca7d1cd2168408040c7807e29e202cc7111b560162058c581045a1aec05d80ad01d602c425b84b10bea031a07fcad3039503a612f80ef0b021c3c1168e0b0bf203a2061c067018503a6117843701fe03a2080c4b70d7603a605c8100808b01140744101817602b4075c1f314960722061c0ef1c0e030a05acdab0169030e07580c301af381c6fa858101ae062424740eb9bea097c0778df50b02035c08f80ea81ef18d406d403194fa12ac0b480310b1d03d61eb813906a202a420840f194fe12e41b640e99c0e0b6438040e3875a0162070c0d908b102f621b84c7016e07240678023817602f4011859681bb381c35684cd012a12c425b80b9039202b405d86bb045a160406b859d0bd2382c10580dd0e1d037e35d80ba8047008c73540dd81de036e28182f309b6129206cc021003209fa069c581078902d61d6850e80cb019434080b4819b0eb42878e0a818f0b6403240c1835e0302062c0c5019a0532060ca47031d02fe53c83a901e902f674b821081633a5405840bb9d2a084205cce9d017d02de74e80d2816b124406e4095859a037203ec79d09250196248849880b3117426b401f88ba37f2003c6231bf900161be80038006292c00380588007000c00286a1003d00160018a79034209ac53f8007097e036c00f8a750cba24440028a770182086405e4005800e001453c4003800e007c3ab8a751502019403e886f148e0e1c0018a7880fb001c0028a7880370c0400d83de80cb29e453a800700ca29f2033ce0705b21602032c0950009006e0328408800f29e405b843f19ca0614003801f00ce2a0410c801b14fe04c464c81ad0652106c20b8dab016a348c15281e71b6613140ac81b319f233b468083331cf638a4350859f1d3a140473484b1096e036474a86bb045a07040a88723195a06f200dca790972019c54080b91496007c2788e290d42001c607843f19ca02d46d58d23054a086467c80b71c0e061453a859f00d629dc612807d1932105c30083b9050634046d98577096605442628cad1d3a03dc73481e7033e07040ac801b1bea037411682031bfa059c16c8e0b018e053c05d40b994f210fc67280b51b56007c0338a811a460a940c2800704321a841358a7f026232640d683290836079c20b8db3098a056467c8ced1a020ccc73d8e29016e167c74e85011cd2062c05c8723195a06f2063c437098e031c06c406794ea29dc32980071016218c53c8911003e1d5c25f81a101be291c09383bd05ee1bc403340df8436087427c84fd03e1036605f8389023a292c09740c79d2a3a5c08a8140816f007c0038757016e29fc088821914ea045c53b40b7816e007c350826b149629dc04640b78256001a059ca8101660fca04aca8113fa1d3c523891110de02dc1ad82ab07da22dc04a40679502218c1e583ee803f29e453a801f1502291c033874f000a21bc1c3812b000629f2033c007003e29d45408a4714ee019a059cb4b07d9019e3298a8110c617ec15983ee808b17e41e2401f80ce292c00f8a4707fa152a00fc01f14fa29d403380b3008a11c45258a47067214741f44045803e011453e86fd0806019c2038a7f132607ec1b98a750166291c2388a4b05a202f63a18a2b078629da059c01f000a29e2022c067008a291c525840c808b007c0338a4b018e03640228a7d14ea11c452382b0808b29d453e87c514f2068453f84811642244402284030a3601dc1ab85bf0165011653f804514ea29f407440b3822602ca022ca7509021d0c4888a7d1642291452080bd0f8a011406f83050df2107438281fb0f5a1da412a40d994fa29d400f80c708e2019c5258a47080e07ba063c01f000a29e2060c0c702dd02f60a98a74816703c4071813480ff29fc0be8196808b011453a4067803e016653a83cf14ed01162e280e30aca0d4a011c1151cd1007e53b8a79004636fc525808d14ea18040038c0f087e33946d58d231c52158c2b08afb00023a740c2859f00d632640d68ced06521cf435680d91bea019c67c817500b20ccc73480bd1cf6011c61281dd00fe04040af8dab1b6610fc67280b5054a06140d683290e7a079c16686ad0342167c7038cad008a007c0e08dfb045a382c05d8e170dc604a42f780b3063211a414e40bd80460004525808d00ce33e402c8e6900d6326406c8df51b7e3a740038afb02ea0ccc21f8ce5016a36ac69182a5030a06b4194873d03ce0b34676859f1c0e38a40008a4b195a06f4080825f01c237ec00f8c2480cf01ac64c8067195a06f2033c0070046292c0008afb1a4629d4300808d01b237d407b8a7f066639ec21f8ce5016a36ac152818500d632640d683290e7a079c1668e071b7e1ab46768d0102be03740d0859f0662)) (q (ReplayFast.packedGroup 6 0x1dbc53c84bf07f210b40d080030522158c2b0800d1cd238a46ea84e5077e001404a850b095a0144225815b0962030c180822d046e012c16980170b2500066df8011006a005457d8a79034212fc14584a7001e0c0c0578dbf1b56167c64c8d230ac615845258003001a32b40638ce505ce29dc612866b0c6a001c1998009005e000422c83070fb61c8c1cd87b519f20864023899506f610ac08181eb030605dc18240018cd60b9c29e803101de29e425f80151a46031c6728075006a061c194873d078e003c40583f9085a000c1488afb1496381c0068e691c5201640618065045a12c403180010176039400f8dd30032032424785f91c1602d46fa851d010e0ce400d813f0d2a043c44283d6800f32b401a8c99184a18d46d5803101de005469180c719ca01d40c383290e7a0f1c1fc842d14f2167c57d8e07001a39a40078e291cfa00a403f837519f2009c39180c300ca08b425886bb00e6008c0aa84fb027e00042fc80bb1c163a3c00389a9091a117a008c00f14fe0ccc73d8dab006203bc00a8d23018e339403a8035030e0ca439e83c707f210b453c859f1932292c0068e69195a38a46128635005637d412f80690192004200fc6e5003e001c6fa846c805f00bc11485e2806b01ac53c40319a4629e40638ce5184a01ac050401594f2031c6728d2300d600540508c24802b031c67280751a4629e4035818707f20ca439e8dab03ce167c64c81a1001a39a46568e29078e309431a8031002a32b453c806b1932348c0638ce500ea061c194873d07f236ac0f38c250c6a0f1c00182910b3e381c0068e691c521a84180823700b600d46fa805d05b2022c01e8cf900fa1c8c258804b045a16046df8060806b031c3508015060208dc02d8cad14f201ac64c8d2319ca01d40c383290e7a0fe46d581e7184a18d42cf800d1cd238a412f806f0962012c1168dbf00a500c6176802b1bea097c03784b1009608b46df80528057003c53f83331cf6381c0068e691c52017416c80271b7e01c2013cdab01c6031c6728cad0c6a33e43918dab08b203642858dbf01dd00566568a7900d632640d08d23018e339403a818706521cf448483f91b56079c61286350b3e000c007841504360a54241815b02c20d5c03b8df5009a33e401382d509121c8c0b58011801a39a4714806f002a020a006c00314ee19ac53c84bf07fa031c28c81a100d600ac01a8a9f02d2003400884ab03a60a2c0fe82c50d420bfc051815d00ce076c16d80308023031c1fe800d0021007e00f8044804710dc263802300010156323843304d500460088136807b138426580c700aa091c05381ab04f216b2008c2ff0021006e00d803c80cf139c01c406199ca036c077805901c2019a029c6ad19ca140c06d815f0185014635a8afb015d00a653f853d005100c604c81bf015212ac220400f94f229dc0638a7d0a3202cc1fe803102d202c400180810482014c03080a50d6e0214028800d001e025c229808f01220044049808d0722138c0e340b380d629e2058c2910005028665680bf193229e4656859f01ed026604c80a1037d02b6525808c8087010c09a40a78a3a0a8a051c0810ebd027e03d8064812b142c032405180a21e9a037c0950d0201ba018c1a10061021600181d714f9020e1168203009739ec53f8a7d1cd20ccc025407b843213642858df50042006404240459c160112033c50b00cd01e61ee826711f500b6261802c80bf029c04f404d852207e439f404b896e017a01bc1a105220864026804b006e0dcc20181f7089612b42ac405f81be0006000805f016d00ee454803a80cf034c0334001800203aa01fccad14f200fc1034075995a29e401f8ce5037100060678001015901260248a808017002c540407380020402038c001016101b600080e880d3000406e405f800202e202ec0010105016e00082ca80af0004111405580020ab2026c001055d012e0008144809319ac431805c808729dc31280fd0f1100f603c845a801f29f428c83fd001e0694018403b91560424127400194f2291c250800110c6017417d83da8063000c148803080730a440d08363057d005603380d68023291c5258a81002200541ae83db14f100de28985310a1a0bec1b8402595021d540058863148e02ca00dc06d00d20902005c0250016291c00d8a7d0b11006e53c801b14460aec53f402f84d20c94085401b948e006c01f8a78803729e40178a7d144629fc2a483f50bba006c0058003166605e41ef807b04f6218c2ba401b944628942a4886314fe0b9c00d8043009206dc1c6402f801600942c4402d832600b4232400b93b6275c005805d0cd629da005cd23144615245128403005203c453f84b913b6275c1738dbf004a381c73e8b331b5629e401f8175006e339467c8a77184a38a402f866b075206dc0608c9901ea0614005819b07d6167c34880d10b3a1814152804b1cd210642b98337195a077c39e842d0ede18d46fa80e702be1c8c2588459005d00de53f84bb08160b0a005c00b01aa0f246728184806700e414880ff0afd00be2c0822d017a17e46d580cc805712ac2ec40279b56097a006c519001900965118a7f097227644ef805b004a11243358a76804b15245118a7f05ce031c02a805b004a27644e689df005e009c2038a7e804f000c01b83030522015c01d8027065a03b4019802b062d) (q (ReplayFast.packedGroup 4 0x4005400780020dda002c00104e5000e04e80018002216c002890914ee19ac492805514fe0d3c18387db14560314008800d001236ac6df80c719ca01d453c806b030e0ca46568c99184a18d42cf850301f61ab401f847f0886003c53b866b1212000442d8005124a015453f8333034212fc18180ad093612bc73d80030522202c1e28e2903da348c00381bb036a028401085b901de37d404f806d06f20f4c0f2803680230f0c021400d94ee0004492804f003900260008a77124a0024027801c801329dc3358a791212000442d8005124a015453f81a1097e0c0c056849b0006049404d8007069e0c1c3ed803b08a9001e063829114f208640f6824b09cd0016000804114ed000671480311b7e36ac69180c719ca01d401a818706521cf464c876f000236ac0778003018e0a4453c859f195a339403d80590a1633e406c845902790006061822d001a39a407783f9085a0194258804b000a00545258001121201e401a856315f615840018a79001e0b9c53b866b0826032c16980130b260b3c00b800709161dfc01681630065001e53c801714ee19ac29e84bf03420a4401c86ed00be0c9c12280ab074a0eac0a5805701122a2c3ed81e30285001600a8a4b0002242403c8dbf006236ac077800f1016348c0638ce500ea00d40c383290e7a) (ReplayFast.packedGroup 1 0xa7914ee001400480030016001c0008a7d0806048a000c0010091002e00080248013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008206000088040000000000000000800048090000420200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008206000088040000000000000000800048090000420200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008206000088040000000000000000800048090000420200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 58, 76, 79, 87, 90, 107, 174, 183, 187, 205, 206, 213, 219, 234] 0x40008206000088040000000000000000800048090000420200040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
