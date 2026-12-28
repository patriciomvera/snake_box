import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xd219422825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc9d8c240)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10f18d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1942a845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd8daa248)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf0dda256)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c69893)) (.fork (leaf 0xee1a433847) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744681d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b869) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd1d9c244)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe95cb252)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4778e9)) (.fork (leaf 0x15226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b724c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x610a212422843084)) (.fork (leaf 0x110197) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf95eb25a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d88d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcdd94242)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc6250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x20238440861)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23bc758af)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d88a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf4de2258)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235462895)) (.fork (leaf 0xce18c23827) (leaf 0x10760740c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd55a3246)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x10616f) (leaf 0x139842))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb5d64234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a626c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822844e891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4e89b) (leaf 0x160eba572))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfc5f13e0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcbd9031e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1288a0)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10e1ed)) (.fork (leaf 0x1021fc3b86f) (leaf 0x142854))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12589a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2644b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12c828)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde19c31827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214427811) (leaf 0x123816)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11a804)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a22c448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe05b924c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc4581300)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef25c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a473869)) (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122814)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12223c46889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de3ac7386f)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdd5b324a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf75e725a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea35462855)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2844f88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb7d68236)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xeedd63aa)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x1b62744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10f1cb)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcad8e240)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf1ddc256)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd259d338)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0xde19c2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdfdb824c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12e8ac)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xced96242)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728e3)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11318f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21e434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce19c31827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4346)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb6d66234)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2444688b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d81b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea19431845) (leaf 0xfcdf23e2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121892)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c2a853)) (.fork (leaf 0x1be27c4781f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1131ed)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdbdb024a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5)) (.fork (leaf 0x1ae2644b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0xee19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd45a1246)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16625449883) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844e899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe0dba24c)) (leaf 0x3703e0600b916c2d054038)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11f80e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfbdf025c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c69853)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x129822)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239434865)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x143856))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12681c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39833) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x79072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf85e925a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba15426845)) (.fork (leaf 0x17e2844f81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10317b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8d6a236)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x120810)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfedf625e)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1cb)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc2a835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xca58d240)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd95ab248)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf15db256)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e43b839) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb255d2b8)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4778b1)) (.fork (leaf 0x19226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdf5b736c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x115197) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12e82c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xce595242)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21bc2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728e3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11018f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23bc738af)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b1360)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbf57723a)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce19c31847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4246)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x10a16f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12789e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xfcdf225c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x130830))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1942a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x121812)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10f1ed)) (.fork (leaf 0x1021fc3785f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdb5af24a)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e478881)) (.fork (leaf 0x16e2644b893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe05b9370)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc4d82302)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfb5ef3dc)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122894)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc838e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3686b) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf7de825a)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437831) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb8569236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12b826)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16629451883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcb58f240)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x128820)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219c32829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba16c2684b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12581a)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d639c71863)) (.fork (leaf 0xf61d439863) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2744a815) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf25dd256)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba35469855)) (.fork (leaf 0x1ce1a433827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e434839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd2d9e33a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c4748b1)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdfdb836e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfadee25c)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744a88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728e3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11518f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1cc32863)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de3ac738af)) (.fork (leaf 0x18624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0xf61cc31833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4b81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd65a5348)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c437869) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11b806)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee5d53a8)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12f82e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcd593242)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdbdb035e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x13b846))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11d80a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x10416f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xecdd2254)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1422744c821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe0dba372)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xfbdf03de)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1de3b4758cb)) (.fork (leaf 0x106a0b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd159b244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb155b2b4)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224446889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1298a2)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x114a27)) (.fork (leaf 0x19224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da39462865)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2102202402803004)) (.fork (leaf 0x10d197) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf8dea25a)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf05d9256)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc32835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x120890)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39821b7c34f1cbd0da6483890513d10d8e4d389a113d10d4e1e7835286c31954534865686bf269c3da89c886bb276c24e831086af140c274435393ba146419c43519bfe1124700434f9cb6069472e434d949e0e421a5c7270e4a058a1a1c78d0be2189a19dc78d0f5e17c43bc41c18382276219cc9dd03da0ce211ecc5b047a317219cc4ff09d50cce3d787788657276c1898a43061d0c4e18989da864b139c4ee4323858e0b040b0406788221064033844502c90c1e4ec8153093206da175c9d90d4a1b6a173c85b150e2162170c9ab1016214a0ddc1bb13b10b7646488cb02c50b6e4d589dc85ab146427142b990c60ae2168c889110e27a215ec3a307160aee1a2834702c1049609288430573219c0b342b7813a0892081c9d90dca29e436f41018202040c0b242b5901220340b142b3845a289c1144125907e049442142b1867e0cec0b042af85960872156c319063e0592155ce7d1d1908461088cbc8543084465d429b842232e214ac211196d0a3e1088cb4835b06b45ea428d835a2f4a143c1ad17a10a160d68bce850706b45e641cf839e2f1a13fc1cf178909f60e78bc284f7073c5e04279839e2efa0e9c1d31751099e0e98ba684cb074c5d2425d83a62e8a12dc1d31741095e0058b9884ab08245a1424d84122d02121c209167d08ee1048b3c8447035c59041dd83ba2c42110c1dd161d07860f08b028417078458041d195e6082c0e88ae4843f082c570415793a2055a10ec39b0715086e34f86e28433199c33489e8842f333c3f38cd0842332c40008cb2836f06dc4ec41e792ae276402c89da83b723344678162804f0bc401382f883b32c642e38b1a83a72e740b68b9e839f2eec5de81558d5605544ec41c39756287c5d641ad9792062c5e540e597122e1c50c8b5c81b32dc4072400b80162e0c5b881ab001607541048b8301b22ccc5a18b550016082406b8b8301b22e145b48b6b16ba2d445a08211166106ae5a38a17169103665b88b29141a2caa005c21701b208245a281d5166e079c59381dd162e070c0d681cf03a607640d5800b1d163a24553400b80162ad20d5c1ab158507660ec8acc83a7074c56d41cf839e2baa0d6c1ad15f5070e0ed8b0881b308240ea80d703ba07845ac8b5b16922d0c5998b3516562c8c5888b03043207440e18ae315ca2b7c56980d915a108665798aef0c81085e10481d501ae2db45b78b5d041a2d545a18b3504232c8458c8a07163508365ae8b4714262d22105c20b159e05a4568420b83862b4a104cb39030e2cea0eac0d703ce2c9206bc209041607540e881c315ea2bdc5778ae315ca2b7c56980d715a1082e0f08b048413077458941e783ce07840ed8b0683cf077458a41e195fa000c57f41dd961605ac58641db835a075457c41ad839e06b457441cf83a6073c56c41d383b2074c56541d983b2076c7448e871549076e0058ab283b306ac56041d5835a074457341ad839e06b456b41cf83a6073c56441d383a607547438e85154507560058ab083a706ac55f41d1835a070c56a41ad839e06b456341cf839e07447428e83154107460058aae839f06ac55e41c3835a2b140e181cf1d0239fc54e41cf80162aaa0e1c1ab157106b60d681c31d063a0454f41c380162ab20d6cabb0357274455b400b939a2aa2004c00914ca002a0d3c00914c6002a0d2c00914c2002a0d1c00914be002a0c6c00914a2002a003c0091476002a002c00513f2001a0c5c00513ee001a0c3c00513ea001a001c00513e6001a000c00113e2000a0b6c00113de000a0b5c00113da000a0b4c00113d6000a0b3c9d3139e27920b2c9d1139a278a0b1c9cf13a627820b0c9cd13a2277a0afc9c3001505764b3800a82b7258c005412f8fee001a094c7f5000d049e3f98006824b1fc400341238fde001a090c7ed000d047e3f58006823b1fa4003411b8fa2000a08cc7cd0005045e3e58002822b1adc00341138d5a001a088c67d0005043e2f48006821b1794003410b8b66000a084c5af0005041e2d38006820b169400340fd8b46001a07dc5a1000d03e62cf800681ef167400340f58b36001a079c599000d038e2b8800281bf15bc00140dd8ada000a06dc56b000503662b4800281af159c00140d5800e158c00240d3800e158400240d1800e157c00240cf800e157400240cd800e156c00240cb8006156400040b98006155c00040b78006155400040b38006154c00040b18006154400040af8a920022056c547001102ae29380088153148c00440a78a420022052c4bb0011028e25c8008814312dc004409f896a002204ac2bd0009024e15d8004811b0ae40024087856e001203ec2b5000901ee159800480f30ac400240778556001203ac287000101ce141800080e309f4004406d82da0012035c16b000901a60b4800480cf059c002406582ca0012031c15f00090186059800480bf02bc002405b815a0012026c0ab0009012e05480048093029400240458146001201ec0a1000900d603d8000806301e4000402f80ee0002016c075000100ae0398000805301b4002402780d20012012c0670009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x33a2142c52119ed09f613e8285042e3362142c52319cd09f62908cf484f709ec13e821719ad09f62918ce484f71484679425d84ba09ec10b8cd484f7148c671425d8a4233c2108c21104ba1514650425d8a4a32ba11dc2a10476151464f423b8a4a32b2110c29b0442151464e42218a4a32aa10fc295043e151464d421f8a4a32a2105c20b050e02f45d9827c84172f5c5ee41d983b20a1413d825d176107665eb8bda830308ec28481d90442082c10f852682ff05fc0c08069083d088e27f850d044505b60b5809d089904ae0b6817b029a04aa278c9d90dd213c2275c7af0a59129e49984a713b511ee118813908f611ba26ac04109a90e060b68380890705ac226440d89062772203c147081910164828907080e1012004c00913910d7e004835e88f318a4535862e834f0e840d384790a62150a0b7c18b088e05240e2813b02dd066e0cc8a1d0335139e4ee84eb149e139a05ac1870169165e36f89d88b2b13ac4ee44e389c62772276c4ed13b9164e37089d88b231b8c4ec458f80021f4a0d1c1a312d106960d289b68b1b00143fc458b834e150a2c0c1870bd5055e0aa81568513000414443cb82da04aa0c6c18d079501fe0b5807e8aff05a401942bf800a0afa2bcc18b02dd12f60d184bc837306e44ec406f800601ba140c16d0cfd001e0038280861b0c344ed4577834e270218ac31513b50c2e18589da8ae725fc4ee4571801227222afc97713b915364c089dc89cb25f44ee426592f22772121c4e513b907860b585b4835700242a640bd84ca02f45c88b871712199205ec55f04862dc40d5824316e2157c05e81e116c62d2c11d850903b208841058527043e2b744fe8ade83572d745b081ab03c102f65a380bd16910fae3c683ea8adf27744d6872309a515b606280c302c115ae3c585c50c5515a64ec817b029a06da2b3cc0b0de230322b2c3d902c1086e4ec86e90435158e4ec810302261bb40b345278a4e2bc2121c24316f50f1e1e38e508ac30f1c727455f84862df20ecc1d9163914262848b2c8abb073437f89d88ab7253c4994029808200a41794465846608c40b2829908ca0be22acc2c313b5155e1008a210409155671589591c59154e09e806d0405154669183211a49153e62d875b18b9152e6b888691ae5152662d875f18b901ee178807b05e5151e37e81e502ce00140b24545992e1edc64a454198d231ac62d8c5d189e28e46234537871228441c945338f5e1dd2296c6090ee9127e24f89da8a570be44fd82f48a530aec27741bf837e276225ac38f148e0e221dcc9db05860edc25a432d853a142c208431190ca21844f442d585aa277212bc299088a1052126c29d09fa1042111c80b12f9083624e817508d508261db83b90bb219420eac9d90d520fc20e9c589039f0c444ed41c387aa11d420841ad82d215ca06cc8151022058a06bcd23065a3492005c1c30a5206b40e781dd1772074c12682230016035c0ea820917322e1c5cd8b47041a03645a48b890c1e2c6a06ccb21166a03645a48b89165618ca06ccb4316622d045ab8b6901b22dfa111c22316a2095c0728b64849b095c072824d16d22e040058b9a8a532f5c5f041c397ea2fcc29481c317c914a60ee8bb504fe0a34133cbd717bd0776133852904862e040ee824d16d514a65cb824316f62dc45ca8b8914362e1a121c1dd16ce2d9410681e183a22d320eec1d104462d4a0e8c2430a5214ac0ee81e10a4e0742295c1d9163d14a62848b2e8a4f276c2938aef0b122bb2293c9d915de017457645259946001c652452399ba001466f452199d60b3c676451d9b56228c6d645019c42122471143c7878e39342808e4a878f0f1c4ee45159cda069c73742559cea002473b424d84462d5c12a850903aa2cca111c24d0a2a076411145159662142659485db165513e62bc862689e7061c0b244f18d3e1b82274c00105920a4c14444e1874a1704315444f9bfe113c70044db8bda17bc0b142eb85d6058a26bc83d151a2112089c9d907e2044c36f44d583ca0652269c9dd12ee2a344bf44c3807a01240ff44bb80c2016c0ff44b989d2277225bc7af0ca112d64ed82ad02ca013c19544a393ba26ac4608976893322e445d81628843194c21084958cbe059a232c22f046208d40b2832f08ca279a246c1e903d60582241c98b11622602136c9e704da08bc114448187460e94316447b9412080a239c139038a0672237c23102720812070c0e1008511b60a8822488cb11bc19882f8889b07ac03f444988ee0f5c208443d888a111c0b2443987d20f9c0b0442f90862a1442244218ca60434328441f855a0bca206c2310455018e112822900c610261198164880f19c433989e8880b242c48389051212059c335866d13d1100e6ff890d1c011006439887502cd0ffe156831287e707fc502820287e31b6c4ec424798b6091c62e43eb8e4a1dda1b1c36312010f263528162877b1e341de43c79c96264472643c58ec21d744f443c18f1a1dda1dec5f10f5e1de20deca2303790eee487891513d10ece46288c302c50c3e18789da875f304461343ad98b608dc62e43a99356207c1cfc7e5073b2174536885687330f5419c438788aa279a1c0c6890cfd0dfe71a81a31c6d0df66ff8e01123624740b3437b913a0b9a1bccd471ab10dd66dc818d1b750dbe72b836e86e70f54272434f869e)) (q (ReplayFast.packedGroup 6 0xab415283148dd7022c119820483b3142c0ec46e98ef21df4303834a8dcb276c2a88d308dc7154469645b98aaa37e436186130b6616b40aec34f0b620dbc36f415b82b6057447f42d387260e3c1698674801705042dc800b17ee0732005c20b00150aae6e388c71b910606155804703011b866ce88931b351b7e73582548dbb125c23546db8ace2f9236cc03708ee04fc0cb4123824623fa346c68d13b11b5e01b857e8dab195407a86508da7198433189e88b9f19742e786588da30a7c2e2883e8d9f29ac42346cd8cba173c32a46cb854e0a22091c12311ed01ae03581648d9326ac35d4327864e0592363c51909dd020604c80808d8b37e430986890d87382c70683511bd637ca0ecc0910d3907462b38bf90a3d03960e880e503b11b0669686bf9a02345a35ecc0b0e0a30320e6cc0b039a303235dc2b9073a0b9c3f185d102cd05065d68141175504564ec869f11fe04542c846b990ce174442c46b79bbe37ca35ac7e302cd1a4634889d88d67099c14646b193b2075435480f68d5f302c37e8c0c8d5b22644f446ab986630ea34ec13f03f91a6e27f84ee880335c42008d728d2f04fc20b469585b20b4c0b0469398161bdc6064687997e0a7c660444388861a1a348c6a912ae075407bc0f70b21075e0eb84bc8d1f35a46bf4081810201fa312c0570c490aa615482888d1b255c0ea468b9bee382a344c6170b5a0d3c2d8826706de0a32343c44113cd0e3e1c78a4907151a0e61d8c4e8d03196453686528cff19742e886548cfb140c121467b88ee083233cc48f08d519de2c28597020a194a083c29302c103f608380fd0c5113861d1865d09c119d605f80c102c119be23e804305e108a61138a23045119a60d68162833301ec2d481988ccf11f409f866702f2065a333c47d027e0a4c32581968caf098c3bd464b82ee05821e8c3d307a205820a7c133029e0f2a324c13302e20f2a322c2f3147e0bda321c6091116170432e878d0c551906484890b02cd06f60e48041033506ee4ec81bd037500e616580c1007115961eb85648c7309ac13989e68c6704fc243829d065a294c20746318f4a1e143bc4625806e03040b9857e83ef07dc0fa81608c3b00ec2d34619829a0f2a301c3e507c605822dbc487027e16ae0ca8a29032d16a60e281c902c9169e14e848705e100e601c817d0afd169630181e08237046408d88f68b47376c6fa45a19bb637ba143cdcd1b420a1a2cfcd771b1516766a68d668b3735346b045999a5234fa10bc2171a25151e67e8d128a4b33f468c45218a4a14822a2cc6118e9150e6308c7a86470c8c625453f986e312a298cc3718a10a0e1418c26806700cc601452797d2300a291c03317f9147e5f48bfc8a3b147428f85ab1b9d147628e8ddc8a3f147c14385a91b45147e14785a71b190a3e12e85a51af1097610f85a31ac5087e10f85a11a9d087e10f859f1a81087e10f85451a55087e10b85231a29085e10b821f04ba0a3c6634217842e33fa10fc515043e167464645158a2a166c63b45158a12166463145098646150c6264323864614c461c43238506149c614426d946613ec27a826c8507096c28a8c1284b700cc1418bfe806709e412d8bea801f003c006816900aa0c8c01945018dee077c2a344af92be25321e1c9bb0edd03261e180c882b3147c0ac43c78a7e12ba0e8c1d10b6d07660e88b7703b214245c7427983a209e42808b7886ff0dfc1e345af8b5e0f1a2d9c37f0b65185e2d785b28c2737f470846119bf63842307cdfd1c1d18366fd8e0e8c1737546f446059baa379a2fecd97053517e66b78d848bdb35b46c245eb9ade360a2f4cd6d1b05179e6a38d5a8bcb347c69a45e39a4234d22f0cd211a6d177e1428d088423320410845dd990608422e6cc5918d9172e62b8c6c8b93316463745c3985e310a2dfcc311889002e0058c1e8b73002c60e45b796ee09e20e8c5b703a22d3a2dbcb4b16c509567328254851b398c12a427f9cca39a2133ce631cd102f605e8c06841702f4602400b817a002c60441dd84162fb205ec5b704ce0a3413f80bd03ba2eda2dbc20b17e116d61058bee84ab399c12a434f9cb20d3a1e3ce49078d16ce72383c68ac339142b045b19c8615821bfce1f06fd16be70e837e889b386c22645ad9c321132150ce15054114762d58dca853736a414d42959b4e0a521bacda506ea14746d9437586ea37022d5c5a90b56367c28e8dae8b570dd46de45a99b12169e6ba85a59abe168e6a585a19a7a167e69385459a22148e10b8cfa850b3334142427d999609f213dccc904f51486662825c842f0a3c29085231986085c66945238a463382290c52119dd084664982108477324411d4221991e0882292cc8b043d0a3e2ce828f0a4a32242a28c988a4b1494653459d98e6166e62f85999892150e61a8531984a149e607851597f60a0e12d8be684f32e340ec425b8a1214541418279175e2e2c12d451597ae2f62284cb750a032d2c5af418195be0602155cadd0301095615582550a2a39ca12ac2551cf50aae15585010a2a39c2280c2551cf10dfe1bf8e330a0238a21bfc37f1c7911362268e310a02389a226c37f1c750a861508e2f0a023892150c37f1c710a6e14d851d1b6d0a6e1ba8dc4852b0a5428e8db4852b0dd46e14287850e14746d8428786ea36fa142c285050e085c66d42878a46) (q (ReplayFast.packedGroup 6 0x17f46eb84031c15014e06280530afd1b4e36987930ef121d668e86e48d57277440c855e888f04f422384168a9f31a42a0854f0d5521ce28581fc90e3122446888c708211c36605870d181921be1d68c6489f713ec2c5486d91ee2a4c47c47518e5e37ac2988c6518f208846808d171a5a350c6a88d651af61f341ba8df70c2614fc2a285210a8e16642cd859f1bc237cc3a847558f721aa43aa47519c1a16b41bf834f0d660dbc2b082a10b43381c70484031bae1682193cdff1c0224743a840d79a46349406b832690d7262c3a0485f8462080a408c20303fe098c2e386268f071e0c09246058b0e18123cdc86310211ad63cd86410d3e1ad4480485b8c821f8c480435d93b60ab41ae4859846a08bc4f3484d802e004415d4843802e004415d414b8462052c3a5484193b6129402c830a8ce3154c0b2466b8cd619c41be472f990e098c64240bd8e5e02f441c8c00817b02f460c4839981630345fc8a2f17ed1d466ff87511c0112ae25589da8e6f04fc39b4835820a059a038c1fd00e207fa1f0c1e907c21c720fdca3103f520ce2ec86d485470a8c144439987322772418c9db00b20edc18541cb8396071c4f3482f916e0d2c4c141e18b76078202dc85315122152025c1650812023c01ec04b00b600f405a482b87360a74013482597ca149c60a8c17039a2fdc28f4821874a210a305c2c30c1511c62388678903f1eac2f88654903b1eac3c0c5f10f01206e44e88a30719205e354895711ed1e9e3d386610cb120560f381b690231f6436248058572059c3f1885c90070e844f3460b87360e4a302c9d90f7207520f2cd2d0aa207922e6c995034917262e685c918b631746298a39188d043e314810f0c4d17d65b885f501c90aae155860a85370a6c305427b85361812110c22104f5082e1058c188e5f02f460d460b8e5e182a1bac72f1bc90a161ba8d771b2109f613e8687050a342a3f4c27d1a0d1cc613e8d0486eb0dd439842959b2a0a52255c957095627623aec32b0eb91d4e00a87e88e1f1ff43d6449981721262004c95b001116f63eb87528b4b033c38743e38e3216f42d2414f82e2053a160c3e305811d4622c87508a4f16d429348018ffa1fec0b147ff935615323fcc98f09c91fde38d82648feb015c18547f383f604fa3f8cd9305291fbe46388c104851fb64ec895702251fae40685d505cd1fa630186ca8afb15f417847e1901627723efc8c113b917be2c385ee8fbb048c0b34499816620243f284988fb71be417c47d58fc61a440b347d387b60f740b047d1876e0e523e5c2ab0c0916263d487fd0f950a0e12d8283075e07345fb405d80ba16244ec403d807a012410047cf9af61f363988d8f06e91f2e3e4877480bf008400c8409013608a202dc05b00c20802025c04b00be08023e4c7210e3e058a3dfc04b0f7d1f1e4cc85768f8b098c3e1c77915021dda24cc4990fae163a2cfc59f050d1f066eb8dde8f7f017c0ff408d811a12ec0b2419f833e27fc0ce47bd8eea29c43be47b392ae231449947ad92ae24aa026c1fd009a080a3d0cc4f18c900263dd8008881308c420444ef867a140c277479f92a2256c188476593ba14640f684e68a93205c40d81628683316c62e85490eca27a2160c34105220b04365479b9162190447f444f935610321c3cdff1c02113c1c3479985ea28f4179473f85ba1cfa3cbc475083d1d4622b816512361d42014c07b005205923c8c72f1bc51e162e381fe8f0717040b3477388ae0592378c6f102051dbe39189af1305127e24f8497135624023b5c5bb0fae058a3b3c90114f223ea3afc78b0b8a189a3abc47d0ead1d761878313093e1f9c47b475b8e36263c4c147598e4626b44c147578086065a20fc2c5083d1d4e14f81c28ea3000c0b3474f8fae262c423474b8456282c113474984be07f23a2c13708211d0e3fe87fb06951d06458873f9356260a0f2cd0d1a5e33e42a341df981630340ef81e502c9125632e84948e770a5c17c437393ba13f41b9405d80ba276a39cc299081d1cde27f81c28d8f13fc36346e18f6e1ea411546cf8c120cca362c6cf10811a262ff87768aab155436241dd82822fe44ec8be5039a07746008c148bfb155434445af8aaa16ba155c6e10bf90a1e15586e1050d0a862aa82a08a3b050415586e103021a1c28e8df486eb1b841ba45b5828216d2290c6870a4109ee343827a84fb1a1c13e45df8d0e177a105c14104151cce0a081dc806706040a08032817b050405e421f83021a1c0a0821f1ac1085e0c081410d0e085a191c14103020c8a284c1410302142212ec1810d0e050412e45238302050429145158282060428a428382820604141425b8282060412d42798282060413c40e58282060407245c38016170a2dfc00b0b7d185e2aa861686ff15541bf45b38aaa16ca226c555089916b62aa85ac8c170aac30546058556181214ac6e105290a6e3708d9905351cc61558dd08e5f0aac6e9472b8bee17ec0b1471d82a20f2a012c197004a06722f7c5ef03591c561d68c688e2724e449e89e88e1f03442c284208e171c7c39089d90f521aa408d816301be07520c6c6f9031a279a384c7af0f011c1e021825f0b6d1c164ab89328e070b2416681608e03277439189af0abd174e2e988568dff2e243328b868beb2d1c2fa8b48821b219c08688588df30c6c18e89e68ddf) (ReplayFast.packedGroup 6 0x148a28ac86f023a1452072c86f01c90ebe08e83ae8b8704742e1400b823a002c6178c44869f15041a7436f8a820dba24fc3bb1a8511c608e8c2c88cb04746154463877635120d3c45d08c2118c22f81a708e2276a0d3c465093e046409f826303de069c27f845b08ba243a232c119027e116c22e88c10d6a10444c589ab1305069e22e845b08c2106c10181a70156119424d89da8d6b143427f826481270be40138093081111961178803004e11920e3c259038e067224fc49f0b82171c08c877703de04fc4ed852988ba116c230846308be12ac10686dd0936276446089ab121e13fc46d890b03fe07f403886b501560984401800308c9127e08c813f08ba116c4878119027e118422d88c508ba242c04988db14ba22dc27f846308be12ac4ed820d0dba126c24f830506020c6c18f89d911e222243f188eb02aa229c20482030796096413085290a2222fa487c8c113561534206850d0821231617c88930cde231417a490b827e13fc20d48e58b8a1e2c47180f90c4d238e3c5856b11c611e208cc9db02322392276c9dd09da28d412143c987922222481c9d90f5e161c1f848e588c6117c22e846108b61b744ee88db115e2392479c38b142a0e4a478c69f12162222476c00f05751f6e40187da91d707bc3bb48e588c2117422d845f041a27644ee846309560e6409f84ff03da236c4da841b04862434444876702aa1a9434f87e307961cac15d816902c62394131878d0076065a472c5bb114f19bc01d82f1092a229a08cc45b08ba27744ed81190932236a471c0470e6f224c178411991860464230845d08b6117c23186dd09561cda470c9b3102d003e01d80c5001d164e08285928e6f27741cc813f09fe1cdc4da841b121a2402029c03b00a5236e09f84ff082123360a283ca919315b41c4466f874619ba0aec5410b660572452c9d90b0a1bf42bf48738a86088242ec8c10add215e52282ee8f5b121c0cb4715812a01b40b24619855a1912096c12d079516fe24382ee8ae704fc43945419ca626d472a43bb9a72203c69d4279823a30b42df420598aa150209ac9dd118215ca090c1350c31047661081ef184504466238c530e2904264ee84fd067a090a071c7e3102e31c4466841913ba0814071811f13b60b0c088834904f207bc06a80d10fc61d9c3208c471bae35746a481211ae639541be8deb023a042453e87af0c0e1de2091c04105e504762da80bd184230b42df8d391c8227746c38d2518660eb427f8c3f0b96090c629821107aa31a47098c7d047609f408e83ad0b6a02f46168c33187e314c6348c7d047633e4398411d8bc60de42f487cb0c1a17f47058df70f221fc46bf8d691aaa35146988d0f1a350446090811d0d89038e3f187671aba042408e841913ba39041028d49119a361c08f8d25024235cc0f78c211caa0354068837d1bd614e45278e1318e21eb469c8957102e33e416780e31266311c4ed8d0f04f212bc53e87790f461ec42e2883d1122223c1dd4109823a0814084812110ae058c08889570245215e40486c490ab277445284e28aaf10242ab472984c61de22fac9251c2612ba13cc86f0bea1b7c5ae82788dbf0e8c39444af9866170c1d685cb0422177c2f283790bd216d405e8c2d187e314c6348c7d04761cc468d8d311a8a35546b48d7f0fe20a6c3068617069e1b7c1b785b10b5a382c6fb879106ea375c3e6893f1af620946b28c2b1aa222f442b8d4288330814090811d10161b12102c419040a202c2a64205883208144ab80d501a21f8c3b3864112362334090833d12ea0e6c4ed885d0586228c1c984d911921224499441981aa03443f187670c82277414e88cd073613f419e820512ae048c0888155102e243c48d8109024207bc00288db0ab224cc24484191056133c42a89570c021ebc25748558722228c42a85db0812089a46dc20501aa03443f187670c822774466839b067a255c0918111102e243c08481ef11b618043d784ae91b70e3c4ed42058fc61d9c23a8205027d236618282f88dd31ebc37448d180820c7c3cc420581aa0344102441f8082107a084c1210211233e3c88df6919b04843f188070739070e14e81c28c9705e4325412988f604a2084c7e30211232e2a285208f2f059401f879691930a7427e8418918b011c31348bf858a1be44f3848f06290816320891b053a142c2074129881205940478204823f047c0948766917b30cc1d68c3b0f4122e627f8202916b04fc459412f87aa13fc0854121824204bc3b348b384be1baa446c7e30ece04bc1ce472d876e02ec1c64729876e02ec1c8458f8bfe22322a4c1630a92163a257c9330ef2122453e87930f1a1ca44a384af0e5922b609b812a84b721bc5b886ff04b522ae204822c915309e4437cb470c022d22093cc3d189e21ba08ec11d024e1d9a453c8930c55215e63c8d2d04421afa34bc7311a350dce27e83d506e628d4276410b88ee1a5a084c10b0212215a452ca570971226e38b871902c5092e156824b0df1225609e81fe84f309e437f488d8f1a1de23b5c6c50ed610ba444c8fd150e23fa443c17902ee0aea401c397100522063c5877690ff08846328c7890f31f346ef41e58a4a079243bc6a91205088639782208a431cbc290423b8e5e08ea2eec72f0bb908463978210842f1cbc10b457f8f5e165a2aacdeb06ea37dc2aa86131bbe)))) (q (q (ReplayFast.packedGroup 6 0x27fe1a5878281ef1fec4ec80f30b76200417586a501ed169606885a493fb13fc3e982428dab12ac4958487059e0bc2366c5d913661b3432a86d50c82222448086a113f71f8c24a49f9867a0e6c2d049f79aa635746b249f59aba35a24f9c47b0a06012a4e1c559090e270a491c115124519662e885808aab04fc24382c3009a103c0fe85530b8e0ab42aa4421892a1964210469d89fe1a723ddc7bb0e7d27c63e984ec93df1f4c46d484590ce21124f6c3af0a612486069892086470c8c1d6854493c3228c25a460b867a182a469c58707e1230e4c4854c88c316b415084608b2f222c2f98596902f16b4242474591a61d1224cc7fb09311f664d987e51186205a2c6c7e30fb216324bfc1dd08c921ae41284648e0734bc24f462d8be224a22c5cd0113a113de1cd839089b7125426d862c890b0dfc150834f0ac209fc1b78254874f1514357897a84d3121427b83a704d2162a17dc043090e0e8c38182fa8b7f1e2c395877681bb058c06e83f089e7278429044599bfe38041be845908ae13ca123c0410b7d090662d8c5d048221aa090c171024108f6161823d048e09144bf49eb80760bd24a8c7cd06ea37dc2dc86131bbe375c2018950848b316c62e824504820ab24f2c7ab0a59278e1ba8df682131f4c08449e192f615124efc3af0505275e457897d1265105620a8a57081d275667c89db1a1e15442cc41e599f207924e9cdf7052a1e4207cc0f90c4d1e564ec8bf9039a14222dec5c50cc21e542de49a197ca27645fc81cd1341274668b89a4937726fc49784891375273e1d68c64939b137426481fc8f5b010c3d6425184a215e24e5cc7d04751dee388878b0ef513ee29783a109f527263e487ab0f79271e1e7843d121522e609f88b8938b1ea43e487bc9387010c48f49c1982a119217ec2fd05e126fe4978a95125526f618c873a93770f3c46d49b98a0230324dbc487121526be167891e934b34b424f42fd85fa0bba10cc2190c810cbe19788589343147c1d7499f83e207cc0b0499b9aa235924cbc1f51c01265639187bc932307fc50e8200931b0e5c1d08803039609640cf4983875e30f2438c871125d25fe40182f692fb237c46e883e92f70ebc29f4979840609643ed474d93b21ea43de874d11aa1c2c495485d90ba27724bbc2a112eb15841b749738e2624ca4b6cd031a2d25a63e68d011af6345c6b289679a5a127c6a846e38dc6127a3eec6b10fb91ad66058c0d03be061c35a49658f521ef24acc7911c82256215fcc790441020e0b282ad057d01fe041807e92c71024103496180820c7c17a495f96ba2dc437f832292b71fc4306879112b337dc4a8ce0b129b16b40ae47db85861f6a4a4c7e7062513ee13084fa9287175c24f42f785f227fc17b469b8fa61a6a49bc93d0e260da44d288fe926313fc09f84870fa610423eec1150fb9235646388af108f121c46d468b8c1a1e4434585fc8e8b235442341f588ae11640b2412183ea04822eac4ff0e890f8e2ea83e292531ebc2998a7d0ef1158e35d86b901a2158a3adc8c113561d6a493c51109ea16522ccc5470b31248e4d989d90faa205a490c0cd057217441bd491f87460bc23fbc9dd131e1fda1b9c9dd067a0dca2b8c7b10ae124764d0854c8af715ec48cc65f08f1245e11a822f1006024a29bc8a3113a14da2b1c21b13b2059c2c28562922b0ae417349118fc60e72390c89b1101174e43385d283c31c840f0490f934627a2475c1870c81236634f891d111123160f787768ea3246c2c646c18b762002315cbf70ea2276207cc0f90c55175e68789db19f2154436041e18bae078245fc2e503351dfe131877e8ea3148c3a848a785721704217438d9126222c1c6486f889a0572435c24502c9155617c855505e911861bf856108c11e0e405886a8ea30ebc36d81808dc7343c4ed8d031a2e1b8a39fc8a10ae104b60a2812c8e6f04cc0b0472f91e21bf63cd87828d6b1bdc37e816687c304cc1f046878fae1b1233ec0f30aea1dc431345a5892a16942c2865994da19622cbc80101f7227444240f582660f2a079c0f50c5a03cc07d859681eb03d408285968beb277419e867c895f04fc25745bd88f2011c2d8c7370c55168646c83928aab011c2404217842e16622a0c913123227a2294ca89107911861a7836f0d65116e2ec89b300b50abe6f58df30b41069e2d8836e8233116c22e8119027e12bc0d3880b0bee17ec157871b0e7d0abe22d845d023204fc25781a7101617dc2fd873f055e17042e3811908b6117409f880b121e07bc22e845b1216028429489da855f046422d845d027e202c487845b08ba046409f84af055e069c2fd834b08c2180422f880b0bfe13fc19e85bd107e224c17c838d060a276a157c119034e17ec1a584610c02117c40585ff027e117422d838b055e224c41f87d711b6243a257c50d131610420d3c1a70f16046438d87768777098c3bb41a78232202c0d3411d877604742a085f4851f15041dd811d095d0a1e2a08554850715041dd875083030474437828282830eec437811d0e5e0a1c343818102820a3c6c545b98a8216e22fec5410bf914761dd811d10de1cbc28e4599877616622f3c3bb0bcd0de61dd8378806721bc019421f877621bc08e872f043d085e437811d042d0c8e437811d06451426437811d0a1109761dd811d10de1cbc12e452390de) (q (ReplayFast.packedGroup 6 0x343c63f85df0aa208ec2f287311a3634c423185e713b625846c3813f075a30cc71f89d91bd6384c6388c790442175c24f8d570bd61f2c09280a1095602b42568917078e080c29e82610a7504964fa8d7f0fe21e441438df70f9a184c6bd85fd13ee382c4ea8459074e1482086cc6510e5028e05185f081ef0cf427b40a393b6276405180f7090e13fc09f840f108e0f740f682c311160e9436a82f7012600ec182893105760e4401581ff125103de25589d90146121c27f813f081e236442383dd03da0b0c0b5812502ae02bc0ac854b19f22f9439980bd04f211c45ae88a9104a119462085c918e208442ef85510e9a044463e823b0e62178c6878d1b1a62118c2f382c302d635246aa85eb1bae311c4ec848709fe04fc20788d9024a22f463c82210bae127c6a88d6b1afe09ec6198c3b075a2fdc28f8e13021a1abc1d7853f0a8a14844ea859d1af60a5414189d912561c3c07b87ae8507361c6ae8282821b31c45ae88a9104a119445e8c790442175c24f8d51090e0b0c4b08dd71bd6152c70984590c1a0a2424384ff027e103c46c81ed12560b0c4b0870f10fa1fec1b5885513560d2c1dd855511721024002810d02cd0a266c387f10f2237dc70585ad06fe0d3c359836f0ac20a847038df31bbe1f346bd8d5d1ac9056636a82f7012600ec18281ff12620aec0158394815f028424384fb03da0b0c0578511122e1f6c12c88b882af02841ee848709f607b416189d9095602b426784ad122e12c40ac88b904c609643bc87db0dc2114c0ab41258b8a2204472873d024905ae24384ff027e103c0f6839b0c3a169c0498931008e02243af81fe8147028c4ed411d91be237436241179ad6045a08dc32f0811045e6bf87f105360a1c064c7cd1af6031e6ae8d64814728146c382c30aa2100c67c8be50e6602f413c847116ba22a441284651882172463882110bbe2fdc28f89d91bd6152c2558e13090e24ac382816b0fca1f6408b8c470222343c63e85e504761cc468d8d3108c6179c0518939127a17143c588e3133a1de43d887a3080a0c44480884913460a22051cc33117a0eb461d8c790442175c24f8d570bd60a3c1d282f70632047416189d9090e258417b831908120c1405186d50076152c255892b1a1e1f640f687051b0e02b452784ad072212cc06489791c8226ac268811b02aa031a08ec1e513ea35246bf87f11aba0a6c08e82831c820ebc4d587831316106435a428f8aa212ac6878cf916ba22a4412846517ca1ccc05e847118821f640888c7d04761cc468d8d3108c6311c45e8c790442175c24f8d5704f2172410885df0bca179c38284871b0e0a3c3a2853503c905ae4ec8705095624ac2438a051b0e0b0c2a8840319f22f9439980bd04f211c45ae88a9104a119462085c918e208442ef8bf70a3e37ac2a58e130e4230cc1d6874d1876311c08888bd18fa31e411d82210e6234042f1887508c6179c0b581e51a9235542f58301074a0bdc18c8d0f1aba04746b48e411afe26ac3c1898b08321fc435a829b13bd0c062a58cf917ca1ccc05e827908e22d74454882508ca31042e48c710422177c2a884ab058628146c389d9090e1c14390874d022231f411d87310bc6311c45e8c790442340443a84630bce05ac0f28d491aaa17ac6198c3b03da1cbc2a589f51afe361c3f8829b075a2fdc5ae88a90a3e276435783af0aa233e47098d491a1e3574141428f8a9617ac1d68c331a1e1f6462387e5080633e46f58e131a9235446b58d7f0fe20a6c306828f0d5e0ebc29f85450a4227542ce8d7b0f9a0dd46fb8e0b0b5a057472089ab11ae2402147cd490fb2311c478840316ba22a46f5854b1c260ae43a78e411aba0a3a144c88f0e25079616189f882d712ac1618a051b0e276424387050e421d3427d81ed1256152c0568a4f03ca0e9436a82f70076028c180831b06320c1425688590722343c25980c902d625e472084d1018e0554481416b949e07b416188d71112055435280c702c6133c25f816b05121cda0f2c0ad19f22f9439980bd04f211c45ae88a9104a119462085c918e208442ef855109560b0c5028d8713b2121c38287210e9a044463e823b0e62178c62388bd18f20884680887508c6179c1d681ed1866100c5fb851f1bd6152c709872f0d5e0ebc29f85450a42079424f8d570bd61d146a483c91aa235ac4ea8d7f0b3a1fc46bd829b0f9a18341ba8df71c1616b40ae8e410f061364264867d0b8e04fc4db878503fd25e662381ed058625842a8840318e22d744548cf91bd6235c4448155018e357425f811d143a27cc6a440c78e96089c01780c6897f13ec0f68511097e25e23c2c0a1122d1d1624384fb03da0b0c4b0839b0a061b5417b804701460c6c18c885913e6098c50e87850c4d0f264ec83c910ca218446b88890d4a058c2dd80f30f621e8c389472f96ba22a438284ab05861544478840319f237ac2a58e1314020e6c6a4872f131639046878d5d051d0f2621787450b760f22390c939127a2764495878b0e42238c440899d0ef2036c3d887a30ebe1014188888f0e26268c39a81a4940b12ac4ec888b0e1e24ac3fd8721140a03dc3d74a0583da12ac495893311160b0c4788a0111e20ae4445839b085e1d142dd88890d4a2002500c6d505ee011c19082b90b1a061c2e0810f055a10bc131847a8b1b0ae4320858d02cd) (ReplayFast.packedGroup 6 0x8d611a822f0fb511561828006883b17c449444199af6274c705428191761c7c3428699050102b622f80ac882b116470543c7986630ec29889ce86cb35ac6bf43359c0e1212182c3cf09fe1d92125cc330a120eb446542498a1e13d427340ad800e02b44ed84a513b218b208dc859066a046a056c1ed000e12ac4dd82cf015a18044ed84a513b21ebc3bc8263078d05462b681510e9503de12582490df1018e04d8062815b001c05689db094a276431640ad83da001c2028a4f0a5e12ac05689db094a1244161830513b2055c07b84ab13b626ec0f687fd0ff6105425289d9069613aa07bc0f707220e5c42c8415099222dc253893d127208063d785f10a661de44b882630f0e1cfc10083110b8e10ba0f0c5f703c10c16161830506ca0bda20ac3cf136e13fc20e84e6881b0ab419543c7890e25841e34405879e211a1e4c9b918150f1e09f84ff009a271a1d3c2bb09690dee1d2838d060a0bda1b7c3450d950d3e0b382b90b010d36188837a82af222c0ab427d8bba09f2108c21104f90cbe2ee85de864708442ef427f869e09fa133c34f04cd0c0623185e685fb118c6ab428f88c63552105c20b08e102f605e8470847731fc11d4289982e1192143ca6f0da5042608489dc850707bc3bb40e184c6038213cc8c313b909a649389dc847b15fc4ec42218ff61622102c0110ea504861ee812083bb14bc13441c7891613ea030c0610e2902861918520813f027c0508414836b161432941af9366248a0d4c5411c0105ce4ee81ed024a27f2051c4ff0485001e00388c111aa2772003c9db000e27744d5840d090e1fdc09f854d0a1a103c05080a30e02134c0f784ab095224ac09f8487059e258448b820304b209843ed80a708a2114c114816d898605920b5c125008b0b340224127811205b204bc0c300ff025c03f411791221f1a05ace41022d02be0b9817102c1001e003804313b60e8c24382fc80e30b0c1d186df149e1cb2003c4ab000e24aa029cd1b1a6101160b98052800f17c44ed8127014612ac05784031bd6152c68789db0aa233e45f28733017a09e4238800703ba119462085c916ba22a44d08c3d040a17742ef85e5024e30cc29889cf18fe08ec3988d1b1a62118c2f380a3092612a40d4823d188e14fc2a182210bae127c6ab85eb00e227d46bf8d870fe20a6c30682c317f2073425584871266258427d81b50dfe361c0f689db047a100c61982c316ba37ac2a58e1316e214540d785211af627543e683751bee382c2d6837f02ba0d3c720804513561e0c1b785610542381c6f98de10b3e04fc27f88d712021f8c3f289ff01b6037c0d8818b02d60e6c05a82f70f7e0ab205ac2c307360bdc156811b011a130c05a416b9a9235742cd40af82d6121c27f813f081e13ec1618961092612a40f680af122e22e4114825909861f6c229845102c905ae24384ff027e103c161896113661f142db8047007624c40f9816b0aa601340fe8165055a171c002845705ee222448083a50d421f9426d41b589f6276c16189611b0e07b424984a9047a100c5018deb0956384c1db8d5d036a354c4ea852118e215120dacd651af61f341ba8df71c1616b40ae8e411356235c444890102aa1f9c189811b11721d2c12c85110fb502d604780b48363108424a877108f101c64ed81270146124c25484ab10f6121c3a284fb03da275c09f84ff0b8e07fc03882350fb506a625580a313b612a4249812703c226cc1618a03090e24cc3e2896109f606a41db88d712021f9c18981ed023622e20d7c5150a4227544fb41a993661eac46b888912021a8435387e30fca108406f816283371e4c3c38368824f17c40cd875b000e028c70981af0362276c161848711c6152c5fc8b5d115226845f28733017a11c40ee8465188230f4102878b1c82311c24984a9047a049c687855119f209e42e485dd0bbe179463f823b0e62346c69884630bce06a20d9c9971bfd06a64ed85511a1e33e463f823b0e62346c69884630586121c4b08deb0cbe11646eb81cd17ca06a44af863d0ef106c63c587110eed06be4ed82c30956121c49988e30b7a24e449e878b0ef218ec3da863506220b9a0d4cd870a8608842eb849f1aae17ac4fa87cb1afe256a0cdc78b11061fec3fe889b0eed05ae09f87c50d4e154c0268773111104167058e411299001e2558007125502ae3ec872a800f001c4ed40459cd60952003c0a3015617c405184a9059e06c40d481b3035e001c051849309520b3c0d881a9036606d40d784ab07420e5c141816b03da21641158511027e2632003c2f7063e0c6400380a309561aa444487d90f5226cc16782f7035e121c38287c508e60ab40c38641138a1de406f87870dce04142ec873f0cb6226449b400783da1024116822b0a22121c27d86f904b2001c2398045055902ae2438493095206c40d481b3035e12ac423813f09fe13ec0cd83dd07b6071c207803b02c21f6c0f980a70156115411586a9111104961a3812480930894024822a82d71ea4470816b12910a0e17188be82d7228c1db86cc82b326c42b84157874a0d341c6412585761f4c09040a393862fdc67c854b17ca1ccc05e847104f212ac5ae88a9104a147c2328c410b92049446a80a2824b27744d588c10eb6121c20684d30a9a24ac3808dd703de1c94393850d059e20046238111027e103c45e85dd13b6))) (q (ReplayFast.packedGroup 6 0x15ce09f850b03f615ca2dcc8691ae5169606a80d112ae216a25bc5870c0e12da035c02500d507fe04781fe872315b403f434383da216410141bf876e0e420ddc1bb037e01441a145a38ef229f43ba45718ae224ba2d0ca29037115a63f3830a893b38fc1ba844f0f8216e219bc2ad01520cc60478990854722bc2b44247863e091a10fc21f0a96167a145c28b0545019e0b2829900cd08e64ba849d0b4608e4150411b846208cc08d8331066e059220fc47d0032006c20f458b90321d022c4c7a30f620c422c0c259040515fe12f8409007a04e41f94449827e112224ecdeb1bc237cc1578e0d102d00be01789dc860f276424e8059060d15f609980a9040515c654c892c8ad3255c4994561851e35a46bf85e90fe20a6c6a88d651af625422a7cc3b022231542a7455582aa1aa4112435b853a0d6a0d4c1a91bfd153604284ca8a8704fc13081948a7b098c3f9450983de1c6c4c8443f93ba206425143c793ba26ac35543af84be1b62192c8a90b6a30044e0851f075e0f1c6198509075a21ca15bc019003600741dc417b91460edc33f40318c9611f4235402785ae009a017c5190649009e21f89dd004e202c0bd4027805e14f42a18a55118e10fc4ee880b1356153415b8d49089e375c2aa87270e4a15442f8878d0af6009c2b78c47079a37ac0184555887e150c46389dd1356134a013c45906fa13840134543887e00bc23a89dd1356202c460854d095d14f6017866e89cb138c01e44cb827e1d2221fc3d50a7219ea21dc13707e503ee40380fa88330a9421f43fb857613ba01cc7ab0e4600e21fccd65083216b21fac3790bd10fb64a28116871710ec6f540a986320c7c054435d854a0c6418b4343828e0592194c4090652216207bc675071502a605480f6860f09c42b442e1877a2fe215bc83b106e0e6c2be8342852b26cc2e942658fce20c210ac2b91222059a017c2d7005d05ee4ee871b131e099201ec409007a05920aec20f042a080a04cc78d056d00e63c68780805f13944ee880b005e231c3fb8701188e00e41e689ab09a61c9c39283fb1bae0fb46ff8deb053a35242a88031875a2d7445485b5017a30cc61f8c5318d2002c2e589dd1016152c6ae8e3f18e20ef44e58bf919f209f43988c010bc6146c1bc88bd0bd20afc6808875051e35a46bf827b02b900be27289dd10160a5401c8c7109ca27743c684cb0e361c8c6238b5d115216d41de8bf91802146c45e82bf075a02f46198c3f18a631a400585cb139609f42f887790f6a18c4393872503de01b42bd844f1bae0a746a485511016152c6ae8e3f0a1a26244c3896b19f21cc42f183790bd2340443a828f1ad235fc13d8031147e0ef445682930532111c0bd8099052622b41de817b0532054c405849d0b2e11a4017822d044a08cc204843b00a20d72018cdeb0062057214ac9ab118215320aec15d1af635942428d5082bb0a543c88df70c26382c0ae844d1c0e165c6f98d8710f100c66ff8e0106fa244c35686b8805f0b84018802f13c1026618380510812059404c82b282f705ec0b08057060d0ade3958776849f09c415b406d8f6e093a01cc4e513ba202c4d5853b053200e446383f507f214f4269403989ca277440589ab0aaa13942278a3f13ba202c4d5853b052600e4246850d00da0a644568161010a0e8c2a189908aab23042a6453d83de0fcc1d182310a79151635e870d10090b862ed809905c20ab40b2805109f5150e11987968a830144187453d84661e5a1c8c56d072114ee4ee871b0ff1113e4ee880b089d094e02b848c849f1e342f8877884730d44703417d84721be20bdc17d02f502a6129824f02c9029e05380a90af114860f8814e8a3707344e045159002221201ec08b0079086648289070431143e02e80590ca113ee3f381ce89eb30ec3d082be841b11f410641d18a4e27040e8828880db04f41f9806d082d138e11884e289cb0f5427244ef876e2322272c2d70a7219ea0bdc17b02c1138e09e83f28073015c01c44db916e1dba267c71b0f12132a132c4e515360992265c77714e61df225fc78b0bfe1dda259cc65047512c6463892a895b240453d88fc84031cc410044a78be21dea09ac9dd0e4626b409a44a19a620c0224fc119000d1246438892a891718144ec42c7858e27aa242c9db1a1e15444e8434f8b820d3a13fc2b90df60c4212ac27f04a902b608c80ac88e707b427740cf819e1692238cd7b052911964ec87af11a5118e3f48d1a83ab27643d4858703a9117e0bb80f482a326ac28d815088ab15b43e844378b8221121f0c17707c10a36165866e84cf099c146441d91e2227444485a50cfe19021bdc6f30dea27a21b7c4370856138a1abca59048508d6072851e8403346c0f2cd31051d06c619e839b11e5054619e83568227162c6a840ad815a010c25589bf090e26ba056c455116e12ac00389db094a27644998939127a121c4df849109420b0c05681c703da08d408984df099617c420e85330e4a1c9c40081e50b420e941004113800e276c25289d903da115445b84ab126624e449e8487137e262c28c80ad09de1e6c2f887af022612944ec87af0be207b44c588b70ede146427782c306de128424881c7046a12ac3a581510a661de40aa837b0e4a25c43c389030ed61cfc18841138a661de44b887870e7e0c4436287d7105e036c06f81130361) (q (ReplayFast.packedGroup 6 0x11ac0cf81550f5e255c2868119114a164414f86f705721b1204fc9db05860edc4ee81ed067a0e6c1ca80c50186042203ac42b00e901de68789db0aa21792029ce13057e1fa44a180530ac1012e03b8d870096222c3c587930f0e29c43c68263113a201c442871113b60b3c3fd87fd051a0edc052836b013e276c4ee81ed0a32052c19582ad0466077a04fc0ef100e127c4ed809f03bd03be4ed89dd03da0c3c18f8319081222e2052c9db076e22743fe87fb0e220a3416789dd03da029416a836f00e902964ee81ed000e028a04fc231046617f414c816480eb10cc185400793ba071c4ed83b7113a1ff43fd8711051a0b3c0f6809f13b622743fe87fb0e220a3440389dd03da0294430831106d2253c42a88c7038e276c1db82cf03da26d428b84c112021f9c2b4831308ba001c16f857d00ea1152052c807111627740f6842f0b8e0fda04fc855117204fc24383db07ba145c288822f08aa02a4401830f013e029417481948137276c077809b081901de3c589dd1b0e0ddc1b883830a5e14d444581ed0f261e1c538826313b622743888807110a1fec3fe828d00ee22e2146c05d00b2079c11e89d90f5e1fb4175827f0fd5077e4ee81ed117101de4ed80a905ee0c4c03b8487081202a4091404b83be1e2c4ee8d8706e20e0c131804a83bf276c4ee81ed067a17d46c381df070a0b64093865a83bf0cf41ed83dd07361152025c9db03da11ec281804b090e1c020edc39b08a90746326864f07e1066628c846c81770e8c4ee89db0f16098c161878d017505764ee853903da090c2ca888702ba0aea0bfc13907e502ee02181ed027e1bec24388b9116a05fc0ca409181221e345f240918f16276c0e888a916ba02444ee878d07460b0c0f681de8123074439981db0f1a25fc05d8bf718022704357869311522d743c586230c3e098c0cc80910ae5066615c84d7053e0a32070c98b0d7902ee0728b7111522d74165878b0f5e05d405d82630f7a07bc03d83a3008611f4070808b0331076e0e888a916ba1e344ed878b08de076c16783a303bd076e0e888a916ba18843c6897f0f5e1ef439385ef03b61bca0efc1d111522d7402187330e0e22d43228bf7063230040ef89c088df07444548b5d0c2a07bc1e0897f0f5e1ef2080c9db076e1d02070c26301c211bc08046bd8d7a20fa03dc04308fa0e8c165807a8eb727645fb85670e911d4e2a789ca85db0bb4174841080cb04e403282028c5718ac29f474f8f0e1e4c4f4436386d20d8a2a4c7e50a9114861f2852084a3071409c82508e9b13fc1e785948bc317846878d1a8a3f22a428f43a7808a0e9a3a4cc0113811cee1d180f68e5b20041d986f2878f22c41e347018f321cec02089f28deb23ec54c88f88dcf314c634469f915e255c47f41c18d3e254c37a86e68287050c0e046e597f227645f287008433255c43b41b5927e24ca0cec93f126501a63208219036901960328069033912e625c89dc8543343c3f48d1b0bc21b941bc828f1ad217e43e5860d1afe1fc43c88df71c1616b41bf826712ea0a847038df31bbe1f346bd872d1ac91d1623d847d083e26f40b2415d81ea04cc0ae474193b60a9c420473f8e7e276208bc793022d1cfe25281b68c93276434f8464829b053432441ab893606aa2a0c9db055a12942a086a08cb3170432c41ab8a2e06aa39bc4a9035513ee25584fa81af1c4c2ad405393b6343c06b80528e5f213c3b346638cc6226432a472d9a021c12390c7af019d1c7602384788e2b0a5c17b471193621ed44aa873e8e1b12ac40a4705890a3542025c319063e012a380c1cd06490ff64ab88f087ef0fdc1fe81fc827b04f442f45e393b60b0c2f146fb827e1eb2379c957125516c64da89ab0b290eae1d580430b4d0d3e1a785b08ddf11d408c846a8cb3197443386588ddb202c40780a28a03013428046e193ba230430946df809a00d2098c13111991b6645185d9103d093627e824d053a243420d41ad8ffa06b236ac1370e391ab61ef86ac8da711f416288d08d9723040f681ef078d112614984488d8f1e2c44d87768d7b0a7c146410393b21614376810287e707b41f946b39182255c49946ad88fa0b1436e46ab87d20aea353c5db0bb2089a350c6ef02c91a664ec89570435157e4d58852897326ac3098a7f0abd0d5e4ee835709711a1633581a8821f26d41cc409588f2043c41a407d80fa0254207462f84c61de21a7c0470c5d076612f81d883ff142c0ff40a381462772066c0d5019a034c1a7422389fe088c4ee420b8416302c05e873317ca28b4606467d8912251a0ddc1bb13b1165e40385968cdf1c8c40e465f83da1b1a1c8c0150721196e4fe89dc8a7b1e2c29e420d858a08320acc95d02b1092612489dc8ca7202c3ad4651930227722b4c2cf0ad1189616c862487db1e741f64305860a27720f0c80d03c10f8e40683e28b7316e46b841d183a221aa30ec39b0c39184e3ff89dc86bf14e416581b0803b007400c81de803f008c00f81de80d7227c4aa835e806b105c035819c805700ac01a89908c0f19040b387e30ecd0cb609f832c8bfb01042fe406382960adc03183b8865b121c196460591621ffa2fec31f0c8917de4c9899913d1179e25589328bc70ab42efc9db0626280c18a45dd9c0e38fc43745d787aa19ea2e9c08903d607f22dec231038a15e20b7c23102dd) (ReplayFast.packedGroup 6 0xa4c39d46bd83da13fc4b146a18242197c0b0403380662702345c95712651a16090865f0ce919b64578939129e24d22b9c7b70ae519ae1bc85ea8c430a040b144f7858613da30ac39b0e29180e31089dc87c70f8c33585968ac30b7c18b41f98a6a145c0fc453f8d0a19b42b0452393ba0cf429f451b8652300428d85230c2a180a0bec17d055919de1d0852f0725138616181b3064e13842fe430d861a0bf20a1c171028519ae38b84be85930b2432f406f855a01bc0b2465f8086121c149891e81ff199407f465b827216aa327c4ff088d193667c85948c5f1fc415dce410d1503de1d182bb01ed02ee4a78939017503de22f80f68c4f011415d46238576049a310c12510a9187e4f6855a88533004214455f988e157a30ac1cd130500fe161831f007d181631281248baf0b5c29c85d682bf057c4874603989e156a2fcc9a505f917d64ee84fd13e117be2b4882a8bc30b040df45db87360eac38e85a68bab1bd40aa81e688ab0e6c16184548b8707941cf8d49134a06c468b82c31a1916566808594857b117c15e455f9306157a2dac98313d916860a984a5009516561c8828e8afb31c42ad4143838a050a2b9c7ab009115a616189da8acf058432583ae86ef142c1ad40b3816202cc1bb440d91621032279cc47075a13ca2b0c66b06fa19cc0d444f5875a13d22afcc4f0ab70eb443f4431986610c22a3cd031a1e1b8c68b8d5105fa35ac2fc827b0a9635fa037c1c900a201ba1c1cd01070514fe27e84ec86f701741bd44618d861182298c893073620fa295cd030a49149e23b88da89f31eac41944d786e21bfa1aec4a500b20edc1ae44c78042008c4ed82c3076e1502012c477004906f60ba847d037913062a889da894f0c34180449f82ca0ab401f449385121d6c5f2403f874600fa241c23111290cc6119833088f709dc2a643bf97ee0efa147c28f061b343c68b41cf839e292418642f59156176c2af42b386320aca080c6f905e902e618c829905e902de18881a4813302dc05c87270131005e2438798802b276c00b80150d2a040206cc0d9085d11be131825f0c4d11b614c82f686d307bc3db877485130da44e082891072147a025c04b13b1117e16189da88bb26d428c89008867144428b86f8807f00fc322443193da0eb443f442b96e21bfc291442993820732209c97b039910364c5880b0eb10dee02c83f084ff21941bd827e86ef1cac3c684f882230ddc08843f78a3e25ea1f9c417147e104a1f2c5f10e461dd21e3cc47075a313c25943bf81ca3004144875b17ca08d2095c36f13062f942b3812a85b3170c16c421180160ddc2e48111042103c607889d880670394019428f9a660a3a17ecd3305f90c066998300873f34c417e43958fd217821c8c7e91a390e1639885e087071cc468e423b98ce08ea105c20b187d02f605e8c3e86ef02f4620400b817a002a0c0c1810a610dc60c0853e86df060461e43699152149a194c8a90b69079e4ab81e6813f05dc04f431d8c0a277218dc3c713b90c1e0f486d485d70edc36c419d916e0672093c3cf0cbd035e06181268023004406b414d83d20532174c6010c5d0b662e482d88423272c10842d98ea60842072c0e50b690ac6638832305b2002c15885c9187e30cc3d584a685b302f4105873317f22f943d785f10f1a1de216acc47075a1b9a15fc5d913661d52159c2990a550ac6623800b075a172a146c493061d0a2e3d584a684ef143427f8650824f0cfc09341e783ce12ac4ec81b914521c3211cc7a91329089e4b787bc844b017c2a0421d83da138a0d1c59f034507e613b83bf0e6d077e1ee85d4836f24ec2ad41a39bae377c36185ad06fe08e412a419f895612b201ac035010e10420ccc809073d05762c387af0d0104ae0e689d88213277427f83cf03da00ba006c013001a0ac410e40f58e06343c2a340f1822a19dc0b340ef853e0aa2075c3bd004e276206bc015052624c205dc905034502963e489e4813f0fa407a409b8e4a14ca048c1ef0c0214ca02ac8510e5d014e3c380d70e9d012e2d081b6800f024405d8b5d115216d405e8c410222311c3c588bd0476002c2e4827d00ee012c131800713b6154468789dd0a7214d42978c71057e1fa468d8d31060202944ed82c313ba293c2978535076e07b428c814b013603bc4ed82c3076e14640f6814b0136293c2638053065603ac02a80f100c60664159828b013e0582077c4e701de0f944ed82c3076e14640f6814b01360adc02a80f10c0608941c884290d4103be195831d06320ca4113843108520c2a052c9dd090e37ac7098d5d1c8202944ed89dd03da0c7418c8329117102964a180a513b60b0c0f68d4907361c02052c5b90ac1027e0fc8482800f001c4ee81ed0a321d32029c51913b607b418e831b063209b413a8062800f1e2c4ee81ed04c6001c11888b8800f024405d8b5d115216d405e8c410222311c3c588bd0476002c2e4827d00ee098c025809f1a920de44ed8053014a03bc007800680a735742a58d491bd627740f68e41117208cc638805281df27740f684670145001e4ed82630f161e343c38793013e02944ee8a7105860edc00389dd03da004c32d400781de0f9c2b683fb02ae22744038007110903be4ee81ed0145029623e82c313ba1e2c0f6878d04c60d244218887068e003c0b084390266117c183812b02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x375c6c380b5032d056e4ec89570f521aa42c889b30fb2176424585f10e22198c3e483b3057e1f740ad87630e9e1c220edc95713ba07b411087c5096222e41098338832f0804317415185860df422c831f06261f9c47088c7052902d66198b5d09260ca405e854f18e2272a008c0e3016a30cc5ae849318760ca405e854f078e0dbc13e83ad188e313c00882a1021a0e5467c8d010722129c4ec8e1313b61ebc2f880cf13ba07b46ae89d9003a255c6f583ad0a96148c0a888c7022a065c44e88070d75065e4ee85511bae361c305817b18e20df4465862f0a4a269418640b598662d742498c3b065202f42a783c706de09f41d68c47189e0044150810d072a33e46808391094e038c00e8e1313b235241478dd70a9617ac6ae868f04f633e46808deb0f5e17c406780b51b0e2274242867f1aa20df40cb40b58bd602d44a18d50832f359415d4011832e038c00e801113b21e3436741978a96038c00e8b5d065230cc05e84930a9e30ec1e38c47075a384c6c381971a9235745ae8329017a124c2a7836f04fa33e41c283790bd230ec6278c7110fe165405a89431aa100761a989dc8023038c4ee801113b6276400e832d118e0f7437982cf067a076a00ec9d918662d742498c3b13b6038c19480bd0a9e0f1c67c836f04fa0e145fb8be50a3e35241bc854b0aa233e47098dd71866357468785e90d2e0794347827b18e2343c6f58cf9188e313c1d6855b128600746a886af1aca13cc23889d509f9038e071823913b1038e6198b5d092630ec62383ad189e038c638887e85432d74240425786da0bba0f1c5eb0f9e1f2c2d940e393b20ef407189d9111617fc0f1418d89761efc0c641e390322274275809b03bf1c9c28a41a383da04f409f804d055a0a742e982c71261038e07189d91b0e2fdc5ae8be50a3e30cc2498c3b065202f42a783c706de09f41ca8d5d03be375c6c3839509d235241bc854b0bd21f2c09388231866101414f813f079e121c12b854b1a9231c41a88d871c26375c2f88cf90b2a1a3c3f885490a6625bc362894310c6354435a8d6509e61f3c4ea81a283bf0d4421a8d4906f2077a0d1cddf0b3616840d141df9c2633e42ca89431aa20f12071c9d90be2255c4d588c110160d0c2a589d913b630cc5ae849318760ca405e854f078e2fdc5f2851f1bd60dbc13e839519f234041c885f51aba115c63885510d66122416189ab1182361c7098dd70b8606c43478d490fe2233c0ef84df108e0a640f1896f01c6250c35a8d5109e635944ea82ae83c727642f8853283bf06c46a483b70022071c0f684ff1b0e04fc7098dd7096a0e4c27780c501860e5c1ee81df0d360bb414c851703c609641c382a0868714cc3d7888d022a033c21082b90b0e06641a541e383da13fc09f88b9068606540f1840888af31c467c8d01072230cc67c8d011b0e384c6eb854b0bd21f2c4a1830d0d1e172c3f88dff1c02127448d84570f9e1ad44fb84f313a910ae5ae842a8c3f0a7446a85ff04421bca21ac50b0c65109e2138435082d17d62a884a08983229c0b3448d8be21ebc003877888bb117442a448196e21bfc315429593ba0a541a484ec832f27740d8833d01ae0b342fa406589821abc30f403b875a12ca012cd510bd9001623a81970076011c01282cb08921234032804d040607f40b285c7000a0a6424a840f0902024a2e4c59d08be1fc42a585eb0f9e17222d9cddf0b6517263e5849c855f37ac6eb8d5d0a960f6c15743c59bae35742a585e90d1e35943e587f10f9e17220ffc23303fd02de1e280b689af0eb46238c3316ba232c26b465f9bc2168230fc4f30b3116ce2d083750b6517762ad861f0db604ea230c93f12650abe2cd87cb0f9e167c3088ddf055e1182274c33d024d0f4e3e587f107a5124e194849287a7233c3e78e0b1bbe37cc2a485dc87a30f4c25283d10d2a1fd2004c9a9001110561ae84e887c7069c12a4335919e382c2d685eb0f9e1f2c6ef83751be60cd200ecdd71aa2359423883e3119e0a14308859b05f6166413388cb057a25ec2d6801d082912f622184bc847f384c2d6417d847e05f230bc2851bbd0aee23882ba89fb0f8c2cd828487c7375c32f437f9bae0dfa040c08107c50d6e27e835a8c0b35441ed87cb1aca117c3f888cf0c220bec12a82bd0b72185a2f6c5eb06ca09ec30245b386ba17b2274c5b304a90dfe27486c30b5a0af41bf82548d4307343a44033839a00ca342c60d0fe2256232fcddf0cbd18be2f4868f0f9618ba2e4cddf06ea13a4361835d0b91197e6eb84e90d8616b415e826706ff0dfc322c6110a920d446f546178f9e16b46ef86c28c1f377c27446058c1a1fc41ae88cf0bdb095470585b28b971f2c3f8860d119e0d7470585c984ce16ce2d681a6850b35ec142437586ea183a2d0c3751bf115263c8860e89d31e446fc445f9ad636021edcd690bd9002e00585ca86df002c2e4435d9c7e185a183ce3f0b65069e71f81a685f7390430b42d39c8216ca15ece41034d014e457805284ff15240b1420790c209fa0f8c5a113b10606161835c827702fc0c0409f83e2027a07bc3d3060d02fe144836e8103020432989dc810302fc4ed8a4f07460b0c31280430d0a197c350864503ee0204156813b09fe097c0428231040d02fe4ed86050c4a04841d182bd01ee0b4c05f83db09d20bfc090845f05f6) (ReplayFast.packedGroup 6 0x179425085d71c26071c2f881cd0dfe37ac6eb80b9081222e44c882630b8e1de43d787a517f2147c05384f301f2275444788911aa606a400640b993b60b0c243813f000a008c0108319053202e403082f7081e011c1d883b51126112c42c881081bb276c16185f1090e04fc44580fb0ffa1fec1a583bb0b6e013409e804100c20594156836708d9029e4ed85511a1e0ca461980bd0512153c4e583ad1876311c627887f08c6073428f84f30dc60e7c34787f105b21794250813f1bd6375c22c83351aca35446a98d49042e07fc0538b708157276c00285d71c2615446878b5d065230cc05e809b17ca0a2463882d90bca153c4e585f1090e04fc27f8deb1bae03740828cf90d2e12846ae854b02ee17a46c387cb030a1f1402681a31a92079405541858f560f920bbc5f1111603ec3fe87fb1391056e3d587230f7904163d585f103de1dd204dc9db000a15446f58d0f1bae2d741948c33012202f404d8d4919f231c42f880270f1a0c8c07183c11c2615ec3bc85e5188e0b543d78379075a272c5fc86970d42079461d8c4f10fe250c6a88d5d0a960f6c3478d6504f611c4467861102b617c43c6857b1116190c07d87fd0ff60df41a5810482b7361c19a84e1030e0df204dc48713b604fc27f81c30be21e3414187790f6e1ebc0ff809b034612ac0c98185031e06ec16180b8815735746eb85b901550546161804507f5047e1178580822b011c40840e38f1a1f0a06ec0410f8a16da044c08906b227ba055c68f03661a12053c487027e276c1db82c304e2016403081c50462051c203813d0af2029c2c081e704c207d448087e704ca0c4c25486f880c30594030873880f307bc0f684a280c3276c156816500f2177a006cd650669001e1db84f6800b00141828cf916ba0ca46198091017a124c2a7832f18e2272c1c2800d000a277427f89db0aa230ec5fb89d91bae343c34b84a10f5e17c419d8be5027e121c003800d000a01844ee4007988e0eb40f68c4f0ab6250c1cf80070a722772003ce130ef2098c00388b9009a068c5b882371a92135c6a889d50a8e167422f86ff1bae2d742a5865908e20f241bf825d0c2d026e243813f03da13fc14e81a303fe12440c982cf0f32169c1568355090501864d989d900c20784243813f0f521aa427f896503da255c3ec871f0b221c2c06e87c5009a135429c849109620a64338841680c31ea43c687bd0ef21c7c055404f9aba152c2cb83db0d1e35946c383d2800b17c44ec87af001a276c1de855119f22d741948c33012202f4249854f065e343c2f28c7113961a5c2508005086a35240f2823902a230ec6238c4f075a21fc4a18d510ef21e4c3c382630f7a1c9c0f78bf717ca147c09f8dd700c2255c0278e130d6624ac08f8d870b9227542798c0b181a1a4c405855d003a19f44a583c3013608dc3b6409b8dc219642868500809f098c161804e805b202c30940058be227643d7800d13b630cc5ae849318760ca405e854f18e2272c5fb83bd17ca147c2a88cf901220cbc68785e50d2e12843bc82630f7a1c9c0f788c112ae026c11c8151188e313c1d6887f12860e7c6f58487027e0b0c405854b0dc226ac2cb850d01c604546c382031a9208dc32c802d1c2611a40024151827e0b0c26c84dd0992202c3bc8847044e098c14f82990406273420485c70a6217f208fc74309d5038e14e883710760e6c2f789bd05e204a4023846e812302f41b7408788ea0b1414c831905f1019e1cb880310b21602032cdeb1bae1934302406191de23a423282dc805b343c68087051bae17ac3e58c330bda00b4032837c805b375c1b2859d0fe21f3c4678ddf0c221b0c20a402b9a021a3c68b87f1134a266c0f140118ba20d82006c011005a0dcc4ed8011005a0b5c23b813f0a161b4c30e829d065a0e6c2b2840f067e02241bb80610a7a14240158689001900b601685f113b21ebc3c68778805b00b44ee801107aa149c14c89d908ea1ebc2f884ff03da13b4443806704c61de2033c13f0dbd00b64ec83bd0022276c01689d90f5e17c43bc826305ae1ef40f7804f90160f3424b8477027e27644608957135609dc223804d0216019c156842509aa074c11e402d802200b446389d90f5e17c409f895708ce202c4d58277022a00141318778805b202c4ec89db00220b5c4ab802d0f5e17c423b813f118226ac0678277022a104408582b9053e013c0b3817b086e19641c6823705d20244101404f8fc6047c3a8402d93b208e4008802d13b60f341f0849708ee0b5c1db846b02f2188c40583cd092e11dc09f88c11356128c370827703de12bc0858447084e021c21184250e961024119804f055a0c5a05ac64b001d00b64ec802d002223044ab812f11b20f54293829f13b217c440589570e221ebc11387790d8a1e1c3c982b9040e161411e402d918226ac26987250e4e165c4ec89db00220b5c46089ab09a607bc405827712ae04fc22485f10f5e1de408a826303fa00140bb864b005a13ba00ec9871239004600880e313b602d42f889d90f52277419e861f003a05ec305401d93b2255c3d489dd09fe07b400e87ef035d02d600881e101c600740ad80e30022276405a85ff03b502d64ec89db01c6277427f80110f520074348868d00ba0edc0a88d5d1a922d741948c33017a124c2a7836f19f20cbc2a88d0f0bca0de46f5854b1c26)) (q (ReplayFast.packedGroup 6 0x72e706823e8393383422641c59c160b4a0e1ce0b047d06fe6f08df2837b384c4bb41b99c260bea0d9ce1306b906b670985ae834f0c041ed41a386f20f6a0cbc4a10bd1064e18085ea81eb03d417e419181ea354a033c3a100cd04ae09585dc81d704ac0754087810e1e5a006c00d13b900b601689dc821f26ac087401d803a27720a7c4130c55002645080088287050c4ec412b806604aa080c64b0d5902a605483370272080a04bc9db05860edc02c814f002a01141958161037e1be404b82e505c6096432d854080ff276c4ec8059076e0b0c1958015098e129429080450ada06fc0b0899f00fe0b7c17282e3049215042d48101029209bc0dc418f8aea160c0d640d98ffa222c40085bb01b1037606e8162830b0edc161815111e6129402c8205054e15820bbc80b116e262c3b7417199f225a20b6c7a30f0e1de20adc2b707720a644e3414b82960892020c31f0082005a094c193032204a208ac24f02c1041e166861c806700cc2494105837a0592071c9d917f2038a07bcb5d16e21bfc1b8402b97f2276401540eb88620732071c1cd07ed03763518380818f17542564099828e026205fc9dd135622c44c5880b0ca102ae4ec8b5d06522fe4350842b0dfe2dc40958c4f18e221fa053c8af0d15026e063845e813304e42de409397ca02fc61985dd0dc9022644e867e8107083c1e5407d812e0582037c5f101c5013e2908626805710ac209400d8a720f542764005801a0c14002800d101600ac03c89db076a0ec41db88a300ca05bc0a9880b0be2121c252804f0f6e09ac03e82a505fe01bc13585050a0e18e40e584bc80df020c00c81c90112010403786650caa03740368542810705bc2048165027e080c26182610452110c21683f280fb276c049880b094a01f428686e080fb020c0b785f1090e04fc03e84090406098c3bc404f93b6228c0a980930be2121c09f804f0fce0a9418482f503e201041de87af0e5216aa027c9db094a020c0b78153009e1434370404f890e04fc03e816d115500ae002800d13b6026c2f882c3090e04fc01581ef03d6013c05389db060602644d58222809f276c252831506560a9c129402b800a276c161800d012601940b785411a1e10d46a48c7116ba0ca461980bd0156153c4e583ad1876311c627887f0c9a202c2a882d90bca0de40e6813f06a2375c6ae802b17ca03ac3db827104d609cc12d84f30dc63544027850d0dc1013e11985f113b6129402684c304c2195c11487250e4e144c02786f907160c52075c00513b60034161809300ca054c05c816f0a820084405813f1156130c28686e081bb21644f385130d4d020e028831f039d01f60108445053201f4041409993b60b0c252830b07a2015c08384108057152c2f88551004e0fac70980990b2e361c67c802a8127276c1618487027e13fc1e781c70c9e0fcc0ad809303da047c05c83b1076a110a05cc01900361502053c1ef06d214cc0f8409b82e203da049c153094a13fc1e781ed0a32018411984c304510226220847f03ad01963d58994805719340154061887a10640b240258e461eac3ba400d9866001400689dd015630ec63889db0586230424385511bd6343c6eb8b5d0652024405e89ab1016152c2b784d3188e0b543938725075a272c13e807700c2000c2cb8d87014e384c67c882b12c217f462786971a920a7c449887f0942079421b894306fa0092030c00513b600344ee82c3118204fc4d5880b04ee134c0f7811f090e024c5ae8329186602f400289db001a277416188c10ade0b540488c71139609f403b813f1356202c13b84d303de047c1d687250e4e311c016854b0be2121c2a88deb1a1e375c131826100c2102428485c719f21a5c38885970942361c0328d4903ca17ac3e58d5d0d1e1fc44678611013626242f884590a7e03e423c88290aea022204dc04f1c163544183894304aa21fc0d38c4f0b5a30ec709809b0511024e10184090532018420783a1012502ae5ae832905121a841708be4814f03ac0de409b81d62f92044c3a90695019609f839b106e04542d340618532103c4ed82c300460084225845100c20ec41da89e6801b276c2a88d0f16ba0ca461980bd01362f941448c7105b217942a789cb01560eb461d8c47189e21fc23184a1000a175c70982c31bd6375c2a58943073e17ac6ae868f04f600340328233046e08c432c82ad064e183417d8255057a16b470588cf08e235946a88d49053a0e6c17b4065801a375c4ed85511a1e2d741948c33017a026c5f2828918e20b642f2854f139602ac1d68c3b188e313c43f84630942152c4a1839f0bd600140f684ff1aba1a3c13d85d71c260b0c24381cd1bd622e44c882630b8e01946ae8c71075a30cc5ae82891876311c627887f1286152c2f8888b100e248436780f906fa2fe4306851f05f613cc12a89d5057a354c1fc40659b0e01946a4861d011100362a589db0aa2343c5ae8329186602f404d8be50512153c63889cb01560eb461d8c47189e21fc2318943073e00140f684ff1aba1a3c16c85e50942175c70982c30be2121c6f58dd701ba361c3f880a70032010446885b71a92098c6a884e10019029e2a589db0aa2343c5ae8329186602f404d8be50512153c63889cb01560eb461d8c47189e21fc2318943073e00140f684ff1aba1a3c06e8d870fe226ac460871105b2) (q (ReplayFast.packedGroup 6 0x2441978385032e0a6c08686bf12ce35943e7837517f200240e68c71119616642cd859f0cbe011c0e181e3068e0d1409281db1bd602bc02b8e0702a61cfc0a0806d17c902766c3869703ca1a3c3f8829b12d201a605883051bd5011e20183750cbe049c0fe40098016001405f80090736002c4ed82c303da276400288af0d16122446889bd13e6098c02340558be21ebc3bc40478be20cca004c00b000a02fc4ec800b000a22bc00486f30ffa1fec4ff888b100e0c140fa82030d81002600581ed13b200140048a4f008e0424101848d00160014457868b11ba237c49c893d0e2217c43d7816d0ef20c44131811d0d3a0ad42e3815d0c3620f2023c00b000a22bc4ec895700121a2c49c893d091207b44d585f1101613240b68047027e235c08e858902461de40ac8263109604f4026815b1201011e005800513161e6c4ec88af0d1624e449e80ff0e2227fc18886868013361c2a5800b1a920eb45ae8329186602f416a8c4709261a0c259809104fa33e41c289db0aa2001420180470016276400288af0be2202c345811d127a24e443288610b121de43a78008808f0c146f58d5d07ea31c443f864d0d1e1fc4155860d0372099c15e81c30192259c68786be805f0a74243802e8017011c00587170e32165a023c4bf001500be42b85a68017002c32989dc801717c400589db05860e6c3c585db0b4e011c2d1863b0c6a1d7c416882705cd004e00980c3074d002e145878b13b6032c2fd8779005e002c2fd82c30b8a1e2c243809d05260d3c31e400b98e2276c2a880cb0f1617ec3bb877913b205b467c87b10ca6152c6a480690016032c2fd89d90f161ddc3bc816d0f62255c05389bf127224f446b80db06221d7c447871302be1cd42e6400b9bae015444788910352357400540558bf627643af80db00aa1bca005cb5d0652002c19184930222272c1c2866b1b0e1f2c34787f10a9206e412a82bd0386233c1828dea80ab171446a873d053e14a4368402f819617ec5ae8329001631c467c832313b61544329854b1a92361c5b886ff125200cc4ec8bf90222272c10283850b2a19ac0178dd70f96343c35f896706ca1fc40e587cf1aba3592017cd8718e2276c16180cb00aa293c29a852f0f1617ec3bc8b7112522d745fc89d90dfe08146a4854b0652002c67c8323006604444e583850b2a19ac46285510ca602841d280ab0f6e14640a983cf0ae600bc0a3840b05ed02ae6f58d0f0d7e259c1b287f1055635740b840a182422a24107406996ba0ca4249811113960794687869680ab276c02a83b7019605a416180a1074a055c47980ed01d20d241a281f702d61e2c2fd806913b2255c324846502aa155411689b502fa1aec10a8a6d0ed20332050c5fb0ad618f42d140698aea246202ac0551bae361c5ae8329001631c467c832316e21bfc019811113960e142a58d4913b601a41d28d5d07ea1f2c1618551188e194c0ff8d0f0d2e079434787f103e21f3c6b289670d7e18b4055406980d201546eb8b5d0652002c63880cb19f20c8c5b886ff006604444e5838513b61544329854b0b8a35246c380b317ca073412d855f0b2a19ac3e5862d17f20284295896706ca1fc40f887cf1aba3592034c62d13b1015638880cb0bf605a44ed82c30ca631c44578211101e2a24103820f074a22441c98d5d1146044c3d781ed096e004403486030a320152108c0cb133a22bc2fd816913b6194c638879b01fe3574089815d03da1254301851907f9083e4ce85fb0b8a1d7c41e80db11be15c2103c8af13b203fc4ab81ed0fc6242422e41218bf617143af897d01b615c207fc5fb13b2255c3d785870c921082065c5f101fe032c36340ff8be2276c103820f000202744ec862c813b016413883b705860484022856d02c2055c04e80ff0ad5083e44d85be82a304840a8400b988e0eb4005420793b61544329854b1a9231c46c38b5d06522dc437f85f10066044410889cb125227645fc8205072a33e42ca866b1a1e1afc4b383650fe20a6c1038c7116ba0ca45b886ff006604444e58d490be224a44ec8bf9040a33e42ca854b13b6154468786bf12ce0d9410883950cd6361c3f8829b1aba154468786531b0e05c41828dea840f375c0e587cf1aba3592050cc4717ca07340504205988e146a089cbf9085615446a48b5d06522dc437f80330222272c67c8d0f0d2e079420186530a9607342af811316ba0ca45b886ff006604444e5821119f20e143358d870d1e1fc414d8d650f9e0dd40dc8267057a070c4f183051bd505f631b863f0c9224520a3c2ad028e05f41154203915e255c35287b311ae22220d9c7cb0fe206ca100c957115e1182058c0b10401004632e80108403375c0e541718a9635240b880b08327152c0c941b3919e15240d941cb8c1e19140dc81cb04a907c66eb81f0836706cc0e183e283ff17f4122846d048107f66f581e283eb25f415141f18c1e19140dc826703970af40e181cb06a237ac35b41e789e229a410d412390ca21843cf89728193361c06489e28237102408d812283c706fc0e581ad04ce06f42018e0683b706b40de82668393381c0e441a79aba069a06ec7c901b9075e4ec8bf903ad02c64f186110372095415e8403038502960f085970162032c05241d7839a092a095cc330255074e19486a10925073e1df80e5085105060a08de10a39) (ReplayFast.packedGroup 6 0x15e3f3818707fd0156004800b000a202c4c584da808f011c2f880090f561e343bc404b865230cc05e80330a9e272c6c3805f049625b2023c04b008e0294004404793b600242ec89b3008e37ac0058005115e1eac2f8871103c2198c02a88a305d608240bd84f908b6198432087e30fca23d424a828102c6037c49a866d127a1c4c2fb80b680ab276c0058c3316ba1bfc5b88be50276096c19480bd0066153c02b803b012209f403b80471bd6129402a854b1aba343c6c385510a8202e40c38c710126118c0cb805303ae25b402f8d490a060b0419e839b011e0a74083835b027e0bdc4cf808c80af00240f085f10f5626cc0238deb0016001445789d912ae033c0ea868d00ba016c1958321055a061c320858d00ae086202fc64d0d1e1fc414d89671aca1f3c034405380121eac2ec85f10cc61c444d9800b000a22bc067864104321f9c3f1830b02ce017428781c10d021e9c42585f700a60a1a02dc00913b2255c0ea81e10be21eac0058005114605ec22d87d500af1f9431040558012002c0bb800480a71d840d24047801201bc02340518f5626cc45789d90d321a3415c858703320372023c0470097277400485d9001600143d585f10e2204d4331898500a619ba023c01b13b6011c14e802b8a6a002c0e3839b0a0607b401540478036011c4ed80490be200243d5833d0016071c1cd85030bb226cc00288af014a0e4c45183b50a1e016c0f68357066e13ec366404980121eac2ec85f10cc61c444d9800b000a22bc4ec895703aa01544e2819b0fca0862023c0650011006e00480471aba343c05289db0aa2152c6a48b5d0dfe2dc40058c3317ca04ec19480bd0066153c0488d870092361c4ed85510a9635245ae86ff16e2002c6198be5027600242ec89b3065202f4019854f000a02444ab87b90f7617c40538663127a24e467c8341065e12cc2f2869707ea079434787f1053602c43e78d6512ce31c400d40498dca1e5411d827d072a19341fa868f0fe20a6c05887cf1aca259c4b68c7103ad011e004800b02ee0012020c8eb0431006e5ae8be504b6002c5b886ff0126006a015c33705ed006e67c86be8013002c004844f0009002600d800b000a276c0158009005f071c161839b0a0607b4198829d027e0bdc08f82ad086602641f784e68037006c44e85f31032002c002878311161c940ef40238a961a3a00dc00b003602fc002401b8016010400282010056140c0f6893f001222bc198878d0be215a42f387790f6e276c1cd80470036008c094802e808f0ab430a85a902ca06ec0c488d08083002c00280bf0016010400481c70056140c0f6804501ae0e6c4ed81f90586121c3e980488083002c00280bf001633e41d68b5d065230cc05e82d5188e2f941448683096603dc0868383012209f41c28d870a9601046ae8c71119614ac07a81930d1e1fc414d80690f9e35944ea81908083152c67c800b075a2d741948c33017a0b546238be505121a0c25980f7021a0e0c048827d070a361c4ed855118e2343c46586bf0b3203d40c9819101361fc414d8d5d1aca1f3c015800b0586071c28181ed0736010429a84d9090e0122020cd87005633e400583ad16ba0ca461980bd05aa311c5f282890d0612cc07b810d07061afc0048c71119603d42a885990322026c3f882c3067a07b437f8b71039a0e6c002838f008e087c5fc87af0082121c174804a809326f4024404b937a27ca024c331053a121c09f824705f2106c08f816508a61be2015c00b000a113c01589db0aa2352400583ad16ba0ca461980bd05aa311c0288683096633e4687869703ca35742a5868f01220cbc1c281a3100e01240048005115e31c443f86bf12ce3594238829b009601a4142859b13aa232c02b805f100e222c0058005115e1c3c10181f50b761cb202fc0e317ca06d41f6858f036e25543d286470699015e13889db03da14640c080628097002c002898b0b161c943938596809300ac4ed85511a92002c1d68b5d065230cc05e82d5188e014434184b319f2343c34b81e501220cbc1c285ff111600145b880490dfe053c08686bf0326259c6ae854b01f635941b284710ffa1fec14d89ff00d20a142cd89d518e2232a015c00b000a00ac05f4049801600145ae825b009610aa015cb5d0652002c61980bd05aa024467c832f1a920eb4623854b005601241c28c7113b61544687869703ca19ac028868310fe357404e4051801600145ae828903a6012e5f2820117f1012663889ca8057002c0f68cf90012001440589ab005609c44ed82c300b20edc0fc804909b21344297805f080e052c2f181470fce0c3c255819d10da02b40aa8045029a01cc08a404999f200ac4ed800b001207e41db8059058607b40e380450026121c09f84ff02a205ac34d811f05261444219828d0fb500ae00580050a9607b46c38b5d065230cc05e82d501220cbc6a48009075a311c2018b710dfe00cc34184b3070a276c2a88d0f0d2e35740f281970d1e1fc414d802b00161c44002880b0be222bc3d7868b127a04743bc8787024500ae5fc802b021a1afc4b38d650f9e0dd40e68c7100ae232c26c84d10b32166c2cf865f038606b412a81bd1c0e06fc0a08deb17ca12940b7815300da012c024805100c1015e6c3855100160eb45ae8329186602f416a8c4700661a0c259869703ca1a3c3f880050806)))) (q (q (ReplayFast.packedGroup 6 0x23cc01d8005000e0d7c3c187270e4a262c40580490be207b44d588b10b4a0ff411c89570ef203f407c87a30f62171c007800113fe15d42c180950c5219a405d8673124a045c2c4836301de1b12007c007009200cc01d8005116226ac0078031013e123c08c815510b20b7c3ae899101ce131413640178022013c4ec80030be2063c01d8005093227fa008c03b000a000c458804f13b207b44d585a507fa276c00382cb0c0e11f400b80111016262c15c85c10d8a208414f87d7023227fc07f804911e6221c23540178076071c003847d030e17c41658053008e1b4c1cd833d01ae1d143e889bd04b203140b2843908e610cc17b80170522060c09680408007012c02b89db004a0144003809f068a0b2c1a383e90062046424d847d110e19e4099805500060edc0a282690076071c27f8299023e019c0c6816480af013c4ec804b004a015c01d8005115e0ff419e82b912ae0d24003888b00a607b437e842f0c82181c2868a850b7622244da86a509ce036413f81690d55015e01d8005115e27641fe833d0572255c1a383450692276c00382cb03da01240288031013e04640aa829f0d8a14340e885b10d75015600381f3016a267a029c807111600ec00280d301aa1302012cc71009e276402285f10f5e014c1a48025008a00ec00288af07fa0ae44ab87af0be2227420e888b0fd61a9428a405383da014a012c03b000a100c6f58b5d065230cc05e84930a9e272c37f89d916e22fdc215812b1a1e0cf46a4864d05b201dc2a5866b1aba1a3c6c387f1053618344ed81ed000e221c2a882cb00aa035432c823719f21afc4b38d6501921f3c01281bf0b3e0f5437788b90b360a643bf89d50d6a1d1c27940558076276400288af07fa001c087860680a7001c1ea80a280a3001c44388ec809f001c4ed83d50419012e003800d89fe003201dc9db007618b2024c0070a720f9c1f4800e8077001c01d853913b20f541064011800e17c41af860b11460042023c7af0111003e00382c509de0fec443800e808b17c43904041867a115201dc65313b900d612f80430ccd00ce13a81aa804b07140e48024805f02044ec862c804b0af412a402380ba1bc200fc3a300860b0c30c401b8bf2069c01181b2802b010c24382b30532095a009c477027e00d4085400b93b2255c0f340098c9604c2003c569000e21740044007800e0054004800b0bfe1f1427f81ed0279001e00580150012001445789db00260cf400d8007076e06c406280c30cee14d409c801f00b2010414e84870fa6242c1268453004a09bc37c8313061e1f9c0cf402580260cf44ed801b000e00940048015003e01640a1856d0522002c02089b30272030c0628005115e121c3e9824d0552031a012c00b13b6004c004833d0036001c30081b1003e010429a83b70cee140c00288af03da23843e287e70152177a00fc0091366276c009833d0036001c30081b10a6a0edc33b800b0a06001445789d912ae1aa43d481ed0de625941bd87c50e1602a4195401b93b6004c024801b001600bc002401b8be200940044013801201bc004854b0036276c01980590016001420683b71a9215446c38015003e2d741948c33017a2f941448c710a9e0b644e58d5d0026293c29a8d0f00ee0fd401d800b006600540098535149e071c00489b30036276c02c8005081a0edc35481ed008a01d41248096808b1a7c486809880772fe402d851f1bd600ac326868f0fe20a6c05887cf1aca259c67c86be8027002c019801b008a0014004840d13b60edc0098172806700540c589d912ae00243d486b1057226cc24581991391006e00485f10f56006c3c687788037002400a818b13b6013c6ae854b008e002c002840d1a1e2d741948c33017a1bfc5b880330a9e35242a8801f17ca006c12d813b18e237ac075803b05b2012c00a8149094a00243d585f100a6173c32c805d04a21094185404b872a2fe41fa804a809f228c17589fb08b5011e00487ab001600144ec89570d620784028801513b62dc468789d917ee10ac00487ab12ae1ac45ae8329001630cc05e86ff0066153c048801f0b6a00ec13e807703161004002840d1a9215445f283250c9a19ac6ae8c71009500ae2da855a802b005400480a4802b0054004806e802b015400a800b0056276c4ee802f0009010619e839b0a421782015c9db008e01544ee8015036200ac14b8040802b2d74194800b186602f45f282890a9e011c02a89dd00ae31c44e582d9039a276c02c8d5d076e15442a58d491b0e343c03b83f500be002c023805513ba015c4ed83b7001226cc00286a903da029c0278a4f002a235c34f404f80121aa44ee800b000a013c46b869e80bf2fe428f85b50afa193434787f10536017c527853500b637ac05887cf1aca259c67c86be80bf152c5ae8329001630cc05e82890a9e277463889cb1a1e193434782d900ee0fd46c387f1053615440278deb01621f3c6b2896719f21afa02dc9dd038e01d403f4015808a148400a807d0a81013e02785210309015e02389db076e00240058005115e27644ab86a90f520dec02b89db008e002c00489d90f521a444ab86a906f607841db89b3000a22bc1958321055a061c2c68641050208643f2816303a9015e4708057035d010600489d90f521a444ab86a907e226cc0058005115e24ac4b280df0e1627141dc87e50081) (q (ReplayFast.packedGroup 5 0x6c4f48897110a1ff43fd834b087d006e4c489410f1e15da002c6970012255c47a88e717f237ac70080050d7e006a00cc0091182005c4d5880b00f209dc2714017817e000a004c9db00321c6c0f780170012001c27f84e3007e00f4010801e80330024003802f003217c43c687768033005c0158559003100ae0f6869c80330024003808b0086005c09f8487032a13fc1d181ed09c600a200bc009000e097a004c80b000214e400b802f0746010c23e82f3001214e41ea820d13b500264ec89570f5e276c00480450206086c26689ab0a6e1aea00bc2d713b50026000800900e200dc4d580191162005c1f4809f029a05544ec895708ca23dc3f289fe802f000400b884d068e159a00bc53900020b5c29b86530a720004405803713561ae40f68019116217c401586c907fa005c4ec402b935622c409f88b3008e03444ec87af12ae03c2002c1cf18e221fc0158683000a311a022c1ed063e0c640254019809227643d780450042006400185f101161de4131813f0d79012629c83d5041a276a022c003005e0e8c27f821d010e276a009c00304be004a020c02f007500de29c89db05ae0f7c23b86dd110e049a019c3a3010d008e0f4843a80130124004831b13b601141d1841f005e01ec024800903de15fc286803280130114017825f05960e8c4ed841f00f601044ec87af00460b2429681ef0aae00dc45a8085093e00240b0404993b60114017825f008227643d78049025e13fc09f852d03de01342a9801e80930114017825f0a720b2c23b84ff03ba0f5402481ef11721a74028804503de0764027405184860dac443846b093601ec08d404f8b8e201c022888b01c1012e204825f02fe00f2024c04113b213aa023c25f02ea011c09c8756808f01ec0824041808a04fc020403380662772022c003017e000629c80008083010c03d802f04be11f40ba81a10b521bac0f686cb13b900de00188c707aa15944ee81eb1356206425c847a804711dc09f825f05ae05e43128037075e03044ec81a10dae1ebc01140258912009201cc81913b900ce40c831c8063218444c82e6804b0b0c159401787aa0b5c33d4011810200ea007ccf90aa20ac42f24005846a00e45f2400380760012000c0070002000c1a2834713b60402001c1270003001c165803b000a013c4ec89db000626ac2f889570022011400b835f0092202c4c58001068a0d1c0288031013e04640aa829f0d3e21b436287e5109621844ff8159033615d42c1859308f10006003804f13b2004402280170076001400189570f06276c0e383b70be207b416588f30712224c1cb80c30002098c3b880f30b8e1a72000c389008a) (ReplayFast.packedGroup 4 0x276c01080070005008601f8006803f00344ec8007000a1c1a00ac13f04be07ec265400d8032003400381ed09fe087445a801f13b5003e00a800e801b1f7c010800d03de0b6c2694021800e097a006c007074600140038043090e006409f81950fbe1bcc16788b5001a00a2009c1750025005662384f48007000c27f8003008207b42bf89db0029007609b80830045000e01c87df017e010416d8277087e07bc00189db007e15fc00ac3190029006e0f389d8800300040034019805e00ea002c00513b9003600c89dc80130024006400f80120272005c009073100164058009002e003c4ec800500161ebc08189db0036002446087f70031006e019818713560852007c005004e276a002c0091182005c2678005118200244c3802c800b00143da89a712aa17c426989db12661de40f7803f004a098c272880b04ed001626788c1036e002400b89ab101601e42f882790c620c444ed8199007e001435986e9004a0072002c8c1036e00244d585f10c62202c13c89e906221e3400d8d87001202fc6eb89ab1182202c00b89db1a1e003c2a88d5d19f231c4267885d18662fe410582d51396226401885d10a8a00fc1ce82770be201e41d687790c8e2dc40028933004a15fa00ec26309ca26ac13b401b801223040db881300d6182400e863105a2))) (q (ReplayFast.packedGroup 3 0x416d400580020012006c001002d002e00087de8013000405f40038fc2000600189db00020b0c1d54003801200040058d490005002e383800d13b1000e03780010012000c4ed807116e200345fc8cf9039e343c004854b1aba00041588c71003230cc00189db00e22dc407280bd0a9e272c1c283f50aa2003a004c00b110e0022005c3d513b6006401382d70a7219ec4ec87af12ae00040f684ff001600243768347068a007408786750ace206c00d8562804f0e8c0004025802e021400f83d907ae00142b3402385b61f843ef827680431f8416d853b017e005c006813f08ee005420880850069001e04580148007) (q (ReplayFast.packedGroup 1 0x9dc00d854d07ae0f642b34001800a0064006801d000e000400a4007801a0044003801280030004012401d8002008a00dc0010041005e000801e801f) (ReplayFast.packedGroup 0 0x480170002276400c800d0006003c002800b00f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000a0500008000400a0000000000000200840200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000a0500008000400a0000000000000200840200004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a0500008000400a0000000000000200840200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 86, 91, 101, 157, 159, 170, 187, 204, 206, 213, 215, 231, 235, 250] 0x400088000a0500008000400a0000000000000200840200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
