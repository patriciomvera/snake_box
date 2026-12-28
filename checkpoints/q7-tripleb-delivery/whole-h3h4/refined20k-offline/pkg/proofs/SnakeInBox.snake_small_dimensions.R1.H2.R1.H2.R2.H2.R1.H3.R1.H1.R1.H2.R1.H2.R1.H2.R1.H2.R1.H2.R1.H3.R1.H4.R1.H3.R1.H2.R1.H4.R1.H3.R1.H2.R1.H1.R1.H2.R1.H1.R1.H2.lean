import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18c7112ae)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c6284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x11718d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x17e2844f88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235469855)) (.fork (leaf 0x1021f43a86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c658c7)) (.fork (leaf 0xe21bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda1ac32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bf)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c6786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f470881)) (.fork (leaf 0x17a2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x1f62ec5583b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x2022043f861) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1141fb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de3446784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x10d1a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c668cb)) (.fork (leaf 0x107169) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b7)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3945686d)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x15222414809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7e881)) (.fork (leaf 0x10d1b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x10e195) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x20230440841)) (.fork (leaf 0x1f62ec598ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2844e81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c22844f899) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1722dc53897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822c456831) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce19c31827) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c69857)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1131ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba35462855)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x720dc1a833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e29c4b837) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2b45288d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822f45a8ad) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b3)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639471863)) (.fork (leaf 0x1762744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16629451883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762cc49833) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2ec5583b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c6589b)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x5602c)) (.fork (leaf 0x17e2e45b897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1d3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b454831) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c69857)) (.fork (leaf 0x15623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e470881)) (.fork (leaf 0x16a2cc52835) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10d1ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb215c2a853)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462895)) (.fork (leaf 0x20220438841) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x108a0f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc79873)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b435865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19422825) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d459835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c634c61883)) (.fork (leaf 0xd619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f87d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45a839) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1822844f891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1722dc4b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e234467851)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622b448831) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1f22e45b899) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x5)) (.fork (leaf 0x1ea2e45a835) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c434851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x10f18d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18ff1862e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ba3346584d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629451883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x18620c21803)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca19431825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be2844f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62ec59893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631461883)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be344678cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x87)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45582d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x63e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x114a27)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023e478881)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133836))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(finish h)⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043f841) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62d459893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be33c658c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1101a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844f821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2cc53897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b45288d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f859) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1101d9)) (.fork (leaf 0x19e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x19222424809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc78881)) (.fork (leaf 0x10f1b3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba15426845)) (.fork (leaf 0x1762cc5583b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xd619c31843) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2544681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1762d459893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d44c839) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4c821) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x1ee2e45b897) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2b45588d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045f8a1)) (.fork (leaf 0xce19431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1942682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc54839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20238460881)) (.fork (leaf 0x1ea2d459835) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1161ab) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc59833) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c437831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2ec598ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239454869)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2dc53837) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2944682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b5)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3346584d)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744681d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d454839) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b234464889)) (.fork (leaf 0xe21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1822844f899) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc32855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x118a2f)) (.fork (leaf 0xd619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1141d3)) (.fork (leaf 0x1021e43b839) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b899) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x19623445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10f1ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235462855)) (.fork (leaf 0x20220430841) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc59893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3182b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bd)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f821) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2d4598a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0x124818))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45582b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3a473867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea35469855)) (.fork (leaf 0x2022043f879) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x102151) (leaf 0x110a1f)) (.fork (leaf 0x1762d459833) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e334658c3)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631461883)) (.fork (leaf 0xd619431843) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235469895)) (.fork (leaf 0x102a03) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b42682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc4c839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x85)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622b45588d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20238440861)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de39c718a7)) (.fork (leaf 0x17e2844f897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3544a855)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62dc59893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1181cb)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227448821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235464859)) (.fork (leaf 0x11518d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f6c1e642dd96d606c412742d99216056a0b8c17116cd0b5e5b58803034a094216ac62f17fa18b2169c8cb183e2322168c83f15ca287a127c24f16d50b3e487815a859b063c28e42c396ce03f42548166857705d439886970d210ae65758ace856b1aac0ad42b187560e9c0b0416b82d62d9a154c00916462a3c57f8b468547233460d88d085432b546158ad0853f281c504815a853b237446b816485272584149429b936a26bc5bd429787ce0f3414ac35506ae0552139c273128e0a4e4b281648523107421b8af505150a3e5b485090112082a146cbc30ec10a2e41e8a65144109de47988f702b509ce4a18125128d09c619f833b02a909be189831902c109ae8019012839b07347264269839a392a133c1cd1c91097e0e68e4684bb073472241938326357a121c1931ab909060c98d5a8477064c6ac42378326355a0ddc1bb1aa108ce0dd8d4e846306ec6a6422f8376352a116c1bb1a9106fe0df8d32844f06fc6984225837e34ba111c1bf1a5908260df8d2a840f002c691420583a23362101c1d119ad08060e88cd483ff074466941fd816e32da0e3c1c7194d07ee0e38ca48393072464c41d58392325a0decc8903aa06f463d41f983aa31da0f7cb5f0af107a65ae82ba81032d74040404596ba01120f3caeb0b861d820f2cb0110ae294a0f1c3df0799078630a8b290fc1077e1a5815483bb19b43378b7a83b7397c42c8e60839b39040008e4282cf059c5b3402b85e600ac17d41c596ca1c2c5f78708838732bc65885c48117177c0458b68837f349c0ba8d28837735146a380ff96ce03fc3568b68835735846b18195825e2d9a0c9cd5302f2355205ccd171a2a2e94679400b80163414689400b83b602e40e88cdb038233340e68cbd038e32b40d58195037606fc0e18193001640448078c3c8017002c6254193832631620e1c1c318c506fe0df8c70837706ec6404195832a32420d5c1c5193d02e60e881c1016e071c0e48cef19e2337c66c8cc91996330465c8ca7193207740de81ab18f231ec63a8c690172319a0eecc890c8e32120edc1d1038202dc6808d0319e607646758cd9199632dc6578b99196107666798cdd1746337a0eac1d518ca05a463341d5835631a20e8cccf02ee33420e0c0b7039a32ea05bc1d103aa07040de81ab191632346428c7918f631d463480b718cd07560e48c9a83a3071c65441cd839a07240e28c9c839b071c65541c99926000c64a41c7994205cc65141c5832a070464741958376065463f41bb837e06ec63741bf838606fc63041c383860714807900d187507160058c488387064c62b41c1832a06f463e41958376065463641bb837e06ec62f41bf837e0704806900b187107060058c46837f064c62a41bd832a06ac63541958376065462e41bb837606f48059009186d06f60058c448377064c62941ab832a316c0d581bb200e401461941bb801631020d5c193189d06560ca81ab2012401c61a41ab8016310a0cacc5103272d84626400b96ba30fa004c00917da002a0c8c00917d6002a0c7c00917d2002a0c6c00917ce002a0bdc00917be002a003c0091792002a002c0051716001a0bcc0051712001a0bbc005170e001a001c005170a001a000c0011706000a0bac0011702000a0b9c00116fe000a0b4c00116fa000a0b2cb6316be2dda0b0cb6116ba2dd20adcb5f16c62dca0aacb5d16c22dc20a9c00b16ae00220a8c00b16aa00220a7c00b169e00220a6c00b169a00220a5c00b169600220a4c00b169200220a3cb430015051659c800a82872cd400541419632002a09fcb15001504f643580068277219c003413990ca001a092c863000d048e43080068243217c003411f9056000a08ec8290005046e41280028233207c00141178d8e001a08ac6c5000d044e3608006821f1af4003410d8d72001a085c6b7000d042635a8006820f1a3c00141058d16000a081c68700050406341800281f717cc00340f98be2001a079c5ef000d03c62f6800681df17ac00340eb8bce001a074c5e5000d03962f1800681c716ac00140dd8b52000a06dc5a7000503662d2800281af168c00140d58b3e001a069c59d000d03462cd8006819f166400340cd8b2e001a065c595000d031e2c98006818b164400340c38b1e001a060c58d000d02fe2af8002817b156c00140bb8ab2000a05cc553000502de2a880028167001c2a780048163001c2a68004813b001c2a580048137001c2a480048133001c2a38004812f001c2a28004812b000c2a180008127000c2a080008123000c29f8000811f000c29e8000811b000c29d8000810b000c29c800080ff0024299800a80f30024298800a80eb0024297800a80e70024296800a80df1024004406b85ae0012034c2d30009019e168800480cb0b3c002406385460002030c29f0001017e14d800080bb0a4c004405b8516002202cc10d0009015e082800480ab0374000405381b20002028c0d70001013e06a80008087034c000403f8122001201ec069000100e60338000806b0194000403180c20012015c05d000900a602d8004804f015c002402580aa0012011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7fe13381ff092e38b20ffc46f1c7507ee12f81fb092e38aa0fdc46f1c7107e60fc8241039234f411841f9835635a20eac1d5047608bc1118d3a83ab06ac6b341c383fe11740e181fb03aa07e423843d99f622a447d9430f843a0f62132c26104ca115c5b24037806600dc18740df82ea04a407b80de87f33c0478183f9091514ae000887910a620ba255c1730b6a16ba21bc173086d10ee0b985f7086d0f060b4843a875f0ab44218ae512890d860ba836080db05cc044806c873705cc1e0439796d203d41d7438d94c2298c1cd839682f705ec4bc89f6867f18041c6430d93de0cfa183c173060d0026004830c880b12ac00484050a55148e3188bf70c6d09565b58251176609520c8c3e50322124c29142f185e22daa299c78716d114c63c28b688a5f1e045b4452d800e2072294c70d16c9149e000882e831b063454d4525831e2c6a290c00510d9147e0c885228a3b1f6c5b5451b8fae2daa28cc1770be90aa64f182a88a2f03fc5b186ae854b0004152451580061682288c17b13ed142e0ba80de8a0705e4364402d82d200b2088c179022112fe0c684be89fb05d4348420f841e2da2108c21116d108361068b688533001c14c421384262da2279c70316c913c63858b6489db1c145b244e783222cea271c009168d136e3ee8b6a89b309545b5425784ae2daa26bc1730b5d13563ef8b6a89a71f645b544c98faa2daa112c0090a55072611281c91a3e34543328d16839334140e444c596d61fc41c244c396061ce41fb44c18fd6170c319430f861e2d9225ecb67025203dc0b344bb8ae60c3a040c5c5010112e62108154896f002429544b392f226045bd447188e2321a0e4c1c91a19118e2318fd68963118c7ea41c3838632ca22ec45d19850c6e757831b1d61127e6f487931bd5127678089671e05126e179806705e9125e71381d11c4912566fb8df91bd237ac6ee8bc51ba9124675788df1d61122e4bd8b7a88ef1dfc5b4447587962e841ea43a98c2a1f521d2c7e90fad0a0e17d8b8f05ed089e2168207895211e20b7c16f16cd080e287820a83fb2da410c821283b32cb42bd41d190222dac141881516d107062ee864e837f064c1c841bb82d215820c9c6a516c902de1d483a516f1002e1138475032606ec0e38d43037e080c0fe800b016e07040e88d231a4a07641038cdf1a2e187c6584207996e332c1038cdf1a2e18ec660420799b2331c66b8ced19fa341468741fd83fa339c10380b919f1080e10380b9040633f4688800b1a4911d60d58d6c844f35fc6b74201835635aa0e3c2270402072468881c7040633fa100cd210392341468641c9838e33ec67c81d9037a338a0e3c1bd03fa33a20dec20108ea11dc0e381c908e206f223bc1c3196911d622e8cc488e3320c2c58c8488df38cc0038e3488d339b40028e6e88cf3ce44f78f3a88cb2d947d38a891f51118e7e98ae91fa111867f981911fe908167fd80091ff9080e0fe8ced040a11740e08cc883fb080c23081c303f9118622e8cc683572d946b081ab16d61b3c6b1420b84162da211fcde9047e37aa22eccbf0116330222dcea91d7a3afc7578eb11d462f4c74d44578ace18ba22ac16508a305dc0b0444f91f60faa226c0010899048646988cd0242161c0b2443d91c210f2226c2af0549112e1f485bf0c6510f64738164887717e42b38560886f240c2dc85ae884f18fc319442381fe022c3bc820a882b17dc2fc815a88272da42e8865101e61e12208c5bf02e6240c2e58306881f25046138948881b288c60c8a2488170cac190816080af2da402b8409810e05821fccf011e06260a1fbcacd184e2b520efc34703bd085610a8b6880cb0e64032839e87eb1c1c5b24195832a1b3c5b543f18ca603941f7c65f02c90f6610c821b043e058418e83d916f10fb60cc819b02a90fae57289f915ad0f86244849316f10f66244831f05f50f060cd806c877f027c0518154877b10d421981548777251c60c894881cb194c072864e877309bc17a43af8436084a02bc20b0422015c1d6c21d02c10e6e33d867d16f50e5e5338a6314c229940b286750cee2dea1cacf8914d23e2a1c9c97f130a05921c8c1ed172a07c2181c50906050e362dc862e87131c6c38b8b7a870f1c6438f8b7a859f2444167438596d61b2c3a087d687070c5452e43819fb2144c7ed437f96d6202c39c87da86fb1fc43eb416d975a05b21bdcd9d1b650de66f482211bd50dd6330866306290dc64f289ac86d31aac1b4436f97e619621b6c429095211e2128c25116d50dae5b48b030d521dfc3c385d7022e0da6581829f06cf295c60d8a5a86c71b2c1b0c6990d210d7e23c8be108f90d767dd818d1f790d6634c815a85bb2dac14082dc86ab3c041d68f0286a73e247c58a7114e6059216bc7f105ad0d465688c1515ad0d3e1e78bd707950d167698ee886873d1c0bd8f48865f3f74197433f93ca0cee1a483ca86731e245b4433796d6182459487da85ff0bfc7f3432f85fe3f92196ca6314c22dea18acaff15ee2dea129cb6b04a62eec127430f8fe217ec318430d964a2bfc4078b46821f2d94383810f0e090c2e52a8c3114b10c1e2fb85ae860b1a7c0b24303833a1372180c97316f50bfe7f0818f1fc50bf63a1874102b50b6648682d885e31f6460a87de85d7193c5fe865085cf1cfc39e815a85cb1fc42fd862e85c3)) (q (ReplayFast.packedGroup 6 0x99c360466b96d21e3433546d58d462d92369c4fd02b512fe0c384be8da30594149884b12b91b3e0ca8b648d933be478746c79c9e210c72846c5825a093a1f1c3e30799033627680cd09e11b0e08881608d8316647b086bb0d7f3dbc35ecf811f211aee2d0855305fe155c0fc832f04651ae63c781648d6f0a145bc46b59b8e3772359c4a90d111abe2db84d68d5b287c0898a268d4b19645fd86528d2b19742e986548d2320fc57a89428d1f176426b468d939215cc345c5c30ffa18ba344c12d08f11a1e09684af08f11a1607f8a528d0723b44748b7a8d0319742de86328cff2d943518a8914490ce619c8b6888970f9c32e844a8cfb14245b4467b814202940aa46798fd2186c3f04675952211f2338c9b1137e0cb2337ca91095e2322336ca250b9a032c06884f2841f083c5d682108cd71aa4299465b952211f2325c83d1439190e4ff8642884f16e421383068c8f1324604851c8c8b2da410d80f502d9190e2d58b668c7f0e342e6856d0a4518ee045864e8c572dec1968a7f144518a6403880f0659189e072865301a61732312c28104b1188e37e86f70819187e1b68b668c371b34365815a8c171bcc37a8a1e8c0703e407d852c8ad715ac0dd439b869602841cd45f785ea2f3417c45f596d20874043820e8be703a407986548be31b2c1b045ef8b7e197431945ed8c2a26dc2df865d0fe218ca2f5c6a102c904e65128139143d17a64fd89fd02b5179e41a85268bcb04b45b287e9032a1352298c48f0b550ce62e8878f0672301c29845ad93f616b22f1c17d03060ac22f0c1ad01bd177e0aa83ed01bd17365328a6702c917262e584aa8b8f04b45b2819506f916d64ff84290b672b9c56745af83a20a0428e416d96d2084c5ce821482d72d9c0b6816a8a9b02942a645ad906e14aa2d5c47b176a120a25cc41f097116a65818b688b4f201c3f282f0855b0ab415245a585920a922d1c80b16d1153e0da81b302a910c607b850a885f10c4217815487370224038839a84532da407a8229041d153601981310059152e30684d6823f2804501815a8237046c08f8a528a933c3c78883551dea3b5c77045479ed23dfa12fcf5b1e5e097a2a2cedd1de1150e75a8eca8a83076c74f453f9d163a7a237ce8b1d4911a623784688a7b37bc702453b9bde382a29cc2371bb114de6e18dd88a6b370c6ef422d845a36ca25acd751b1d06ae0d58d88892f35d46c4446788ce3e342a78f7888cf119c2a78f7a88cf119c24b854d1eb9119e2338f6a892f122c12f854b1e61122e23285491e35119623185471e11118e12e85451de5097612e85431dbd097611785411d9908be0fd853f1d6d07ee0ed84971d41076e0ed81fb045e097472b41db83b63a320fdc46103f614f470e446188aa14ec7034455874a14e46f843a5846e14dc6ed4237846e14d46e24237845a122c6da422d841208dc6cf4209835608b46c541ab841206ac6bb4369825a2dac09983a516c90d8e19588e511de0c8422a4289812202341b4424382ea280c3a0836281070a240414047896a011a0dec1bd048507560de8d0903aa119468e4209837a08242308d0a86bb0d7423145558aaa118a2acc35d0ab116862aa85588b3f3e1c7cb459d9f0a3e5a2cdcf871f2916667c28f948b2f3d8c7ba45959ec63dca2c9cf2504d1164677f8f148b1f3bf478a458d9dfe3c4a2c2cefd1e2516067698eea8aff3b54774457d9d563b022bdcead1d8115e67568ec28aef090474b41cd9c2207322b4ce130399158e6f38dfa8ac337946fd455f9bce37f22aecdbb1b9d002e0058daa8487342410441bd848606f4672424399c233da102cfeb040908ce7f4820484033fac7f741f99fd23fba0e3c1c71b25002e0e3800b1b2907260fc8d78838f15741008243046607240e38d408abb07e46be455b83f235ea102cfed04090bfe7ef82fe88c73f3c23145599f9a118a258cfcb0961155e7e484b086bb3e941ae45559f460d72238cfa108e1154e7cf847088bb3e7422e45519f3611722a7cf6708cf15347ac42699e6e09a2133cf3504cd0d0e799834308ce3d021a1c3431e9d15362a5854d1e5a119c79e454d86863d2a2a5cf190a933c142a3ceef0a8b3b6c2a1cec90a833acc29fce9d092f076c74442419cba090211dce5b047508c672c823088d3395411741db84ba125c2348e5303b6398a234c4691ce1125e73d8e7c839b388c0e642239c42088a0ffce1f03fd11be70d81fa84bb14f412e846f1c32125c714446f88de38da29ece030a7737b429ccdd70a6f370429acdb10917366c11bcd87045b06ac6b942099a3607520d5c465035608dc1168d391a3208220d5c1ab1ac91196683846199c233d20e1cc75038509ae63981c2840b09ac10284611ff10816102900084d709ac23284611fed11961028ffe86bb0d747dc84651f5d0d761ae8fc288e311c47db84651f5911c61ae8fc088bb11747da84651f5511761ae8fbe84d309a42338f4484d30d0c7a9426784ce119c7a1426786863d4212fc25f08ce3cfa12fc3431e990906120825f03b639aa12fc4691cf1090673d8e84847708ec12081db1cd109062348e76847739ec7414231846208ec0ed8e66847711a473a42319cf63a02117c22f0462076c732423188d239ca117ce7b1cfd07360e6822f092e38c2117c46f1c7d088e1348223092e38ba111c46f1c79) (q (ReplayFast.packedGroup 6 0x7fc11841c7838e369a2cbc7970b2d122e3cb8f7084bf0d0c7838f1e8483097c36381c304d6122a11dc23b0d8e090474c487584763a523ccc23b1d250d0e1a1879884cf3c8c13348478152211a401c80316c9210604c88408f970984053812d0c49014647d87ca8087014402146dd90de1b721e9c40107a51fe62fd88070cc2194a30fc1950c3d19fe247867e8e171cac2dd854a8b4f169c5b5470995ca27e456742ad88560ab2307c9090c1d106e472840b11de1e820d7c7f916d504ee0d780a9069601b2091c12302761c2c38442c988360d1c164844c896f12b414284b68c8f191c5b5486d8e521a5c36584fc8b5b23e42d641e9908607a23a7c74f1b3112d62ad84b48a5f14bc5b4486b95d62b4a434cb0515a5219e215842d02a921963968ace90c70b9c3c247cb96521f2a430c69916c9217e292870e90bb0ef4152485b91ea2c0437f4855891e11ea163c42b058d21467908266825704ac425c04d00592126131825b16f1211e0558154908b15cc2ba82f2908317343508a2090771a6c27e483993860cb2419c9c30a210ca62c98594864b0c941948b78905f3c2c416c7991e3a0d0a1c3cd97070e3662107c20f16d120ae3198bef0c6920a649c893b143d209e08a8164904b2bc4273482389a6304428d43299d5e0ca47584821906e149a192ceb1064a3aba40fceaf17a63ac240ec6f906c5206e4f2864e9033279440bc9b7135920565b48dd3093e20466ee8df28d7f1e5c35f43ad84360eb2406c33d0fff13ac26e448d96d6029c3be4487891a121a24acdf9092a374c6ee47f984ae2e7c12747f58b9a296a3f7cb0107d51fb62b381ba83ab075437181648fbf0ed416647dd9e1e3e447908f8104ce1f6e3cb8f6e8d0b1a1428547cf8b7e059230ecb6b0c3a1f3a3ecc5b90faf20dc0ad439d873e2f441ce437d96d6186c1be47cf811e02143e78b6a857b2b944fc87c88107020c15e47d58fd6170c31747cf8fd2186c28d47cb8e5a2bac56c47c99442300c51347bf8e722c0c56c47bd80060ecc0b047b795ce2b6238bc19508fd16a60ad811f0e2d010e02180df0b511ed64fc8b0115b11a3e74d8eb91d761244743853e8c1f183c34747b396062b321f7c65d07dd1eb615b848f05e50cce3298bf90cad0ab619982c905591eae544847c8f4f341405c47a584e20f8a2b5c6110d9a16242b547a182f205923cfc70b12891b061ec87250e5e3afc7688eb90d811aee1ec86ba8aab0f642aa45938e4a164a12fc72f0e4a097a2a8c3d90aa10d0e39283428ab709ac2ad44698d8e11a20edc26b0d8e070c0ed8ea484631b1c118445584d6070c22a8e0a84771b1c11d45778d8e15da0e4c26b0391071e13581c684bb070c363826b04ba3bc20fdc26b0d8e070c0fd4541838609ac36385408a7309ac0e18538874b09ac0e183a488c7070c363826b08c508be0e1826b0d8e08bc76541ab838609ac0d5446184d6070c230479d838609ac22a8e04845b09ac0e1822c841309ac0e18208817309ac0e180b8846f09ac0e182371bbd1576005855c8b430f642d0435d87b20d722acc3d90ab111c61ec84708aa70f642a945978e5e165a2cac72f0b29099e392826684d31c9479382688f331cbc7af47978e5e3d82302c6010c0a056a093c127025605523cac135026e05523c9c3791bed1e4620083ca8f1705942e6884d14b11e2654884788dbb214c36e47879202240c0ad478596061bfe57286fe87eb2d942948c0307e90d8e75783631d611e0e257813108f117de01985f68f0337a411e8dea80770c6401d82f88eff1ce45828acc8efb2dac13082548ccb345c3328d148ef733742ff8cde8eeb2da428780fd04191dce2e689f906cd1dbe04585d716d2144c10841f383261a8c0f9476b96d61ce45b5837f101630243ea476793f217345124763823e1d140ad475f96d604b414082568ebb20f40b2475b96ca159c3fe84ec8eb3070c1358d8504591d5e23d8be508f9160e43d89dd135915962c18565037501de03b821d03e51d4e07e816e8ea32dac26984db0c220bf23a7cd970e322d92297c52f181611da3a6c36710ae0cb45478a528e9721bc439815a8e93029c13082548e8f0f9c170c2e1079d1d16572871b906e287a005c26b1ade1c6c005472f9eaa27fc7ab426b9a6a064c69b41c396ca070c2ba826a8e4b3cac4e78f288e3707240e3441387fa0f5a15acb690ba2104c23b858905691c5e41a8a1e8c27183c309815a8e231954061864e8e1f19843318b7a8e1b210c2e189428e172fdc4a547098276048c4a2470782ca161c1f840498cba174432a402f805e012401643078bae0c1a163c2c705491c162c382eb8bba0baa381c85302b50e264f681dd13b60e2428a44df89f2137c26e46698cd2199c5bd4701880211d2360cecf1dce3be436046fd8dfa2da237fc9f915a11bf6581866a8a0f141c26e4487890e2de2362cb6b05021b120c4cd97031236620eacde90f3637aa0decd85092d02e60de80b903a91bee7478ea28df3365c38a8d988def1ff40f343b79e020edc78146f39eda3df2377c1f904651bb66df8dc68dd313a426e46e39bd21e7c6f543939e020e4c78140ef81f603bc4a346df929603c44a146dd9066149a0d6c1ad035e05520d0c1a10346055236dc69702b51b66086811706151b5e41f8a288d271a4c27e46c18b2215242c98f210b2a) (ReplayFast.packedGroup 6 0xfbc29145db8e6e176a4e9cc0713a5032e065863293c7273c4db83cc93c326dc31745db8bb622724efc9ef0091036606c815a93b7273c4db83ce8d23170c34849d981fe064c28549d793da276c19649d596d6065c3af457f86ba12c42bf43b39e020ecc78147b591ea1ed24e9c09b01622392024c0490e0d274610c82148f7b3c0478183b70f7a0e4a4e5c099013a23924e2c5b9060d270604c809d0d421d9a4afc83d12bd26f641b88530a4d26ee44582729367144c28483ea9357231c0b6499d8cba239232cc0b1013a0fbc32c8bf3009108e66f482391bd5260e5fd865891cb173452e8367109a1aa40b248c38d520d9a460c17702c91e4619881e28ef7077c1e547598a46256439dc23d130618ca397c34d11f61e42392c4ad13151bbe40185228d8f15042a146c19e020ec478146bb91ca05922cfc3551dad15fe17f832f0ddd155e2ab832e870323041c0857e88cf0e042cf434391821cec3bd8342848323043bd873b0481117646083810d810f6639d877b0eb109ae1c086ba8387230439d877b11860f64135872f0e4a1b1c0e1846708b9150e460854283b71cec3bd88c303b511563bd873b08a916064608580868b23041a2425d91821dec39d88c304b907ee3bd873b03f515063bd873b0a8114e63bd873b0a710e963bd873b0749118e460873b0ef6230c231422f8ef6230439d822e83571dec0d544618ef61cec230479d8ef61cec3ce422d8ef61cec11642098ef6082205cc77b01710dee39d837a846f1cec3bd82368abb1cec2ae400b8e76002c6dd8dd085ff0e0417f432f87020cba4cac8c11d9d264639d8db8931f1cec6db498d91823b424c5c88716f20ff41ea469193921a424c3c7eb0982261c291436f86de19524c4c85714b91e362fd83ef0c711ae63c686b8930f25644c1c9cf05e526062fd89e90d2a1c1a08bc10d022e29624bfc73b11821dec0fd85430bc608ba4bec3791ba525e60038b7892ef37d44bacdbf0a6d25ce39d877b1ade08b211ac23516f114ee29d81fe92e32b9c4324407880e08924b7cb6901fa05b23c9c8fb10d5178e40f8e9a87030e047ec8b0f1fb50e061c08b68892b378c24a417f8bc605fc05b423d8c662fc431b4239847a08e40b046db8ace1b6a39dcdad033e36ba0d3cb691baa37843c9419f834e2dac39d819f16d125b605383e7079925061ea83e9128125ae4f784749277142449d4969897211ea4b3c7db1f01258e43c887b02b52586058809b0b991d563aa895292bf2994513495b8a7a11a24acc57516c9255e25c879508f5255653287c887430e845ce83a292a736fc1bc8dc71021254624c847c929b1074298494b81ce037a4a4c77b1a0a199410447a78ef61e9a470cdc91bba23824a3c7991d4d25062e18940927f05540448398927710741a486e8926b1ca4395815a921b211c200890c8fb304b431243bb8f3e1f641dd493383a21f04129493185ce0bf448b8b68852b04a40988294910f0f6c44347a1876625fc3d0492f9d5e102c758492d83fe37cc704441b9d5e106c758405980b20582493c0ff061511962e189268687230c1a1826b0d8e070c2328f1e83ff230c0ff424191860902234c8c308d1088e46182228ad3230c2b441cd918607320fdc8c303f515064618540845f230c117492795d6250a492cadb0e1d20662fe88189243143c5b447a18f42058215fc2bf0549247e4d580ad0799167e7bb848b1f02167c35d83951f21245e5b58281049d245609c811702c9244e01c803d0415117e07e845e807f0e8c01f8398921b0f7c19883d692171b145b44909939215cc317490595d623d456846bf895e0d7a2bfce8f1d52116c2bc8ed10afe3b942c28ef906523c3c2cc88510d7e1aea15cc8fb0571127624e8eec8ddb37dc24a849f0dd923fe28486ab16d113a627485050692069426e48f98932123c20648f396d61d7c5cf86c48e3b365c38e8d9891c73abc4778eb091c30de46f948278932123c50e44f1819a209c278451f89ca147a46fca53185a29523dacae50f69236e0c989f905a123663f287f316f506fe46381be91af00140b248d596520bf43da47cf9006074412b42738f9e09ca445c961111523465018360919b2ca43df48c7843e08645bc47338b9e12aa398c7310e66056a27ec6ab09f923160b6821b00ad19de31a8bef0bdd05ee33b817a9187385c4018e14838f071c6c28d8c91833b1c1a68ec48da7047c36943e3867a0f8a45fc6a3107e22ce50e88b1985a287a325caf50f1e1e342e6864b02c901760f5805d03d922ae2c4815a855f123c15782f291431834308815a913b16e426b489b934e0f3244cc12d04b1220619884011101225e6c18496912b0fa44a3466b96d22c0c393866b0d7214ca312c1970c49224e2fd87e091233c2c786849d1dda1512446cb6b04c20efc128488996ca15b4444430192d60c02445c83d0f3d222606283f4910f0f945bc488596d60984053825091030f7c1ea487f814e1d1a31ac5bf0cba18d23aecae50b9a1d9c15e869f0eb921f6215842d108d158e4f482ea830f23ec2b1417f82fe061c15848779bd208e46f5456395ca189a264c80b0991157e2b1855f1bd237ac6f08dd5178a374a3cbcae7143d18a64d988fb1359189e5678c1315ad165e06980c70cad165631486268713161c1c445938b26165a134c2690b2d08c6134859483ff)))) (q (q (ReplayFast.packedGroup 6 0x29525a2c5cd0f9129ae5308a6314d5140628084069687074c0b640dd8a3a037440d4b418fd224d428d45a3833e06742d18646953f2a7c5b448119b8e20445174275892609d20dec4b5037a24ea034c02100d1070640581c0967b2a2424140ed843603b2349c6a70d250e7e0ca8478865f12bc3c18a5f08f1099e776859f0a9220b4133832e87230e5c02b806980d20e7a0aec15d07222cf4421841d167e0af259ec15d072218243f884af0d0e11e4241819505e2126430487f10bda27d459e875c967f18243f885ed13ea17321c8c15d0fe2210c1c8841d099e17ec15e89f50b9a19dc4e7840107a90e46343815d0fe212bc23c8195052a17ec1788483093227d41c88b3d901613a45b44a5f825205521c8c4010eba0f544e7867682bb0f9c0ae8061099e10d433d840107ad057652f8b29167612bc3438479090604a416d86150ed62da40ce850908020e6c0aa805f054e0c44025815d02be2312076c0ed07212cee026854c8307107424140af815e0a640bec17d0306058259cc72d0fd2136a59bc8fb069a1c0236eca070db92cd65698c31159d2cce57a869b1076170c3f580ff051a084a26dc51b17fe136a598c6090a352cbe4fc84c2965b37cc11145a58b4a0552595ca5d180e2962350c0990d421ae22b7c56f0cbe18c2593c80b00911e4e594879294270104509489f9d7a1602233c95b093e0c8a0fdc97f03f626542334539864614e444f449189223a1a44fc49f12b508be2a18491045d1b0641f889e876b3c0c1da86c09643025c1c94b1b82ea211a58cc8470e5d2c5e39c8ad0962b1c9c48249698e8e028405289689627107c23d4205823e189a100c20104092c462c588ca87bb0f74209446d8a7611b40ff43718c2a0dc2587cf0b04cd2c365b5884705b929f653e8a61144d2c263f38632960f21d475346678cce059257ecf0d04cd2be65728a8689d713ac19a830288cf26442cf84668d731c8435c876095e72b944664aef9606274c40589cb00912626580898883f307e411949d393a62a5a186c84706192b8e1bd88e095bb02e424b4abf9d7a263a543c9f91199282e6df8dc70a6a2a1a2edcefb1e1d0c8e6df83a512b625f43ce431d918e0c8c18e4273813a025c139423f8c02176a11acde91bd608fc11a49bd88020cea042c093010a282a2b4cb6b034a221211dc569047507360e6823a8aef15a42bb498d839a15da100c2ff040107e617f81f88b0326342c04991931a3b9a4c7c98d1dc9071e0e389908447383c111493b9b46263a498cb0f0a262da2470cabf16d1235648388d4918b23145b444c989922daa439c19f12610ea61d48b6a908327ec4de44e9833a24ea20cc41909d11f2e04e88408e6b065c3e54279900609e2391c9fd0e4505ee4e1817a8ad721cc2b5404380a6010a258c73513fa1aac2f844098962102229ec8e1081111a629e8468957f37540d388e114ab3834704822314a914461c6851106592ac61c685cd0b7e08f2412c9cd10491e763ce8468955f1fdc3f3832c955b2da40ce81cf04252a9639087e08d771aec2904aa39be614ea258c4b111c10c7618e83ac8a430a4c2e6852102c9115619e81e283ff11540ff4a9f8a12281254ec0bb02b52a6e2e9851893070fbc4c183f092f3161477c83291e1e214435ecf771eca0e5435e484f86f614d229ec53906f214f2197c7db1eda3e047be8f911f1e154c1974521909e20f429046c18d8225e41fc49959d762652258c46d1be50cbe1ae855105fe12c4100832f040908be7438665045d132645084c89433175c385489d913a056a236c49f1ba911ae50c846888a33e247c5835308da11ac2284a9994ca213452e45eb8bd6103254bc0b3013602c43c543a990160ea254ac48b1f0115fe41685910a923db419488511efa16642bf4a939d5e23a47584a19948614f2391c7231431238e7578eb111c61aea40fc5870665032e065862e8d1f265440f868e950f10241bc8df287633c0478183b1076a2de2540c8510f423c3a53dcb6904fe07f253cce0d044529c605581df14e129de1fe88c694e736844c74a718b4a211a49fc1df127d29be27084dc842f021c10b4a6d9d722652535c1dd0b990c7618e88c694bf0d243804a558f3207fc1c04a4f8e6e2712106cbb9041915fe3ed8f8f1f0215447c885530afd293677683630f7a09ae75e8585131a0ca477285991df209aa4a4ccf3129129261bd8dc8948b021c1074065841e01941d64a4386f614da520c3750a451e867808f03076e1e8232cc5d10cb128fe258832e947b14fc20d854292ef3a4475147a1930a1e8240ac33107a90e6629b895a83ef3ae44ca8ee083eb07d40fb839883ab08e400281d4881337241d1426b8fba09aa1d1cdd3102a37744bb439f87460e7c1608408945f38240ff44679df220b42c8854910a209a42334a1d8e620ae250dc2c50549118623084688d7b16643ed86bd04d522467c48a691f15167e7718ef51122167c7854a198d5620ea50ac8a102b6284e2c481ba87f700cc016427584ea0fec28f45d98bb21c2a508caf5143d15062a0831b0a85283e29f8542912b0f9c1794865907a28a21e7caeb10c90d3e1e7834f1129016e127805b04a1282e173830693b7278c5ed89da940b191402b4a0194ee2dea4fbceaf0d063ac24fac56d0cbe148a4f9c70f0a4527c6424825893d709f412d825693cf) (q (ReplayFast.packedGroup 6 0x17d417c828d092e09bc088837b030236620b9c1dd11c101766ea8b6912a629ec517838107660ec414388c4808f27fc1a68a0315ca2a1441f895f144615ac36e815b0fe215cc4e485b90f19011630d84f0807b00a4257878308f204a40ef40359a2e19cc68a4029807230545928b1f16520e441cf85fb19e61e9c2ad81c700163e647e284af0cca0b1c5a786bf083e2f84098812d14be37fc5ab8d6f1a0a05cc0e8880b037a0f645b48dd51b9a14f42af81a7044628bc11d887510b6100404483cb07aa00f401a83db07ca101c18d857b11023b5c1a283e51dda2d3c78b8b5703a2202c3228901184e273c6ea8b691b0a2f8420b86650fe20134221843f00521fc42b98a8509da1a642b5878680533a1c747845b00521a2c35185c3051a085407f848280533a1c1bc8d6f19e60f646ff8dbf03d601740f6853704f208744ad827b04de11bc02382f703f615d402280291b2d101e5b484390dfe24c420380650422231c18c84be858f17ec3f889f50f4e156c0e3800b1f323c5c7e2804d095e3d9442d83951dda35bc2008881037a0f2c1ea8ed71b9a273c225855f16921d7415e87ab150a29fc41e812d032a3a1c0b28dff16ae169c4c686f91b0a202c1fc849706f623847bb82c708fd132637c8a4c8907159c369447f83a2202c49083b888bf1d8c41b869f0dce1f2414d8a750a450ee65b480fd085a244c5b0439f8a6212bc1ad839f072217ec3f88b2901a21d74200844b07a90e465948700807300e459443778326177a1adc499090500e62578c1515822ad4555840106921c044de83d50c2e273c3f889f50cee0d6c214841d086610d426884cb108e0b6c3d5819514be135401c81d11016082c07f877286b71fc44fa8aab15823054257839f0d0e120c26a849910162da427482da860b246c48e87c885cb24a449182e482af2bd40ab42e9889627bc1ea410f8bf61fc4087829a85c717745b442db8b9a28944af830485731d6c0ad429b8fe2279a0aec72d16520ae20abca85117d0136026844105c6100402689ff02ba210c57287c902ae01344ff884302ba2b943e482e305b62da439a8a6314c20ba447d844f166a2bfc3a087430c2a23ec29589630c360dc42d3829a85d30b6c5b483791baa0574171804d166e057c6df89b300c22dbc68280b90ab6071c6e58de11bee15742b087351bfe29e411d8ae5166a067c0298a7b13fe210c3e483eb146a3ddc78b87ef1dda0e541cd8a5f1f8a12bc4408ed71f3211f46b7849305d206f474387990eaa0a1c20341578fe217ec4fa895514ce29840ab85cd07de16fc33b844b0a4627344e1860b06b60d341ea435b87d60c544038603110225121a7c01716a90b8e0268441164a2c7c5948401009a27fc42182bd15ca0b8c0ae8c1510b63bb442182bd14c229a45318a67072a2b947b28f9916523c5c5928b1f05b62da41bc8dd5009a01844ff8fc5095e1cd41cd8b370e0237fc52f86ff06b611f43d58931146a3b5c50f8f7703261a8c6df855d0ac22cec5b782e91ade0fb40298e871a0a07240ee898d0172071c52a42e38fe217ec1c68b490c7e148c4e789c317ee220430583d5065a0d344038603128908a6286840683bb2da478087bd07260fe41bb821b045204440ee87e5100e1c6429642db9016057439c804d13fe210c25784c3163e2c9416d85fb05c62d4435f812d16ad0b8e3f88739057a12c43c2838d15e21e1a16dcb370f0907d659787091366067c107415f8e5a2bac59a4157967e0af202fc65301ca29aa026c4af073e14c40ae8a090e82067c17184c91142100442182bd15ca27e45338a6514c2055c264884302ba0af453489f905c61fbc5728a09033e228420084af07362cec59b89b300be012c0268193143e126423f812902be077c1c8404d81be013202fc4c916760e6c4fc8ae5080212bc02f848282af2cfc3f885fb15c20fbc4fa86450a4617342ba85730ace182c0bb85bf0cee112c17e8787077227344e1800107d6126418a8a1f100e169c30181930bc2211c1a740698a1e117a02fc843095e126416d8a1f0622064c02f85de809b1004025804d03be05541c8806500d2017c5d681f502ae021c3614a09895e0e7c2578a0916e62f342424b7385c61fc426d494b8332252a328c65717fe194222fc2cb08bd2dc60aa83ed12952dbe1cd8b3b02a928260ae82e310862b9438489f915aa240434382bd146623445ae48a189862824503868711421daa264c4af073e1322306c60d0ed50816572820496bb1fc45ae44c982ba2da439c82e30986282450386870991224e3f8889294072a1434c8a0305a10b8e2578b290f0611e424184010252077c17183d496db0fb40b648698e7221a25b1c963103129d653a870e890b04b42424b6194be055402682c296bf17ec2e3848496bb181428d4b5b83020582570c1d105022d5a4e8c27f13a1271e4e38ae090d71cb44354b598ad61b7417e47ef91ea1fba570cb1f15c2139a5abc7f10bf60bc2458c7c914c62842413c8b1104d2d560b0826f00960c425a9c67b07ce0f5a5a8c19506bd2d3e0ca86be94bf04c452f4b4d837a35ba5a5cf990aa503462b6852301a20fd25a4c63f071a16fc4154a238d3e299c5114b4792c6186c0ad856714292bc62b38522942318ac541862b15e2287a3aacf65093212241d88381145e254c3aa8a1094ab06f46e581a712a6) (ReplayFast.packedGroup 6 0x22dc52e43118052015c13d800517c20c4436686cb0f0e1c22188c0290fe212bc16884da85cb0b943a08b590ad61e1a172c02904f617ec00285c7095e2f8423e42d1825a11f213dc531000909be5b48575108a0bdc1f2826f04f62912165c45106a6112c015420396d203f410142c192022c641be41fb8052015c0fd89ff09862da4002839b083e297c5f084af08f907ee02b802911422da402682d107360cba0fac11f159d015e00280570e7213a45b440e1833a2da2034c29f09f9015e0028029169e224c40584e916d1011e3f88b30807f202c552403b819a0b6a002c03f13fe17ec01487f1069607ec572804d01c22b3c56b8627033e1d0c5b48513007627d40238ae10c8a0014160805706322d6413c81f4800b07ec5728029007e27fc0708627159e067c5b487f106962b5c3a1803b008e2b843228401009a12bc18b80690fe217ec4fa8005062607d213cc83d12a9011e57b8aff0bf61fc4366804714fe1bac52041f584f215d417c82f7089607d213cc5fb0fe2148c02e829a83eb12643ae405d86ea29fc088403b83f62b94014803f13fe03843138b69159e1d0c56b85fb0fe20d2c02683e715fe09e40e88ae10c3620dc15e838d1462149c02e82c103ea2d6401d41f5875a07d4045838b0caa2664380405d81c207ec01f89ff15ca00a456787430c4e2da413c8ae10c3620dc56b82bd1462149c57f87f106960e340e885fb00ba086c0fa808b1172195213cc1fb15ca00a401f89ff01c2189c5b48ad70a262b3c0cf84af0c8a017416082c500ae2dbc02584bc80bb00fc0fd8ae5005227fc07083e708022b3c3a18741009a12bc18b80690626017417c80b505c106662ba857305ee0be41ed83e082f313d40c840e18bf61fc41a688fb12021c044fa80e105fa159c291865d0b9a0b9415e40e18fe217ec1a688fb00521c044fa8401095e171c3d5838080d7202c39c8892807f17ec01487f1069607ec25780e113ea00fc4fc83eb0e122bfc57b874300d605e42b385230cba0dd453f875c82f317ec3f882fd0d0e20dc2d382bd10722d22035c6cd0e2e12640234069965e2da41a78376807f1fc42fd80e113ea07ec01484af069a240c480861b080200fc42c82cb00d22adc5af8499070101a64fc87f10bf627d457283f705fa159c291865d0eba17346018a57051614a4085829a807f07ec47a8029165e240c480861b16d22b842fd82050c8a27e4200834d0fe203844fa84af04f20d3447a83a10a1e01a401f8a6900d60af45aa883d1252248c0bc819884f309e45b489f902ee087401f85cd02da24c407f836684f32d5413780050622162c13c8ab70d0e0df213cc61b0bf61fc41fb82fd0ace0f0414d83f5116e22f413c438187021d7213cc10b11bd08160cf819706f906661f7882a81c317ec3f881fb005201341f38b3b166e0b440cc820516d20e6c39a8b6f13661c2413c85df098a03dc2fa874303260384137828305f212642ba87630d9a13b21c8c2fd159d0dde1d68161010e07d202ec04d0626017218bc1fb15ca00a45ac8ace80bb0be42d689630aea186c02e42d1868e286a13cc9f9150a09e4168834706ed09e65428278840b0f9c01482050c2a1a1c3b5420590fe08143b5834d062d0666014804d167622845b4819907da077c50d43178c2e0f4a0fdc3b9085210d421989ff00520c5c1c8839f03f61fc44fa84af08020d241c085cd08fe0ee421a8433073e101c22f447f96d2142457282db0f5604c409681950b8e297c49f84d3011221640e8820b01fe295c55d445f91f62be2218c3450b09101e01489bd108e1daa1dcc317073e12bc59e87f113ea10041a483810eb90e7e30b860913790e4601483170fe20d2c25785fb13ea07ec200834907020e7c4ff8429086617343ae8a7f0f56300c09681950b8e297c26981d11822203c5b4828f0a12022407f8ae5041e0a2c11081650a06215c37a8a570722148a1cfc31708020d241c087f10bf627d42578b3d0eb90e4657d870e870317ec3f885ed08960f521a5ca8310490c5e1a58433086a0c5a1a5c04d08020d241f383d714360284197431788020d245a942c78d3227f450f427b862e0c720eec80b03b903d607a8160840b1dac3068611040909e650d88db0bbd07ee0d285a283d71fcc4e341dd8e6e191a0c0c67b079905ce37c871d02c9044634f8a67081901762d68a1480ab284457688b0809f17043b0403d84fa1ada01cc193086100a625780391f8a2ca458f8b25182a3c5c014834d007a013c031833106963b5c52f835f08fa126442d86ff0f0a3bb457b89311baa1e9c2ad81c700162da41bc856113fe2b944af83951eca1fc47cc804d0bf627d43ae809d02ee19dc208844b1ade0e4c14d89c91386276c0de85750ace3a1c1c38dcd034e0be4023857704de2b8432283b9032e3ddc4a48dff15c5013e01484af0f0611e409481de808f17ec57287f10d96117c30d403d805200f401c8b29182a2c9458f804f005200f402386bf084204c40ef404f96763414027842103bd013e0268d6f0392071c00580b9037a37342af83e700762cec743806313fe0d347cc8f171f8a12bc7b28ae510b60e5437f87851dda2bdc0d38331069624c40ef874710fe15dc76b8a5f00a610b402a804f1bfe1eac23e8f7714f2124c244879900ba1fa44e0867f14c229a40b986a315ca02e405a85c31b0a))) (q (ReplayFast.packedGroup 6 0x49a034c08d00d1113e5ae8b6a879302cc35043c791f62bca1e2c7f10a510c464fd831086272ce45b5430793a22da2023c04716d509ce5ab8b6a847f02c413941eb951607aa0eec42112950716400834a8343136c5b5419992021b720c3c8f7047d05e647b85d88037006c00b8188803b008400e818882270744405820a820b244435740dd8cc22c22032c00316c901662d883128007000c05580a900ca0ef402c81c516cd016600180a90156019405380590c32264c415865f0cba0ef45b3812d022a1d72042c26302f101960328003014e264c02c86191056269c4cf8b67010a032e20f853080cb000c05580a900ca032c3ca80a71326016430c882b0cba197c4d3899f010a0ef408a847b088a1d7206cca2513b2296a065c44512ad01960328b66817f2a0c56f80d8810b27e432e865f15ca0b6c54189f90cba197c57283eb05b629fc1ba40658006029c4c980590c3220ac32f865d108e01942e680bf13f2021407b83c70196304c55085130f9212dc4218119033e0a04109899310f60bf44ea852914f6087c131862f04360662065c00300b2211c05480ab079202fc06589a7089d021602c8003108e05d44cf8b69010a258a065c19f02ea267c1de84dd0a122da40428962817f000c42380a90f2a264c02c8619014e20ac055899f017e0ef423d848f02ea197c5b3818712c502fe5b38003108e05d40558059134e267c30c8b35185e2b3402181a112c60c1c26b8b6901160a04289820a80cb10840e24003934e2dac001804716d61d043a1896280072dac05f8003134e267c43c82fd0e11000e5b58059132618640ee8c0916ce000c08280cb0c5e1bac4a6806513fe0f142e6840c80cb01645b5800303ba1864604899316ce253406586cb133e12ac4b1400396d607745b386cb022601644d383c9133e0f1c30c80a501420ef40e2896309562dac5b38c0916d2000c2c380dd0f76183c26b808b0a12067403244ab8e86061e26b85cb030d0f1621984350cf6197441541dd96d6269c43c887b05fa011a0c3c5ab09321d720b7ca7f0e1d044e5b589a70c32044c4d3887916d618640ee861a82271fc4411410795be2492082c6e50dce18ba062c5b906f9016602c8b6b134e186443c85b912c60df43a04059818a211c0ba89630b7100960b7802500b103160008b67014e269c4cf83c50c3216e42df887b12c60314219841f13fe01845728699030e07d42278b6905fa041457f8af70a520d2c01d849914fe21144f940d99002139a06bc9ff077a1cc456740c596ca071406285b9020d03162d5887b10f2269c4cc899f0c3203140538b6b05fa044c06b84ab13f22dac0028ae5093223e456c82db145628c42c385971195031657285ab093218642dc85bf0ec6047c06288f915b22c0c16d8b3f01b1071624785aa82732dac30d8b408227029c5b582fd15ca12643b1811f048623e45198ad881b32da429489f4818b16fc24c80d9020a2b9447c8139038a044c278816510061fc431080c513aa0ccc5b4452b854e0afa083c96310c1036608380d88a53200c4ea41ed816207b2293c103153907c614081d10ea107b61f781650ba6195a03dc07b03d905ae5b4819d14f503d646381f0809705ac0b7804b01e900960b7802502cd146e3518ae7027113f65b58b290e5a18745a044d39652241c4348c2f0efd12fe3968ae715a1120e094843508f111fe247841d0b5511be42e815488db2c0c58b44518d462b9c5124115893211ea089c11502260712215c72716060a82204c08b051a1d843b2820e864f0ca4133c59904cd0c7e786882c863b1cb43db421b8436087418e831f064e0582203c2210a491016351879687a70a7c0ad82cf0a550f3e4388628824f049c42543c19b8e069c6f186ec8773170c4db8632876b17fc1e542378f4e156c6c68a731b9208dc204804c875b10b4215867a862f154c18b43818132299c1c08772873f173453585870ca50e661da8f008717128c23e4381821228821bdc39b06310dde1d2846c86a737543ce434f93d2174c4ae433f93fe1074568432f93920cfa18cc4b916e10c5e2ac855703f10c4e2e784d68623214c2f341899b2e36645b3818916b50b9639c87b285970f7c3d642c18e722b320d1cb6b03461df213dc19f0ef906b65b58847035a245a0ffc85713d2232202bcdbf16d237541bc8398809b1e9c2ad8d8d14e6125c1bd8a0b1b7e0e940ff897d0a7500fe30b80a705e100a630a803e800b00a40028057009a1cb413d89ff083e10841e789030bf60b0213dc057009a1cb43f48005005212bc0af89011206186c13d8057009a00a40af86170e5d09ee28d848f090909be30d8b3883f727242b9862c83eb2b940fa404d800a12bc5a8805706221d0c3a0819f005209ec4ff84c316d20de46df81fb19e61e9c2ad81c71b9637546f08df70aba157c1728e870aee0c6c02680050bf61fc44fa8be10596105c7bb86651f8a12bc570864506260c5c2898b0115fe2bdc202826f1dda2d8c2918f170cc634147cc82d11bfe2d3453c8d8512a61e644b98a2f0af614dc747895b08b611bc2c08a6d13223be42c88549069621441c382690b32168410085570aa63e447c0848b105a167c4bf8d6e862f0c4c014805707d50c4e188874104f627fc0fd80050bf61fc44fa8be1082e12bc55b87870ace148c32e82d105e219040dd85cd117a) (q (ReplayFast.packedGroup 6 0x4243088a91095212b4251824d022a11ec24982d31d0e1e6474d8ea70af22d943f88f990c2e033c32283631d7a160425d836316d20de44fc852d072a3ddc6ea8e9b1dda3d9434689cd13863c5c29d8b690a120d2426e84e11316001c0b5832d124d14ee7e2845d149a3a8c76b8e8f105214ec3518974897717bc3ae42d396ca12ec16985870cba1d7225dc4bb111e220c4694611849a11e2264c01d099113b6533804882a327e457741098212054412684ed16021e2417589810f821f1c3da44ed82a21acc5b340cf8b0e13b446587c50f62033c06a83f489db026c2c380d31195101e2768b64818f031c46942eb93f22a6210ac4a708f104260a8824d021208545338479152230bc4c44109821208560a8824d16ce12a423c4109849a1abc0a88a67013a026458089f90ee6262408486110ecd03d60c980f482a305442198435108d054e38a8b6482a327fc126824b0492185c3f787cd0f8e2c7c592887d160227a4352869502a605445318adb0d821d3456880ff0d9e0bac3278b690116253c20382148d4b2c044f488570ab21a541cf86c114ae2a3407f870f0d9e1a92350c5bf0d411b76557832d0bde050c412466792be289c356832d100e1c4433386548d9f162c54881668d8712bc3d546c193d20e7c4c446af8d5e107c210884682ff19941ec404b82fe012a141c2fb139e0a0a35bc4f70e750a0e17b8959050618c2357c24d10a913b62b984ec8d4319744b28a9a857f10041ea42ab85560afa346cb2911f626dc03283708ce7201c0f0466f9b0a33cc33289728cd7258c4ee88c88cc31b3c23c462b89d62da2069c0e50ca6034c0b244fd921e24445b5861b09f9165e42182b70b9a27e451045339222243c30d426f84de2daa288c417090111de2558b4d1b9a069c3b58b6487a323ec38443c392c60b82145c9ef13ca0f42102c9e90381050629980e908ed03764fc890112061a8c573828b139e0f9c3fe85c305aa25642b387870e620a345b381410c3617ec2ac86930a22037458f83848283050414583e70ffa273c2e182d50ace1e1c5b386a315ce2404398828d0ada27e44818b6b025a144412986eb02060744140866b107a2994514414185160f9c3fe89cf0b860b542b3878716ce1a8c57389010e620a340ba856d120617fc225859705160f9c2ff83c30ffa273c2e182d50ace1e1c5b386a315ce2404398828d13f2240c30d84b110da2da407f855915c205b40a08b1f0409165e5b588470a221bac06587668a231cc4369872301fe2da4140840f832e05b2145c34d11f6103c5b589031202186c39687e9079a185c26a8b671016074428889f90d462b9c2e1828d0516028405280b50c5e055c31985971086018431385aa8b2f1984179428b8d46103c5b587e90e5a2b9c2e1828d069a23ec48189010c360f3430b84d516ce202c5b481d10a22068458f8ab30ab227e40fd89f50c7e19fc2d5828b082e107c220877305e603fc0118b6c85170a2c3e4862b0b2d1986544803a8c6702945b4867b07da03dc0b6462f897214c2315c8431089103e1a688fb079a27e43518ae710fe02b43fe89f50c562a242478627081e1d9a315cb67025a23ec43f834d079a11ec3fe80ab015202b425c828b0b2e159c422878700c22c6a2cbc5c305aa18dc49187cb07dd103e491867683f71a343fe85c317fa07ea09ec24d10fa11ea06ec5970bf61fa44fa85c30e5a1a8c37b8ae70d0220ac06e81650cc620f409e840f0596146c3e48a7f140105062fd85c30e5a1a8c37b89031202186c47d834d15ce0f544e783df10561f542b386d3021a0fbc41e8941027b050409e870f14fe28a2288c9f91202240c30d88fb069a1a8c3f48ae70e5a17043b080f30f461ea407d85110d461fa4573872d0b821d84079862b11f60d3435187e915ce1cb42e0876101e603a423a89ef0ca216243c38b6702ea18ba315c48f0bf61d64220853116cd1446319847510fe1d1c1f389ef0342156458f81570d4602d4315884312460be417986830a2219fa315c6270c560bd4474817a8c6717ec26089231386156402a462f8e8e032c33d4183891e060a314c9f912e1189e54488268bab17544b2895c824f028c01981268c431be446081888c3b06943a44613886a16aa308c49915221202307c335159d183648081f48bcf2a1420245e1894612b45bc45d9869a1e122e7c00516c9043e04785ab16ca126430d8567021d169648389dd10ae21ec2d289b7135a2ca45b58b670b9e162443d85a5120e27744db89ad16522d9c5b5812d10ae19bc23c85d90ace2d922ecc5d916d604b44ee80a705c6094a2eccb65091e1264580816901f20b8c12980a9077a216c0cf8257100618c432f875c8b9f0b442c4866e8b6300741b142e383a20a04171864e8817093c48b85b0841b0e5c205420b841a082a2d8c1d10ac62da22d2c08d011e184a07cc34f0ba603e432b45a3939215cc54286c081c3038454f45978bf61a322bac00516c910b621684788ab32a3c29643cf93ca0f3a2a4c903084d14b64f680088a532d9c254875289ef256431b42258806089203dc4f700f5144e42182f289cf0de43718b6889b715cc3f8863889af03e407586508957071c0e48d6e83df25640f743778e522cca01dc03b16c9012e0258b66809b0ddc026410f821e2d92068c0d116c908de0ef85a4845b08b411b41278022) (ReplayFast.packedGroup 6 0x3413881e287071c9c06e878486cf10a426e436594da26542f1853e83ab256c00d871d03a90d8e39f89c486b7022c328433595ca29f2187c9ef13ca0f5217dc42905f505760ae8c310f250bee0d282fa86172a140884307800a2d9a110c79b04422da2182cf0112f63c0a17dc3350a090b3647a886a858b18745b5429b878229e2135c915081909365b481970442084a125c843112909262228449112909164b2834e80c70b1403183a0847b27fc49884cb06a1088e1968382842b272441f85ef0ade1ab40b242038aea2d9a0f4c35b0daa22ca0ebcb650ace0fd20c8c9f9063905de2bc857b0bc63a9a0b8c9ef13ca0d2423a41538f4e125a0a2c7eb0b862bd41e4413d8f3215f4753834504d5049605c88968243363453941079522198207acae713f213b206ccb7914d20b32067c9fb0e3502fe0cf873904ad020e0cb826109b102066f08df6800702040018c1b00722da430b887d02a102060018c1b00722da45b386170d660542033c61b00d5018638e862080731abc4fc8b650006306c42c824d049602ac0548ae500721f34033806114a228dc52582bd0dfe210c1a483bd08de045406c406180ce00e458f87c70f9a1abc5b280031836185c05387f113ea01842ac88530486020430b86af014e27e43f889f50ab219741c6875d093229fc09e837506cd020629186530ace22d4454815b010614ec2dc82bd0932210c3ac406780722c7c3e386af16ca000c30b80a70fe227d4124824d00ce15644268b670496240c05f82430f0e162408787f90c76194c07283f110fa020201cc6af13f22d940018617014e092412680670ab21fc405480ab10a621345b3824b038a00e4481861b019e185c124824b049a1abc0018b6716ca02ac05480a700ce00e448181c513f21fc44fa8ae50ab2214c42687c105fa2adc2c4810f0ca603941f8805f10fa1d743b9830514fe043442f40cf9126201c05f82430f0e159c087852305360ef4331811107ee29fc18a40bf93ea2b944fc80ff146e292c0b682bd060a088449189290a4a12ec0b7882a80731fc44fa884d136600e457289f910a6162417e839115b20ef45258115048614ec0ad40398ff200e43e0863b0c9e194c07283f10406108c040403993f22b9442c8b3515b20d241de8a31057a210c23d846f007223e2041ca3714ce04841c682430b95020634f85cd0cc615644fc87731262084411085030e260c540838b1f017e0514512406793f2306c4268aef10162c9c51c8a51058614a434f81530a06162c3b6864e80c32d945b3800480bb0ef4343405390fa0852018c41b14d900ae6df837908c1009e2e18638801323f4527400396ca02ac06780a9077a21f4357824d0492185c001855913fe2c0c39c880b15de05ac546845906ce1b3c35486530c9e2c9c083876912aa049456a8525163e1c3a001cb69019e21f44ff824d0492185c0018b0310162bbc0b5845906ce1b3c01540038006092c067887d014e1abc12686170fe227fc572827913ea2fdc2dc85bf097617340b28499150629fc3e4847d0cea20dc3398a5912620dd407f86a711561842001c0a70fe2000c05580cf01520ef47e2887d1eee3e644ff81090d5e092c1248617048a002424c84930912088c19883df15ca09e44fa811102ca12ec2f6882907aa07cc2018a768013093423e824904962d9c32280a70fe2033c43e89ff049a185c54884ad0946009c4988b9d09fe19cc46f8a9914ce03fc1f7816d060e13dc11e821d110e126c17a816100620022013c0cf1522029c3f8887d16ce27fc357824d0496092430b802716ce128c2568a910fe227fc07f816d14f6087c443805313fe28cc3f88ae504f20af442188450eb20b5414d89cd00b9014e3398a9914ce0fbc30884f7047a162c24d82f502e200c4502402794b22a5c53383ef105613dc35b823d139e126c17a8061140a211c018802700a605c2015c7790c9d002601381708007029c067887d16ce1abc4ff824b0492185c12285c500062a4423984ad094600245778b6900561714053861714ce29941f780f5014e1abc5328a6707de1714054861700ce299453383ef14c629843d887e70fee2abc1cf84b30d0620ca033cb6513ea1d642e6806106ca019c0bb81e90106020207ac0f516c900ae339830b126203fc0b68b650fe2242415e8a7b03ae087c421888703220bec015830e81eb1fc4484882b09ee273c17a40038b8a02ac06780a9077a3f1443e8f77014e3e644ff81090d5e093412582490c2e09145b2847d0932124c24482231736000c1ef833113fe0f5420183fd0fe22b9413c89f5022212ec593893910522da420280f48007185c59488fb0005088e3f88d050172156c0e38b4d1b9a19bc6e484950016157c5b383951eca3b5c572800504f224244fa81111d363a1c16d8b270aee17b46ea86451e2e14f41b182230afa1e641a28ea7149919f643d83908ce727fc548845314b911664ff80ff08b2295a32bc611066619f22e5c15b0b961952308c6530cae022c089453b8b921d72282c5050ffd033e0678b668007000c40b452d8fc619ca067c687019d13b6498850915a90b4e34c8a24819f029c1268617019e1acc0a88a9108f105ae53284ec819f1abc1268115019e2d944fc8110819f33cc3d3855b038e002c3328d05169a37342af81a71baa35bc1ec853d044608ec124824b0d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc00184ed096a13543f88b64871b20dc22d8ae5164a2c7c23f846709761e7c5b28ae50fe20af4530838d0c7e148c259860b100a180a233c61316ca115e21a847f0c4e064c009812908ae06a4233868489db2d942fd880b02d62c0c50388530ed62aac23f836d0f92295c41886a90091137e1f3818089b3015c42044bb8cf61d1a25ac13316cd12ae776859e8423227c1088424894b17ec2e38b66894302843d2442f80c2290a115cabf085e08462f18ea2810f021c27f822b0421127e2fd8676890f12bc242440796ca2a14203428f851e24ec6c28152890305942e688648097012c5b343ab92b60624521414f909e24b41d28379029d0e9e6b780b880970eac1d3804a88ef35bc193446d950a1b5a22dcae500ae1efa22bc4a90905114e30287f108ad06461be81a6829f374c521414d822a114c4a8414b96d618541bf4149964a05340a58149029e0c540c840b9817224ec6c28adc837b15740de424786d60df42af81a7048d1136481853a885f3afc4c7442b9d7e2642212cebf0b0105de43a8176883321d475443d98f3205da1d2cdf5145d0e8e2558dca870312ac6e6400b8956002a0e3c1c71b950df60e38dcc86d7071c005436387b214d2193c3d90a6d0c461ec8dc8851f1e9c25a422d8f4e156a05cc0b90969073604e8380809b08b402641b983720a3a0bac3490bb10506049860c821f23dc39940db92060d8a041c86f062101ae041837d00d62ca43d38615064d01ae0418b6500d6185c3a3406b8106036c1be8dff09562d9c0358e87021e1fa4396880b0bca0bc40a0848f12d1050636586cd15ce1a8c54285a91431043e0ba81cd14f2043c5a68d050171038e4fc846c81b70df46ff808307ce12ac5b3806b1d0e0d341b583a3157a2a9c1e683d50c2e02940508d0513de18bc05c8b4d0282073453c810f10162d943f486a3150a179c178851b106a186c07180db0e221ae21d1c08306fa17ec68280b9064d0dae4d1836a86fb2d9c1be873516d10df60358e8716ce020c1be8ae713f2029c1f383a31606020c4fc834d12da01421d1ca87092e11b21bec12d10aa2d940ab408396d6029c0418b4d1a0a02e21b5c4fd16c90c9e2558b4d028237fc23b8246858f27e4215403993ca00e2041ce0116d612ac5b381411b9a073453c80910502020a14dc78708d906f62af81bc848f29e40e6422f897221520dec29b0399043e6e681a680d701ac0e387a70ab501ae0de822f00d615dc08781bd0e6a2d9a087cdd3048e043a133c0b90ab508be1178b68848f341405c8b4c80d706f4035822f8e6a2d9a0decdff131a05043d38b4c81032da46ea8379010102465b48dd3093e0202034c72101221b2c34b806882ff1e3c35041759baa2da400583790ac105060058dcd0abd043e6e68de10dd9040e2558dbf0016372c2af406b9ba62da400585610abe127c6df8dca80b727e4276405786fa3a6c6b781c9038e002c5b28ab9158e2b2c56188fb1e2e23d47768c2712060d3408783a500d6380402d80a719e634143d3817f034a06f46e48dcd092a157c53c823b02063d9450180dd1d0e36fc5058799145e05dc7478ea308b616040a08b691baa015c1bc853f07e2264477c8591065205d47bb839516ce361414086451f32099c2a1881d045d016e47d834d00b60f2a0bacb690a1202a40ba8699034a02ac217850714e213942708843143e045459e8195048e12942508361131603fc0fe4141815205d4055884716ce050421786b282831a640ba86ab00d20654219810708f6294c3138859090d040e0d28175108e109420c86e911fe2d9c0818a5310b21132081ca910d11016e0358e01021e02341be8e9b1ade07240e3800b16ca2ae45658ac311f63c5c47a8eed1a0a02e40de8dcd0abe12ec0ca81031f322d9c6c282dd16d2374c6f086ed14f208ec2b4825319e619bc0e886651b920e8c0a08a2f10ea05dc753805b083a10a47b28a031eee0dac3b98e87072a238c38e87911d1e3af429c8ed71d4616044c7853f07e23be42a18591064d016e08784bb02062b2c0358b6516ce065416e8ab904a607440a083a5034a094413188030ad2016c5b4810108060ff45638c27069a12044f181070d6604544e5878b058e19b42b689290c59120626f848089772b2c5638b65021e0d8408783a500d60694355890b16cd0a3e07f86ab16ce2da4140828e80d723ec1d2887f120624045b2861b074a043c5638acb1586309c3f881a50bf61f844fa806b03a22da428484e9048603fc211824d04f21a4c1f781650cee16fc48c8518874b2d945658ac3120624045b5861b0fe20682087cb67120223ec1d2887f082a1e1c5b2856702d22ae45638c2712060d34096894d06da09e408783bd01520b844f182d70976112c16a8929070112ee4f183ef082a18c2087c12d129a069443f8567021e16ac344811509261224256811107de148c401825704fa113e4c583b589f229ba1d2cb6515962b0c481890116d6186c2274353874a0d4a1bec8fb08020d341da88fb1586240c5b2890115960df44de80a9015601745b344678f12297c5b3435388ce0d4a24bc4cf0799121e421846e89031784243848088e720ec34d8a33144911860e882810c8d112657288370dbd0f1e4ff83c6879f185459483ce888b2bd406740c7818e2322202c9ff08f10fc63478a6c879312a428842718026) (q (ReplayFast.packedGroup 6 0x43430d80ef02b503566ea80d516d104f61888d6e825f06441238a790279045e56e8d6e820319cc23e40bb95ea20dc3e440278fd60ae4396860916521f8401380bb0e5a2ca43f586090fc218a416786cb16c9009e39682b90fd6182459487e10176009c58189f9063a265c167816b0511009e02b872d05721fac19b8b690362182459485af0fc204bc01c825917e620641308027077218f421b4027916a22ec05d85ad126a2bd430489b7004e170c15c87eb12c6149c2f48101152e045c3b04377859e2b9c543431790a6186a08bc1170be6059215cc0370e5902566ee8094845729b421541cd9d1e08aa06aca4901a9060e524884e82772d9430d82b88187030c0c140fb8b8a04ea01bc31715ea170c1bb87c3101619243208bff100e203c01b81d10fd62d940e688890d461d8414681d90b1203ec26089c3139a0cb41c6c6a313f20af447c8843130d03ee1f38633016a00043518af50b862da44fc80dd08761b4c13c80ff021a05b40b2819d01f61bfc1d78a3311f20bca115c41904550dde01b880f100e2ffc320864d0c92202c5b4831716ca1fac2c581c50b120ddc3f586a3094a0e6c39a854d03421b2c0dc83bd022a10ec3b143778982148c4e1832d0fd61a8c0ec800303421bac20689f88697123c4b4431797fe190418b85c31392136c5b243178c822ffc01b85310196108425d848f0882261a0ecc74713b613020dcc78702bd037e2cc80de81af240c0af40c181822da201bc1d90c1219240828b650c9a1904403880f06961f144cf8003017a0a7c3048b2906d22d942c583170d462b9c18e8315006e0a7c57385b310f2258c36984730372035c08a434b8c122ca43f5838512c500de01b802c862f2ca443c894d14390c564fc89bf136219c418a8a7f14490a56573867f0b55081e53f8450839b07345b241ef8852081a0ecc9b7165223ec1b841cd8d46101a060c19d06ed009e06180c1004d060e0608636830328fc7cc855081df27f441d404f81de013a0bdc32712b63a1c50785b112fd052e1a483d4811b02340478452823b27e422d8b2e82370fdc02b8ad882332da46ea837908d503ae1bc881081bf1f7418b40d59bba02561bc892c812302446df83c0804f1fac01340939652052a041c61f04e50156007854f01bd010e02a80d5083a10d421484cf012615642fd8837008616b450388530002015c57284d90e8a257c51386ad02ca137c53083ef0b7e020c24b83d5108e27bc08c88a7117605ec36e8aaf074a201c17886e716c9020e4e783df1285015606a8429099e010c0418b690b5a2d9c503885301d6015c04a811b01aa10740758ae5140e20dc2148095039a16b4267805709b2024c2ac85fb0086020c5b389ef0232229c45d80551532000c0b289e30891046e1ea89cf089217340c08a5c812b00042d680d5099e10d40758057140e136420e80930bf620dc0218ab5157602544e784490b9a0af45b24095892e0f5442389ef0232229c04a40eb81aa10742148435099e024c2ac85fb106e010c04185ad16ce281c00084d907be078c1ea884713de046445388bb00aa2aec55a809596ca2b943e4864714fe2a0c2e6880702f60c5202acae510de12645b48a0710a6023c04a811b039a2a6452e851702ca0fbc5308a0d0d6205ec23381d903de015437585a681ab136404985590bf620dc021808316d216b45b38a07023a16ac24c848f16ca2b943ae84eb0892273c1a483d513de1e7c4e689c301d6199a049c08316d22d9c000808f012602545b580d5025a06c421a80df032604542d5848f0ec504660418b6916ce023c0498095023210d409481b301be064c08a894d0ec504660418b6916ce000406a834b00022d9c0418b6901aa27bc02185ad10a60a5408c85ad13de1fe42ac808316d22d9c548818316ca20dc26c8181057a229424f817b139a0cb208cc8cb119204645b2894d0bf627bc15e85cd093e27344e185948697015c41b8ae50f3e27bc26b8b67129a20dc02185cd057a2d92021c08316d216b45b380970086060214ac0010cf60f8a0c0ca8f1522000441b894d09062d9415e80d50302137c26782950f1106061e285fb0c7e2c7c1a540d596d604b458640438cbe010c2b68b648087020c5b48b67030217ec5b28b670b5a020c5b484d90086214c25580d50b0e232a0c0cb6b03620e3206ac9ef069211d2021cae5129a046408e8a0710a6000445388a311d6239c06a84670932289c5b28a63033a0e342fd84ab008623645928aff09c61ebc56c404387ea187c0c08657008612ea0c0c3e70bf62d9422b8a53030203fc266861089570f142914467940e214c00086130b561344267842909be0e941c6c38d0d890e962fd85590a461f9c3fb8222871b2dac479875f015a1bba0dbc1d11016093a041c05716ce0e345b5812d1606281c429847f06da020c21a81b70f12045452980ff0a16064c3a2408396ce0e345b5812d01060db46c280010b5a2c0c4238455097633cc116847f140e2b9441b81cd1dae2c346e9800b1eee3d947cc8e011d0e3c5c1ca8e9b1a0a199418683a713b60df423284490abe36fc471898d04a6371c1e0857d03a22d946b78ddd14f20d1415e8327128e17341d28abf0e3a1c1474783231dda3a8c1f88a0f1df212ac2bf438d960616b45b38a0710a600042fd838d0e7217ec2d68b67067a0f7c22a83d51016) (ReplayFast.packedGroup 6 0xd62478484803b0a1c112401b803612a401a8ae7003a2ca415d8747053e04a409883ad014200fc0f4401d96ca006c2548035062600740ca82ba807f210c11b401d8e5a185402f401b806a04e45948d0504ce2d943a386171b0a0e9c1be80a5014218bc1ca89f91eca3c5c58f8b251f3201ac7bb8dff1dda00140ab80dd1d363a1c01f8fc5070612fc0d38af714f2037c01a806b16ca04e45948747014a028431781571d0e37fc68282670c2e36141d3837d007e0e0c0d38a7907b2001474d894701ba27e425f8af71f8a2b9c13c83951eca0f9c78b8b1f164a3e647bb8eed066201f41ea840307fa006c09c803516520f9c19883d513de01ac5b28747014a028431781571d0e37fc68282670e5a185c6c283a706fa00fc1c181a714f20f640028e9b128e03744fc84bf15ee3f141ca86a31eca3c5c58f8b251f323ddc77686cb0d9a35bc56e804f01aa3a3c1088ea3004e1fe44fb845c8037169c4fb889f08ba3a8c7478d6f15ba03546cb8d9900360074030818503160ac415980e506e5037e76b80df025e1a8c39686cb0d9a013c06a8116825f169c4fb812f060a0fe4196820681cb13d42778b78809f366438e86e1089a1d8a01fcb65027200d45948747014a028431780dd15ce27e413c86a30c2e0f9c58f8b250fd200fc396814b077a27bc2d58295093204cc07285a709e20cb44e1804e81cb0d243f487c3018603941cf413996ca0c4c36686cb0fd200fc3968aeb000a06e43c385090bf6010c32381390e1616ec351819d081104ce2758433086a19ec1f14055886a015202fc4a906d213f42da8478807f2d943f4805f09522da401a880b01261d1c15d8133007d017e5b4872d006a2d943f480930e8e185c3b58b25163e05d423a89ef00bd04f6217895a8183162c16140358fd61cb401a84a90bf6170c5758b6513ea0a7c35180dd0ec20a3409e8a190b92152c045877503a2179420280c0827b1cb45b28407006a17ec14f80dd095204f42fd84a90e5a1fac405829f05e217944a886cb0d9a1a8c3b1413d96d2143c07e813d025204c409985e503be2b8415c820b011227e41748867167904f657581ef0eae27e433f8a3515a103064a8826a812b123c1e4405f95ce27e4013872d101605442f2805f0cfe196a01ac13d1f322c7c5928407004e3ddc3968f1719e608b43f58dff1dda15d474d85fb0cca09bc5b48dd516ca07ec4fa8d851d0e0a240c8824714f20f644a3803503f617ec3f589f515d62c7c592872d091e14c44ff844101ba1a8c4c383f1067e29ac1ba8a7f09021c4c546818d11da0bdc4ac84f2806b3d941ca80dd1a0a06ac04a8e8f04223a8c01a872d0fd6170c57586a3051a27e45b485fb0aea0d242848043033a0ba41078499011602242d58437077a186c0b48ae10182056a01acfc50dfe04fc22e8af71dae2a4c1c380351add09be2fd8aeb0e5a1fac58180db10160bc45b2840f0c3614c4480833e827b1cb43f585c315d617ec1bf851d16d2016c5b2830701ba1a8c59a8043033a09bc2048436812b0a2409e809485d31a8c2fd87eb15ea27d420682db093e03944e1880f100e1b72072c2e901c9104657a895f0b9a17aa207c6a30bf61fac2e189f515ea1ae413c883d0c4e190a203cb2916ca18243f589b70b8616b404689350272147447e842687ef2cfc20641d98df21c740ec40df9d363a3c7518eed07b2251c1fa83451df23d94776858f065211747b28019066e22443d080de87eb3a6c583832a87e319742de86b686830d0430743af920628621d2ce911d460fc21c6c4910d8d0dde7438a0e86971cb429642219bd608846f440218042007c4974337812e026447140b3816202cc4714019802e0064497429f882e14c201ac22d051e064453c89471eca3ddc7768dd502a6035474782111d460a7c22e842b13ee0d9401a8468827f251c7b28f771dda0d1409f84c901a904fe4a381cd1d1e3be47518591027d0cae55f849103990aee23c83ad0e8d0a7e7b28eed06aa25e2144cd6f051d076646b8188829312c41bb413f9eca3ddc22e83291d5e3ac435e832b1501040608085aa81df04f46ee40d78cd21952061c5fb004e0ae439685e503dd009e2fd802681772c044824027804e06642c48b650e5a009c4e485c30572136c31e8437053e056c03482ba816b0d9477040278572009c077872d0176180406b8437163e2c944fc80c317e6104431e839f03b22d94575867f071a1f241f380b50a25030e05d872d057218042f28437004e0d2c42a848f0c7a11044c340bb8bf603bc05d838316c902ee0618b6505721cb44fc8aeb0b861fac35187610b122fcc2c382bb0be6173405d40c38fd60ae439685e50b86009c1a5885506be123c0618a9108821adc5b287eb01de1cb44fc8aeb0b861a8c06e87610dfe057c0a4813f01e62c7c2c4870f051229fc24042bb96d22bac39685c30fd6056c30d869705760bc45708317851a03fc20742898e5a1a743b086d9062e1a4c38186d8828b1cb442d40ef857225340778721051218042f28b65028a1c8457a85c30fd61a8c3b086590b0e0594325829102290a264a680ef16ca17ec0a28af50b122fcc2f48279164d03be3f585fb01de1cac5b4850915ea170c5b286a3033a0a34107808b086d03be39685fb129a2d9457a85c305721fac35187610b122fcc2c385e90be609e42e687070176))) (q (ReplayFast.packedGroup 6 0x3162fd87f10ad6242417e80c483cf04b425a827283c318d414e41df94be02520e1c50f032e0a0407e821d042d053e1ef881480e336fc6b7828f1b8e2d940388209125a1e046df814f125a139c0ec41c18e720ea20dccef5003207da094c12904ba3b5c1aa8126836b071c06a417b9f1e15140bd41b19b7e0edc1d983ab0357088443b87bc8347276c4dd4195874a3b820c8c8fb16c5063608f811a826b04d4216413796d604dc055825280f7087403d407d866201f2097cf65025d062e74d838d12fd06161ca810482f7049c379416f905e0c7c1db8a3d0a89021e20d8087064905463418b1081a70f9c5b580a705c101a65b2802916d6034c0348687077a027c0d140d380522dac096816f035e07440a5887f02a22da458187270dfa0ce4575847f13f2046c0698433086a2232069cb1d00522dac09681af03a20aa44f281150f12114406989a502bd034e4fc8b0313ca00a45b582eb11ca161c13082a304aa1864069417989120e2a0b7c029034a2daa090c0610241057e5318a6101ae0e7a0aecd6f051d035e2e880d682af20244098b7a82a7199423b415196d606c4479414b825a07ba0a4c4a30909051677a833703ed050605c8d6e827f12e4298413b84ee1b4209cc0cd03f103e67b680f882673a6c2be849107b104be19488510b32259c0678f9103f2154c066412988c63c341a141279e16097a08bc48b0b3504163ed859a81f31f6c7c140f59df63c42079cef90b1d03a677c8f1081cb0dac2b040df8aba158206ac36b0abd002e005855e819f3f142d040cd9f8a155a061c1c3074607246c681531276371c24a8a79128e2afc77c8f0f10a21f6c7c08ddd125a3a3c7518a6d1dc23bd4785882d1eda3df47c98471147e002c2af857707b20d142c283290b3a0d7411982ff1fe1024e00984a0811f123c313401d8a1a0072046c09316d5021e0438b6880e301141b1406d811e0502034c00d024d014625a865a808b0a3c1884035882e12a401a403b868a1632018c0311dc100a600d8045007600a40028b6480771074396885a8053006c014872d10b500a60228433086a19ec3a38b650d461fa400d80450852215c01389e902f22bd44ff88f10b5a185430d803b003605e402284290b5a186c478815707ce1a8c3f48027086610d433d89e915ea27fc014849900a2186c30a88570e5224d433589630aca01a40dd808d0f91014602880c306ae06d4038806c8187215c21989ff077a297c0b480330cea056c17a88cb0d26030a01dc40d019a00ec03480510e5219aa061c8ef0d750236020824a80d3215c4f48a2b01f21732022c01b028a1cb400d8af513d22d943f486a301860144022894d16ca1a8c3f4817915ea033c30d89f9007501462e085d30ec203cc3284045893216aa014c01b16d2011403489e9018600a40284069960a0b32022cb690e42006c022885b0186014610286170e8d01165b4899b0036134c0618028807f1854405864680731be40bd403790861a0c17c40298c2a070200dc02916ca1a8c3f4872d003600dc5b4828101fa143c12681e6806f17ec01f8029082e2d9435187e915ce12a44ff801b025a202c01b887d05c20b444a8844b0cfe146c3a283af008900de3f4872d1652078429985b48053006c01b887f003600a4575872d007e27fc3f585c300722d9413c80dd0d4608f40f3828d0bf627d435c8b690502065c126820f01fe03dc0458243086e01444e789db000602ac0ef830e80a303742e1808d0fae119201cc0290b86006c01b8aeb007e27fc096841d0d5e2f8421085fb16ca07ec4ed82e10d1602341f2895900722da4140805116d2170c046868b0fd62bac396890312021e1c36d831710d9014611e870d00d2100c4f78b690052009c575803f0036057c11e870d0f8e0bdc0cb863b00a101a61af84b705ee065c1e5821b03be05b40b1802c80a3086c107403995d601a414d403795d61cb401f89ff003604b447d815d119a10d421984d116d20a0401b83bf04c2096201bc03f0e5a057420e89ff00a22bfc08b8b648053006c01c8b65003604b401b802901aa2da201cc33100f900de396803f13fe037c5738b2906822d9435180270fd218240728b6901ea27942ac80e902520f7c00d80e516d22d9401c812d050200fc26882590e5a27fc06f8b29004e03d44f287f9020a00dc43680ff155904a615086291222243c01b861b10da1a4c1a58473148e292c18a8a7f1506017c1118681087904162ac872d16522da407a86090d462b9c3f4831d062a0dc409485b7020a0a343b74129878621b407f8aac822f182459486a30fd201441dc83f7038a2bdc0b740e980360a0406f802715ce2d9401f89ff025a12bc361822908fa270428d849307de012c1ad839c81cb2d9401440df80361abc3c8803f083a1cb40ae407d80fa078a06ac261014e189202fc8cb1842233a01fc01b007e029c3a38b6500521cd45b4402996521fa401486cd029100fe00d812d16ca04544fc8ae70e5a1a8c3f4805f01aa2da42e18281032e0a340b680ff04861cb437b85c30fd21d14302813b086e03a43ae866d007d03565b2872d0d461bdc06e801b025a27e457387e900be1e3c08a851b08a213c43e887be80fb0f7c035c30f0005017e24785aa809f23ec40c403792222ca44b18036807f15b431b40378c121cb4488890f059e19e401b86cd0fd9) (q (ReplayFast.packedGroup 6 0x2a1416b821481172da42848b6516ce006c362828113aa2ab407b812d0d461ff400385fd136e27d433b85cd011610cc423408b88f627e447c401f825a1b0c00f86868107259c161405d8ada08e2016c1f90de60b3a003c007005a15d45b3402d800e0b641ed89bd06922dac0d280a901560ef41da8b67095e04b424382230591001e5b38b6500ba3c5c55a8aab15822b1456180430116006c5928b1f0bf625340168dff000e134421484cb1eee3414332826f1d3637fc679822d003636fc0e3815d078229e458382890cca3d941ca87f11dda087413c80b516d2375400b837908ee256c4bb828d05360ca42cc806b06aa0954428896705860ac40fc81811f1e1bcc4178ef5044a020c2e4844d08362a141bb40838c362b841cb892f141e030c743400796ca2d9c02e8ab515562b040458b25163e17ec016894d00862b142d584891512124c2fd87f1010617ec3f88349033a00741da898b043a09e40888007089a0b6c1f785ef0b7e18dc4e18567065a0b4c0ad408396d2202c26a80830c36041c0b585d705d60fbc1b740c3950a085205ac7f11016293c30d84d480d73b5c7b281951dea03d4428896705860ac40fc81811f1e1bcc417816f07260c2c743402d929a1fc40a5821d04f201ac2198435005a0c340b58b2680d70d2410e81a5025a25343f883b5022a031416d825b04fa112c03588988117010c02e8ac515822aac55a8b6716ca3a6c1a48f171dda33cc5b58e01025a341433281a5042205242198435085210741868b0d108e3ddc7b28d6f16d2374c0f183cd07960b5c0db839502d63b5c1ed83e50806036c13c82b502ca05cc38388e3011610542e18a031b7e081c6c28e8702f20d4c37d83b1046a02d4061414996ce2dac09681a504220d241da80c481870904061825d1dea3e3c18f82b8818b05242d5868909261c92045c65f0ada27d431683e9123d002e005808982ba0e0202ec05d16ce15d402e811d00862d9474d805d16ce006c1ca8cf3045a36fc0e381b51e2e3bb45b48dd501020de42748f651ade0a3c35a8b2d0266022c2148f771a0a092c3328aa3160e022403e835503da37fc194895b1b0a1664146897704aa21444b382c3058e07e40c08f8f0de620bc77a8225018a00e2044c05d16ce006c5b483791b7e37546b7828f0d6a022c1258aa30ab210a47bb822d036a071c0408b2d026613a47b289f900862d943f883950bf63c5c7768ed7038a2b9410e83f505520ca42cc802d1bfe256c0d5402d886a10cc5b484e9033a0074284812d0502211c0bc833b05c218944ed83fd07ca112c5a488c710920b6c3e4820f02da063c24c8a7f150a254442180890e1e058c14183bd05be00b2045c05d16ce2da40ce850909d200744fc804316ca1fc41a485fb06062ba427284e100ae09e42d58499091204444c58a7b043203fc107824301160fbc291856703b70bf414341ab9dae03140ca8e871dea03d40b7885101f21bcc1618f8f058e06040fc41898d9203a41db83b303563bd40c481da80bb2dac5b382e900ba26f2174cb6516ce2dac096804313f2015c1748433086a10a420e84d1108e0c345868ae5049e2da413c81d116062b640b5873d082a0122174cb6b029204b41a4847b08f2124c25681a50422113a0a4c489029100c636480e91e023c0c1db8ef5130a00c211cc65f0c6d0066010801904710a7e47a85d50da107b67768355053a0c6c14f41b1836205be76b816e812f025c0f640e59baa2da41bc80e485b30d2415f429d9d360a7414f84910df50a3674d897705190116116814106fa35bc02240619baa2da4115806105190a6e14d849d01e505be16c809d02dd065674d819485b33b5c4178b2102df3a6c0b742cf9f1e0602166c7fd13e90a3611584910529089611284910519070625a812d038103be0a080ee859308441f041db83ee013602683531d22076a0e0cb6b16520702049c00d01250b1e7c8835c85873e445a542b99eda151a159ce910831033e7cc80ce85633e642aa40f3884a03ca154c34501e50a7e44f8584853b10942c2429b884a1632022c04509290a561b2842a851b0d94771422594da3b8a0c5c541031501561128b68807f00fc5b54015802a0152099c23b02650a2653c81bd02650a1e302889c82a733cc0a94277812a3d9201cce9b007101860308468807300e40c54271815209c2137ccf31a0a01c2119c2330d6509ae3c882ad108d097e254812d082e11e212cc88705c1095677683550d91092e6798d050cca0c9a110c665044104d609a8acc825f3ddc1ca8f991e2e1afc097423d960227e457288f506a104d66178ad280c30084059806080b301640ad4053894e014c09a84010ef508de57382c684672dac43e86c4844b0a044b74223850a140202ec0ab015201720efc5ff036d07562ff85fb0d8905ae53388c2803f27fc16d4017802e007a02cc2e705b201620abcdbf1ade374c1938b6916ca0754191411394c2298c0ab816a803f2da400f85f5175a281204ac50f059203f404a811303bd08866798d0508ed0076256801c843b17ec3f889f4842f107c42a4191936e06445b585fb0e86152428e421193d62daa105cb690502065c322420996d60a0409b419b882e14c2089c1e70112066c08941539b7e2da46ea837902a5081e679866500e1054e0a9895a83d317ec0f441fb8cbe207a0f4c80b0cb1) (ReplayFast.packedGroup 6 0x2cc00c813c80632d9c01885fb00aa07a400389f9160604b457284c30f722d944fa806a8063001c02a8b67006201862fe89e503f627e4581812d15ca23ec0d3858906661974030802b16c901860c88b648063015401887910bfe0cc41ef830f03f627e45818b6715ca0184096822704d501865b2802b0cee273449c89c302260af2018c00713f201545818b67025a2b9401888fb0bfa27940d381fb10f616241518333024619741f7816b03222d92018c00700aa036c76b8cf30016057404480450122380453c81330cca34147b28dd313f20e545818b671dda3c5c5b283831b7e09bc23b83f505520ca40c58f7702d600c474389c90332280c2b9874b0b4610540f0404580fa17ec02a880b008a1abc0038739091e27e45818b67025a01840cd808582ea0f2c33a816b13a6277a03ecb67008a07740968209042e06b2022c00713f20154022808500fa2ca41728911121e019c5b2408580aa001c0308045029e0ff45b38b65032e07540968211066202141408257003a001c02a8b0302f202dc4c588c709de13fc06c82bd125624e441b893d0dfe0994173404596ce001c4fc8055160604b45728061008a07a45b2821d00d50116679800b1a0a2d9c33280451c0229e4099800715ca3b5c7b28281032e27e41ca8055025a3bb478b825703aa200c5b280c307063a1c137803104663dda035c02b029a0b6a030cae513f22c0c2fe88fb0542069c3b887770b12206a02ac061000e0154027cb2913f223ec57285ad009d01865b48b6700c204b4140825303ba085c423406196ca2da45b3806113f201542fe89b715ca19dc1e289f505b617345448c03057a165c49e814880c3001c4fc805511f62b942d680611652013a030cb6916ce04b4140825300c2077410b884680c33bb46798d85001602240408b6906f219945b38d051baa03bc59681331dae380449683f5055201542fe8007136e2754131812d032e08445b283c513ea19dc6b7817915ca27e41408e9b1eca09e4061819105b605cc7438f7712a211a425681950762021c77a85db141e2c3c1188060809f19f402740618a8a049a02acb67025a0154046805500fa00947bb8cf31b0a002c044808116d20de43328b671a0a37540778b2d02663a6c700892d160e3c5c6b78b65078a065c0ea89f915ca030c74386fb00c20954428812880ab2d9c5b48b65078a065c0ea8f1719e6002c044808106f219946828dd501de2cb40998281025a3b5c035801b1b7e088455180dd00aa2d9a06ecf7701ba1abc10b82e11132276c07e816904ca03ec18c40fd96d2065c14086af1132096c1f283db13b604b4572801d02f214c4443818f118e10fc21c84ff0fbe03fc1218787077503760038ae5072a27e47768f6501863a1c018406b9dae0e545b38b6916ca0f140cb81d5025a27e478b8cf30016022404083790cca34146ea80ef165a04cc1408eed1c020824129892d01520fd4154806b16ce04b45b4828104a602a40cb825704123c5c0058089010204cc06e81cf00aa05b47bb80f7027205542478b1280d7054c0ca8ef501ea214413480251eee16640358217063101ae77689f5072a01aa061c279018500965b3812d16d20a0412980a9032e095c104896f0952070c07e8867004a072c2858a71054e177a0d3c5ad10c506464fc8ae5029a0b6a0c7cb69032e26aa0c5ce01025a05e478b80071dda1acc3ab887d09260b8412983db05de0a1413e82351d0e0ec44ad86c90116062a02acb69003a0a040cb812d02f2143c07e86b300aa07f443e821f04b105be1548ef50d920ca44178b0f02dd062e428816f81f2058e1ca804c82930f7c42282d4824f049c06240b5952a167406780b50401045e41782690189013608b804c82730e547b280071dda3b5c3488e87006104a674d8947000e3bb47b283950062259c76b82c303da033419481f90b32033a083c9d70819039676b81951dea03d442885930116031654a859d019e07e405ac0cd072a0b0a018ce9b128e1bec1fa80f30652166406781f9019a0b0c4b3803110a10236138879101560022045ced7032a3bd40b7404d819e0b0c09c400989722152003cb6708fe2d94004819d16d2001c0d28b6b0fe20232015c27902d60592004c02b16ca001c4db85fd0cee27940fd8b6700122dac0a5812d009a27fc581875d11ca2a2433a404d800e00ac5b285fd13ca07ec5b3804c801316b42588009168d01364db85fd0cee070408a875c805700ac5b48b67000e2d941e28b6b0bfa2ca41c28190805b03e4161402b96d22d9c0038b65078a0a0409685fd0a1226dc33b89f50b9a00ac76b82fb13f21d7415e8a8314fe2a145448951108624f433a84ad105627841ba8959108a1fd417b83f301fe086c109402b81162d9c1058b690a12005c497800716ca35bc4db85fd0cee076400389b70bfa19dc5b483c513ea33cc11686651a0a05041be81a701ca0de46ea8dbf0d6a2cb411d824b154605dc09683951eca3bb44fc8ae50eba2a0c53f8a850d86053408a895102f23a1c74d83f51eee10cc21a84ad13ca1bec15481f71dea03d411885991b0a00ac0268a0f1c0215142ac800315fa1f644b3826305860e6416381270059013613c80070bfa19946828b6906f237541ca8f651dda33cc02681f71dea03d411885990316151457e896705860b1c0fc81811f1e1bcc0948e87108e)))) (q (q (ReplayFast.packedGroup 6 0x6c445857510ae2c04122804313f2067423f87f1043a1d743b985cd02ca2a2408586a7131216ac02884cb15c2075c21181da8037001c02b88571602091423f8b650ab227e45728007160217ec3f8821d0eba09e400d87730b9a2a2453f8a8302ca210c49b893d021a217c35b4063800e169446a402d800e27a42fd8b0b030e07ec10281e90b1217a40b588e5115e148200dc21d1689002e00585ff000e17ec2fc89e916d62d9c096802d04a60b740e88b690e0a2c2c2ee817f0a5e1aac354813a8017002c5b5801b16ce04b4018802c80372d9c0038b0110ae23d412289f900162dac0968b65059a10442e6801b0229002e003823d16ce002c5b2861f08521fac003894d0b56126457a89f90d4603443ad8a2505b6111451d893506c2043c0ad4027800e27a4031400b96ca002c003802713d2087403181650d46001c580872d0ee6043437b4063800e027404b4061806a2dac0148b6680bb09540224055856206040fc40458df63bb4022405392ee0c6c0fb404f946a289a01ac03516cd011602280990095013604f80a3045d012e7768ed70d9203a40dc87a080930e5416140459dae073437d80399dae1b240748145072500d639a887f16d201a411b40219ade07245b283f5157e24b401080b302421ad2018c41d10a900b600388f515d62c0409685c310ae09144fc8b6501762c541a887fd033e2da40ea86c500ba02ac054813f0eba173408a801b8ce62542005c6a315ea20f4148808f0b55001e003800b16d6006c02740258f0e1e1200dc01b00162dac40580070e721e1406d890116ca186c13940239d362c1c14e401b806a2204679822d00162dac5b3801b1b7e071c04081b51bfe29e411d8b6906f237540ae86b5125a05dc2ac86651a0a00d42fd835513f23c5c7768e9b160e07b40228b1f16ca1fc46c2822112b60a344bb825510a209a4018882f1dea0894572821d00461a640128ab108d9009601c8d6e80473c5c01a800b1bfe2da41bc8dd516d62d9c00d8dbf000e057435a892d19e608b40e3808114f23a6c5838b650442256c146825510a206d411d817703da09a44bb8d850cca34141aa83951dda00940118f77012a3d946b781050072033c11281f91dea00b4066403196ce002c5b58007006100b6417802c80473a1c78b8035001637fc5b483791baa2dac5b3801b1b7e001c0ae86b5125a08b40e3808114f23a6c583828d04aa21440da823b02ee07b413489770fe21e441ef85fb06aa3bb40628129105e123c15b85310886032c1658ef5108a008c112852307da283c32e807b083501160058b6b0bf601142628b64808b3c5c01a800b1bfe2da41bc8dd516d62d9c00d8dbf000e057435a892d19e608b40e3808114f23a6c5838b650442256c146825510a206d411d817703da09a44bb8d850cca34141aa83951dda00940228f77012a3d9408280cf0402033416180f9105e3bd411280391add0116003800b16d62d940128f17006a37fc5b483791baa2d9c00d8dbf02ba1ad44968cf3045a071c0408a791d362c1c110895b051a095442881b5047605dc0f6826912ee36143328d0506aa3bb405a882f1dea089401c8d6e806b002c5b58b67006a00145b240359dda08b40058b6b16ce006c6df81c7010206d46ff8a7904762da41bc8dd502ba1ad449681771dae08844ad82b306560aa400380350e8227e478b81951dea03d4428826916ca1b2c349821d072620bc018c0c50062058a01ac22d00162dac5b3801b1b7e071c04081b51bfe29e411d8b6906f237540ae86b5125a05dc76b83951e2e001c776822112b60acc19582a90aea065477a80f510a209a45b280251d0e022c072804d00633ddc13b80f8804b1fc40cc856b0ae60cbc0ad400b80162d9c2578025091e0b42012c0250016080a012c031000e2d9c012800b11020182018c0251c02002c5b384af025a33cc11686651a0a05041be80071dda3b5c0308b65070636fc0bc847d078206f4249807114f205dc01885ff04a60b84142827d05de0bb41d88e87025610c40e680530d9204ba018cd8519e619946828141045a0df47008007004a2d941c18dbf037a0f0453c800b16ce018403881771ade2b9476b8b03025a27e418d8eed006a074409b8053008a0f143b889f502ea00c401540459ba6055c1598abf05520624097403584f204b425787ab02220fbc32c8049003e2fcc456856d13ea145440087fb0de2041a018c44b057d00960128b6916ce002c14084af025a2754114826300961a1c00584010662018c1d0890d061212f2012ce0119e608b43328d0502820df40408a7916ce2da41bc82471baa002c76b8ae501de24b40bb8b65004a17f40184025800e27e4572827916d2065c10584af025a3bb401281d50f560f1408882150f7a3a1c21881cd0d9204ba018c9b70cee007c1e289f4801700c400586af000e015439c8b6713f22c0c40585fb006a2ca41728911121e019c5b24035891e04b401a80848017001c5b380550062002c022406b803207da022c48f13f22c0c09688fb034e097c30389e50b1207ec33a899d0665002e0188b67025a02345b38665006200d47bb8d051e2e33cc6c2800b02ba022402280911c0229e40998055025a001c7768ed7042e2d941c1826f10aa0d7c0bc83f502ae108425682a9032a211c77a82e104a603d41f2827d10a20ec408b40198042) (q (ReplayFast.packedGroup 6 0xb401589f90082000c5b585fb006e067400a8035005a00ac24484930a120d2425d83b5003a14ac00b898b02fa09fc13682190532032450240418912124c47c83490e8e12ec1da801d0a56262c13f826d043201dc05781f2806f156408e880b006d00560d98499006a27e40018b6b16ce005407b819301ce1034244849300820744405834916860c0a020c00316d6156401a802d005617ec2848349076a007423a898b13de29ec08e8037963e057a01ac02d005610cc21a84cf09bd00b65b38013806a00aa006c02b001a004c0508296800300b45b4873516d6010c3a0874312c623ec000803705fa047c4298820806f00b45b48b650bfa1cd45b58b29006a010c3a0874312c6279447d83cf06e226e44d789b5000a1b342c481bb0b4e01042ac83eb05460cb457b8037057900060168b690e6a2dac02187410e86258c59488fb06e226e41e785fd16ca123c000802d16d21cd45b580430e821d0c4b18b2911f60dc44dc83cf02d200cc179884307a500061bd8001055e0bf430d8a12808700b45b4873516d62ca41e8803593f22d94014802d16d21cd45b580050bfa0e6c5948035008613a457288fb033a11841a4801d02362c041e783e704ea34140228433086a131c1de8a5f0cf600bc2a6803302f20f74070858b037e126c04788f9108628c451582f90642017a022ceed16d21424014819d002e2d942308397125e35bc0e48dbf038e02046ff8a7916d6001474d8e87128e0de46ea80b90d6a24b437d822b01aa04cc0798d8515ba0e547b284eb0b563b5c022849903ee08c40888ef50f7a2c3c08280470c3e186c7bb85c912ce0764161811900aa283c0bd4047808e2d9201ac02d16d213a439a8b6b165217f45b28acb0e861d044b183e713ca0dc41e789af136a2dac002874115921d0c5b48509033a005c021855905fa186c50a85890b4e0104151832d057a188c42181f1041a0be2016cb65005a000c1628739006900b60e0804b110a067c01689a10f0900b60258b6b0382221401688fa80972c0c5b28739165204d4487891100cd00fe1a382aa807b2b940c6402f814a00ba015c00300a1009e12a804a803f280c2b587868037000c015801f04c221fc594802716ce27545b48b031b2e36645b2871f0e3a1d3c6158b23163a00f430c804d0dfe067c55480bf003605644a889e50eba17cc06b84b302be149201ec27b0dfd009e0968b66803f007c003885716ca2d9c096871d1602015c0038b0110ae2d945b386f90e3a009c1408b690bba27a414f402780562d9c096803f0162001c5808857007a116433981670b16009a02bc5cd02022a24247875c803f00ac0038b6713f204b46cb8479003e12a40ac8b0113122a6401e803f8fa602b4129403d96ca1c742e68d971b321c6438f86f9000e00ac4f483ef0d2a051c01e80f10602050c415403d800e2c0442b88f5069d00ae0158b66805b06940cf8197005a04d2018c3e702aa00cc24d402d96062da2015c031005a00ac1a6896c8057029c39a8b69000600ac4fc4031800e000c3f7402d800600b46cb88fb04c204b40538735091a22645b4803f02b227fc23c402d832e2da40cf88fb160604d2015cb03159a00fc13d401f952211e200dc1d1101606ba001cb670692000c39a8b6904c2029c0d28899050a09f4096896d07ce0b141ee801b078e0ed200dc1790055000e5b38057000e000c2ee8b01025a069442b89e912ba006c149870503be07ea00dc007160227e40a5816a8007000c5488b69025a1e245b2836d090610cc586801a800706945b481d5000e2c0442b84e900062d941e28ae500ae09144fa801e80072da4284800713d2215c140812d13f2000c0ff80c7018226240f285cd01fe09343504003869200b4001807f00f201d4039807b00a206940188b67007a1784241847912a227fc2198b65108e278c127821d093e01a2016c07b02f22d9a001c00316cd00ae5bc83e10a3d000e015807b00a2000c2148433086a211c03e8b69005a096c42488870825000e572802b00f601440d2800700b2010c4f480650006018c1e583cd00de0f94038406580a2069403d802b0422221c042802b00a2069403d8211110e01941ea83fd13160f84424851e810b09441eb83fd109101662e7848704220f8444383ff07aa01941eb402b810a2da40288b65000e2c2c03d8059034a27e447a8ae5010e10742148433086a211c4f181b7047e00ac2c38562805b01440d28429086610d4423802d04a1021e0d283b4810b138403d8051034a13ec26e8367086610d44238b6700fb0b7400d8b6480f701440968b6680b3014402c812d16cd01660288059086610d44238455000e264c19e83df1136267c4d4858310f22d9c43987b480b3014402c868716cd01660288b67000e27a40d289f900fa2584533807b000e1e244fc808503ca010c02c8051034a23fc4064059882a009c05e80590c5501ee2e68587010e01444d4806500f624cc383408788aa04242ff82e304ae2d9440189f4810b0bec028407d8f120bec4c4407b800e269c3da4071807a27c201fcb03058100a6014800a805f04c4017403596d62ca401f4029806a00a45b5405196d601445b38b650c3e1fc42fd8007160210a44fc84a908fe2cf402b8ae501a2044416d829310ae0d3a028c05116cd01a616d8ae480a32dac0168b6916ca006e572800700ae) (ReplayFast.packedGroup 5 0x16a00bc009000201b41bd802f03ba19ec1cd8a5f16ca1cd400a804b00aa01b40058001001205a40cf82fd002e06640b080ed0066092202ac055007901d63a08786809b0004004806d03ba19ec022403d8c3601b45728009000a15644fc801502d2015401e804d0342056c57b834d0fca1fcc4688699148e28cc525846d07ce0fec2fb828b02a101ce034815d078101c60348001001235bc05c802b1bfe1cd45b3401b80d60004004806904ce071c05c83c114f22cb46ff801b0e6a04940c1406f855a297c15d406d96d6002401c887e80d70de40004069801636fa033ce9b000b2d9c000800916ca1cd45b58004804f009c021406580ca2dac033890112062d9430d827280cf01945b5873916060122032c00100121cd45b3404f80723c5a012c04f00850006004802510fe00240008b66804b00945b240638712232a012cb6b16d2202c13986cd0d961ce4012402f805e002201cc06316cd009e01380990071018e0008008805f00bc1bd406185660a3400240419d3637fc0208d8515b901066df806b00810056001801480bf000c0b740258006009202cc0030479015e00180e280ab000c036405380060e42028c00306a1013600181f48097000c597404980061bfa023c00315a900260038008806b03e40c28049006900666df822b00320a52022cb290e8d0056572801480733bb412a803880770aa424e803a80873d9442882311eee3d941ca804280572da46ea80ea801300ac11e8b6b001204b45b3400996ca00242b6809b013200ac42d819f047a161c32f80450bfe260c3e78522808b00242c3802b047a216c0cf840b16cd00260228b65005608f45b588f516022b944fc8857008e02a4055824502ca002413c40478056216c47a804515ca011c2d285ad10e62d9a023c791034501164fc8b650d3e299c47c86750eae2622021c599010600d601a8003019d01060298194806b00d40fc402996ce00a4081403796ce00a46df83a2801701840054035819a000a016c22d01022d9c0e380291b7d00563a189031669004e001801310fe000c009800116cd004e11e8006801b185c0568b6a80072d9c0098003002a2da44058b67001a079c5b2400d802a2da41a48003023a2c7c59289f90bf600ac4058b67160625343a3800d03de11d405283bd16ca27bc3c4811502be296c595802d057a03fc42c8193108611bc0d4850a805b117c4fc840d12d600da001c00316d500565b38015006a16aa00acb67005605c4020800316d6005424c803515ca00b401589f90bf6064c223840d143e210c0b88037033a00ac284834909760c0c23a82a503a60e3c1074041805206745b28015006a))) (q (ReplayFast.packedGroup 4 0xa843c385f101a5006e0ad8049089a28c446e85710b0e018a00bc06d1016019200ac06900020024033806d00d6002c002804f00263d9400d8ed700521cd46ff8017005a29e40998dd5002a3a1c4a38d85004200ec1948d6f16ca341402c8add00e23bb402e86fb0082214402f8ef5036200d200dc005000201b4033800b009e002401c80151d0e1cd46ff8017005a29e44a38029026637546b78b651b0a004c0498d0500b22b7403881ed0df6006412a8043095201ba00bc06d1016019200ac00100120014572804f00da01a402c801d005200dc6c28eed033220fc00989f9066a1cd46ff8559002a2c7c60a80450b5600345b28d6f1a0a126424484931406007c2b5807301722b7400d839900ae01440ad81330056008c012844d0d921c7408c8060802b01b40098015003e2d9200acae500da27e40cc80530ad62d92009c009000201b41cd801716ca00bc5f0841f084212e4018867b02d2004c5b3819914be013417e8015007900be004800100da2b945b2801716ce27e401f837b009a05a400a802f03320bf40198046805f0004004801707362d9c0ee803f091e00c200bcb67005e005a019c06d13f2186c025856b142e00ca025c06d15ca15ac1ac846c806728cc369402f883e14c200bc00900022b94036837b02d2013400b89b300ea) (q (ReplayFast.packedGroup 2 0xc6c287351bfe005c0168a791d0e251c6ea80df0266004c0388add0df6006414d8026800f00e4004800f002212ea001cb6500da0664001856b05f9000e5b2883f002600544ff8335001200e40368005107e004c15e8a6303d62a1450181990e8e00342b5801f0036000c42d800715ca27e45158a2d0dfe) (ReplayFast.packedGroup 1 0xb671a0a0014034806b00da000400480670016013c6b7801500b20e6c003886716ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00020800000004000a000000004000800088024000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00020800000004000a000000004000800088024000020100040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00020800000004000a000000004000800088024000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 74, 77, 87, 91, 107, 122, 157, 159, 174, 207, 213, 229, 231, 234, 243] 0x804a00020800000004000a000000004000800088024000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
