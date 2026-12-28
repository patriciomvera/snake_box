import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d44e895)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11562326a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe3dc024e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15aeae292)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x120810)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13866927e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xff5f725e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1887092ac)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb8d6a236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13b846)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf0dda256)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x16f6d729e)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd7da8248)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x146685286)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10a60d418)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 48 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 38 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 18 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 54 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 11 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 42 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 25 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb0d5a2b2)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11e635270)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xe95cb252)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x164ec2298)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xd0d9a244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13f677282)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x131832)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11e80c)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x130e5a27a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf8dea25a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x17aeee2a4)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12681c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1468dc)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10fe18268)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xee1cc2b837) (leaf 0xba16c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 0 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 31 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 51 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 36 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 20 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 57 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 27 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3ac568ab)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13783e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe65c5388)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14b866)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x121892)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13b66f4dc)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1025fd260)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x2b5)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbdd742e6)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c651278)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf4de2258)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1518f2)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdbdb024a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x149e8c288)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x10d613266)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 15 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 39 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 23 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(start h 2 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 35 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 43 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 26 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb4d62234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xca13422843) (leaf 0x122e3e272)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xed5d3254)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1696cb29a)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xd45a1246)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x142e7e284)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10760740c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021c437831) (leaf 0xee15c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x11f80e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x134e6227c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xfc5f13e0)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x181efc2a8)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe0dba24c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1546a128e)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x111e1c436)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 32 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 52 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 41 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 24 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 59 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 46 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14227c4e89b)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11762726c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x128820)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15e6b5294)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xcad8e240)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a66d280)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1005f93f0)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x18bf102ae)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbbd702de)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xb212423809) (leaf 0x129e4c276)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x12c828)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1508f0)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd9dac248)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x148e8a288)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1338b6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfa1d439855) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 49 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 39 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 62 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 3 3 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 11 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 43 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb2d5e2ba)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x139842)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xeb5cf252)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x165ec4586)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xd259d338)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14167b284)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x105e04406)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10c16f) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xc357f2fc)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x133e6027c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xfb5ef25c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x17e6f52a6)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdfdb824c)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14785e)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x110e1a432)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x106a0b) (leaf 0xbe16c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 0 6 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 51 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 37 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 58 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 13 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b8b3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x10b13f) (leaf 0x11be3026e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xe7dc8250)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1626bd296)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xced96242)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1418d2)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1035ff260)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x2bd)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbfd782ee)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13d84a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12d8aa)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1776e75cc)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xdcdb224a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x14ce9228a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10e615266)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1722d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 30 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 50 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 23 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(start h 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 4 4 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 56 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 44 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xb6d66234)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x125643274)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xeedd63aa)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x16bed029c)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd5da4346)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x145683286)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10960b414)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc758723e)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13766727e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x12f8ae)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1857032aa)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe2dbe24e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1576a7290)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11462126a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 33 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 17 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 53 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 42 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 25 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 6 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 60 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 47 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc4f897)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13683c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xe45c124e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14a864)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc9d8c240)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x140850)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xffdf825e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15787e)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb9d6c236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x128e4a276)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf1ddc256)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1706d929e)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd8daa248)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x144858)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10ae0e41a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xf21d439855) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 34 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 54 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 25 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb1d5c2b6)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11f637270)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xea5cd252)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1656c3584)) (leaf 0x1f63b4758cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd1d9c244)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x142854)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x105603262)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10616f) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc2d7e23c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xda13425845) (leaf 0x13e8cc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12e8ac)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1538f6)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdf5b724c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15069928c)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x110619430)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 16 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 51 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 9 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 13 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 45 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63ac5d8ab)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11ae2e26e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe75c7250)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x161ebc296)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xcdd94242)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13be704de)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x102dfe260)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x2b9)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11d88a)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xb613425843) (leaf 0x12d653278)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xf5de4258)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x176ee65ca)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xdc5b124a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1458da)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10de14266)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21dc39857) (leaf 0xea1cc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 30 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 50 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 39 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 23 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(start h 4 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 19 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 56 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb5d64234)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a844)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee5d5254)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x14e86c)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd55a3246)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1438d6)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x108e0a264)) (leaf 0x1822e45b899)) (.fork (leaf 0xee1d439863) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xc658523e)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13f84e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xfcdf23e2)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1558fa)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12781e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1488e0)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x113e2026a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 17 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 10 5 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 6 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 60 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee39c5b8a7)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11862926c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe5dc4250)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x15eeb6294)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xcbd9031e)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13ae6e4da)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1308b0)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x18ff1862e)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbcd722e2)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13c848)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf3de0258)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1736df2a0)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12589a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x14968b288)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10ce12266)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1cc32855) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 49 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 7 7 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 39 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 63 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 3 5 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 55 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 43 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 26 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11a804)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x121e3c272)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x12a8a4)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1686c929a)) (leaf 0x1da3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x123816)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x14267d284)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x106e06262)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021c437869) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc4581300)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xda17426845) (leaf 0x13466127c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xfbdf025c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1548f8)) (leaf 0x2023fc7d8f7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe05b924c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x15369f28e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x11161b434)) (leaf 0x1822f45689d)) (.fork (leaf 0x1021e43a859) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 52 5 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 41 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 37 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 46 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b8c7)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x138840)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x129822)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14c868)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x122814)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e675282)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x103e00260)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x63e)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xc0d7a2f2)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12fe5827a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf7de825a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1528f4)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdd5b324a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x14d693524)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x134838)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1cc33857) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 40 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 23 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(finish h)⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 20 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 44 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0xb7d68236)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x126645274)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12b8a6)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x16ced229c)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x124818)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x145e84286)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x109e0c416)) (leaf 0x1722dc4c839)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc7d8830e)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x137e6827e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xfedf625e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15687c)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe35bf24e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1498e2)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x114e2226a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17e2bc4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 53 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 42 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 25 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3544e895)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x115623444)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe3dc037e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15b6af292)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x120890)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1386694d0)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xff5f73ec)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x188f0a2ac)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb956b236)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13b8c6)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf15db256)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x16fed829e)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd85a9248)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x146685508)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10ae0e264)) (leaf 0x1722d454839)) (.fork (leaf 0xf21d439865) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 48 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 18 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 54 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 42 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 25 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xb155b2b4)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xc611421803) (leaf 0x11ee36270)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xe9dcc252)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1656c3298)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd159b244)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb615429843) (leaf 0x13f6774ec)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1318b2)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x11e88c)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x13165b27a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xf95eb25a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x153876)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdedb624c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14fe9828c)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110619268)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xbe16c2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 31 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 51 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 9 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 40 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 36 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 20 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 45 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 27 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec578ab)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1378be)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe6dc6250)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1616bb296)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xcd593242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13be70280)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1025fd3f8)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x2b7)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11d80a)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12ce52278)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf55e3258)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x176ee62a2)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdbdb035e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x149e8c516)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x10d613424)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ea1d439835) (leaf 0x7a0ec1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 50 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 39 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 23 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(start h 3 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 35 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 19 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 56 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 43 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb5563234)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12363f272)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xeddd4254)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1696cb594)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xd4da2246)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x142e7e4fa)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1328b4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x11f88e)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x134e624c2)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xfcdf225c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x15587a)) (leaf 0x2023c470881)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe0dba372)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x148860)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1358ba)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1021f43685d) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 32 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 52 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 41 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da394568a5)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x117e2826c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1288a0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x15e6b5568)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xcb58f240)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13ae6e280)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x130830)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x18c7112ae)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbc5712e0)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12a64d276)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12c8a8)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x172ede2a0)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12581a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x148e8a512)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x10c611266)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1d439835) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 49 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 39 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 62 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 55 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 43 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb355f2bc)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1398c2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12a824)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14d86a)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xd2d9e33a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x141e7c284)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x106605262)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021c43786d) (leaf 0xea1541a815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xc3d802fe)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x133e604be)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfb5ef3dc)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x154878)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xdfdb836e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1478de)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11161b268)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021e43b839) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 9 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 41 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 37 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 13 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3946a8c5)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x10ca17) (leaf 0x11c63126e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xe7dc838e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1626bd578)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xcf597242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13de74282)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1035ff3fc)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x2bf)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc05792f0)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13d8ca)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf75e725a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x152874)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdcdb2362)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x14d69328a)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10e615428)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe1dc39837) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 30 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 50 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 40 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 23 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(start h 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 4 5 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 20 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 44 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11b806)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xae12423843) (leaf 0x125e44274)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12b826)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x16c6d129c)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd65a5348)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x145683504)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x109e0c264)) (leaf 0x1722dc54839)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc758730c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1376674cc)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xfe5f525e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x185703604)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe2dbe37a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x157ea8290)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x114621440)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021fc3783f) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 33 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 53 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 42 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 25 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 38 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 60 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 47 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c4f897)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1368bc)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe45c1380)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x15deb4294)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xca58d240)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1408d0)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xffdf83ee)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1578fe)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xba56d236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12964b276)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf25dd256)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x150870)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd95ab248)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1448d8)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x133836)) (leaf 0x1722d44c839)) (.fork (leaf 0xf21d439835) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 14 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 49 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 62 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 34 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 18 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 11 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xb255d2b8)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11fe38270)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xeadce252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x165ec4298)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xd1d9c336)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1428d4)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x105e04262)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10a16f) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc357f23c)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x13365f27c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xfadee25c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x17def42a6)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdf5b736c)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x150e9a28c)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x110e1a268)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 16 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 51 7 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 9 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 5 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 37 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 58 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 45 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a8b3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x10613f) (leaf 0x11b62f26e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe75c738c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x161ebc576)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xce595242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x141852)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x102dfe3fa)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x2bb)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbf57723a)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12de54278)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12d82a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1776e72a2)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xdc5b1360)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14c69128a)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10de14426)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe1dc39867) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 50 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 23 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(start h 5 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 4 3 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 56 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 44 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb6565234)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a8c4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee5d53a8)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14e8ec)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd5da4246)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x144e82286)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x10960b264)) (leaf 0x1822e45b839)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc6d8623e)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x136e6627e)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12f82e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x184f022aa)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe25bd24e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x156ea6290)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x113e2043e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 42 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 25 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 60 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 47 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc568ab)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x118e2a26c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe65c5250)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x15eeb656a)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x121812)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13b66f280)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x101dfc260)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x2b3)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xbd5732e4)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13c8c8)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf45e1258)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x105163) (leaf 0x173ee02a0)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdb5af24a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x14968b514)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x10ce12422)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xea1cc32835) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 49 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 39 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 23 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(start h 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 3 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 19 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(bitC h 48 0 2 (by decide)),(inc h 55 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 43 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 26 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb4561234)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12263d272)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xecdd2254)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x10aa13) (leaf 0x168eca29a)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x123896)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14267d4f8)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x107607262)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021c437851) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc4d82302)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1346614c0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfbdf03de)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1816fb2a8)) (leaf 0x2023fc7d8df)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe05b9370)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x153ea028e)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x111e1c268)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021e43a839) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 32 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 52 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 41 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 5 7 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 59 6 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 46 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8d3)) (leaf 0x19626c45883)) (.fork (.fork (leaf 0x10210418821) (leaf 0x1388c0)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1298a2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14c8e8)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x122894)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13ee76282)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x103e003fe)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc157b2f4)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13065927a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf85e925a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x17a6ed2a4)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdd5b3364)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14685c)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1348b8)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xee1cc33837) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 69 [65, 77, 101] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 40 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 23 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 20 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 57 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0xb8569236)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x126e46274)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf05d9256)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14f8ee)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x124898)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x145e84506)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x10a60d264)) (leaf 0x1822e45a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xc8589310)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x137e684ce)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xfedf63ea)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1568fc)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe35bf37c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x15a6ad292)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x114e22442)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x2022043f871) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 33 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 42 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 25 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 48 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35763618cb49ab7157c3be4d59867a1d446a84d578efe0f84035819e9aab1f642c54d5387c20eda6a8c61f0e361bf26a7c67d0cfe32c26a6c3b71a970adc15a8cae99331e0434a8c990d31352615382a3195d351e12b8d089a8b0aac1548cae9a870a2c1468cb29a832e345ce4cff99fe28ca69fccff146134f667f8a2e9a7733fc5164ce599ca255269ccce512a534de67289509a6b33944a74d3399ca2532671cce3128d34c667189449a5f338c4a14d2d99c62502695cce3127d335666a89289a5333544934d2799aa2492692ccd51245348e66a89209a4333dc48c4d1f99c2231a68ecce11189346e67088c29a3333844604d1799da2292673cce711293456673889299d333a44434cdd99d22212678c87719e233744344d1399e22192688c77901ad343e3bc80709a1b1de401e4d0b8c621c2a684c30f0605341e1588cae9a0b140c2b14d0389aa135c3c74d01948218cc5214cff945232f45154cfd825e1df25e1c273178609e267dc89d113e336623580610f01334e23f806f0efd335648e8cbb123d338e49d893d19bf143c3be80d50a221dfa66dc92b0f8624b266bc95701ee2562672c9491986252a67ac90b12121ef44704cf9815223d267bccf7120a23d46758cf719de33844828cf9116e231c46c8cf719c233b44828cf9120e23b447788e111aa231467a88b499d7232c3dd88cc99f323d445687af115d33de67b8cf919c2232467788bb19d622ac673889b19ca335c66d8cdf19c633546698b9b173220aa669ccd31071335666a884699c7338c4284cdf99be217a66dccdb10dd335e66b887e99cb33944464cf999c233bc6768ce719d2237446f88cd118e22dc45c88af114e22544438cf919ba3364433886910c6215c61c885499f321dc259887299ef33846778ced11e223cc4708cf311b2231c45c8cf5914a22743d4889e99e7238446587b5119933c66788853196e2152678ccd910ad338645e8cc1117d33be6768ceb115133b66768cef19c2337466c887910f621cc433886910c6215c61b885499df33a44444ced99ce225a675cceb19d233944454ceb99ce2262674c881197e220a673c88f19722242672ccd719c221f266bccdb19ae21b266dccdf19b6217266fcce319be213a671cce319ca2e645cb882899cb334c41b4ce399aa2112670ccd719ba21aa66bccdb19ae216a66dccdf19b6213266fccdf19c22e5c5ca882699c3334c41a4cdf99aa210a66eccd719b2216266bccdb19ae212a66dccdb19ba2e545c9882499bb334c4194cdb99aa210266cccd71092336466d8b91171e208266dccd3105d336666a883c99af335c66c8b931722208a66cccd31061335e41f8cd58ef220ea669c7751059334600487f90015333e00487f70015333600487f50015332e00487f30015332600487ed0015331e00487dd00153316002879f000d330e002879d000d3306002879b000d32fe0028799000d32f60008797000532ee0008795000532e60008793000532de0008791000532d63bd87770f1532ce3bc87750f1132c63bb877b0f0d32be3ba87790f0932b60058773001132ae3b7800a99531db40054ca78ed2002a652c7470015328e375800a99431ba40054c9f8c8a001a64ec643000d326e3208006993318fc0034c978c7a001a64ac63b000d324e31c8006992318dc0034c8f8c6a001a646c6170005322e30a80029913184c0014c878c22000a642c60f0005320e29280069903148c0034c7f8a42001a63ec51f000d31ee28e800698f3146c0034c778a32001a63ac517000d31ce28a800698e3144c0034c6f89d2000a636c4e7000531ae272800298d3122c0034c678912001a632c487000d318e242800698c3120c0034c5f8902001a62ec4590005316e22b800298b311540014c5788a6000a62ac4510005314e226800698a3112c0034c4f8892001a626c447000d312e22280069893110c0034c478882001a622c43f000d310e21e8006988310ec0034c3f883e000a61ec41d000530ee20d8002987310640014c37882e000a61ac007082a0012619c00708260012618c00708220012617c007081e0012616c007081a0012615c00708160012614c00308120002613c003080e0002612c003080a0002611c00308060002610c0030802000260fc00907fe002a60ec3fb0011306e1fc800898330fdc0044c1787e6002260ac3f10011304e1f7800898230fb40044c0f87d60022606c3b10011302e1d7800898130eb40044c0787560022602c3350011300e199800898030cc40044bff849600125fec24900092fee114800097f3089c0004bf7844a00025fac22300012fce10f800897e308740044bef81c600125f6c0e100092fae06f800497d303740024be781b600125f2c0b900012f8e05b800097c302d40004bdf816600025eec08500092f6e041800497b302040024bd780fe00125eac07d00092f4e03d800497a301e40024bcf80ee00125e6c05500012f2e0298000979301440004bc7809e00025e2c04b00092f0e02480049783011c0024bbf808a00125dec04300092eee02080049773009c0004bb7804a00025dac02300012ece0028021000d2ec6002801f000d2ebe002801d000d2eb6002801b000d2eae0028019000d2ea6000801700052e9e000801500052e96000801300052e8e000801100052e86000800f00052e7e000800d0005) (q (ReplayFast.packedGroup 6 0x3b2e66185269d9332e402b4ec7996e00a2762ccc301c93b0e66583b29d8304c43be4ebf997e013275eccbb09d53aee0d0877e9d73068c3bf4eb7998e0882737c1a50efd3ad6667876a99a333443b84ceb87721e0a673ccb908b53a9666883fc9a4f349c75289131212134c4854ea59d4a339c47a8ceb19ce23d47528eb51cde239c4678d191caa33ec68a8cdd1cd6344c43087a310c533ae47088e519d639ba75ac8cb011a2332759c157040e078a6eacac51baa2b1a758c09b012e32ba757c5e508d2129a756c77d018e04ec6bf4eab931615ac4c64ea9853e35bc1654d058efa159c6824d5b8efa356c7128569196939ae735887499cf339c47e4e5f9cbe2d82753ce5f16bd3a9667388fe99f733ec4504e559caa22c2751c1430af21df2750c25704b61cd274fc77f00da084472d4e9d8aba1df274dc09f02c2393a74cca85051e2a1a727ccb9054e393a74bc9dd0b62277a74acac50d8a2b1a749c9dd0b6e277a748c57702a632d46628cb29d1f284c6798a109d1b27ac4f689dd13be27443ed89c89d171b3c3c74e898b361dfa743c3010f660c22742c2790f4209d2741cd6107813a063a2873a9cff1e0414f830f059139f604e81e29cf704dc3be4e79853e0c1a73bc3070fc20c0273acdf70e6939ce36086bd0f1d35966b287829ce31dfc0d581a499e303d40f481e09a430e4c076837a99f314cc29b8cb099e7082c303877e99c307bc0ed4cef82ea05cc6574ced864e0ca467bc47d0979369e6d387829a3b1df42868dde9a3f03d40ed4cd58a8a151c6584ce3996e1082672c5410a7632c266dcbe517f232ba736ce6d19b633946718d291272335468f8d1d19ee33b46778ce11232242448d88cb19e633e4466890b0942227a67cc8a5117233e4466890b095a22ba67cc8c7116a231446d88ed19f2240268ecd1d11aa348467a88e89a3f348467a8d1f11da240c67b891a99b7335c4b14e6d92ea25cc7368cdb12c939b669489351a6234e4674ccd712c134a66948ce919ce240c7368d1f11dd33a648b8ce711fa23d448a890b0f7e2422673ce6d11d623a46798e6f9a362342736cd1b1a3a235a68dcd1b1cda39bc6738ce91cd633c2737ccfb114539b672a88b29cd721c421c88729cd328746638a1e9ccf29346628a4e9ccb296412d8a5a9cc72ba43738aea9cc32cd41c38b369cbf2d747058b5a9a2f2df46678b7e9cbb2e146688b869a3f347446d8d1f1caa33bc45b4d1d9a3a397467d8d169cbb395445a4e5b833e1dfa72cc77f0a1a17ec2d14e5793ba07144ef4e55915a334c4574e539212242c27184dd1969394653f8a8f15222a145438a790fca29d2727c05d00ad393665a8cc11965391e65e82551c8d392e33c878e9c931994336842f1c8632d4338878e9c8719bc7214e47846208aa722c4650b15374e18b830f1ba6129a721c675196939063a287389c7f0c547164e3d993e325c37e4e3b892210942104e398c3e1c0c64a8c9f0ccd38de66f8cd30b2e067a71ace091c67123c2488cb09c6335cc718862d1c5d38c66fb86649c5f35cc6584e2d8c9a0c0a629c77d0abe38946298cb49c571bfc40d87009c531a4c3c04e2782aa1e32712c77d1bbe31cc2af4e23853a0a546594e218efa18142838dde9c3f0e1c5e14e1d8efa18146ef8d8b0a0211c465a4e198efe0f9470c8deb8efe37ac70dc067196538663bf80cb1bd9385e5628ac71b761b4c3c04e1582a60432688c77f0346067c5f58d109a0f0ab46834e13834e1dfa708c3bb0f052ff616c8bfd05b9383e07a837f022138363be8c7118f21572705c3d30f0538262608c611c0f133465a4e05813a0c9c1824e03862a0c5c2544e018f56065a6ffc0ed1bfb030409d81149bf706b406081989bf3056c02b4df78c92192c6584df586d60db46594df386960d246574df18f021a6440d869a98c3130463084bc9bdf1a543c04ded835a06926f5c19f03462fac6f4c1af1965379e26f84e10f1d379638e87190e2e1c6c65a84d909b61e3a6f1cb1d0e3e2c7a6f0c6d10daa32d26efc55b0ef9377610680e903b936461f08d909bb727740de89de9bb31c8c390878e9baf2d8c1f38b649bab1b243638cb49ba7119c3c04dd19322269a6e7c9dd0366277a6e6c5291ae5372e3ff84c69b931a743c04dc78efa35fc3e38d6c9b8b13cc2754dc38a121c2a633cc5f18ce130a6e0cb4719962d226dfc503196936f63eb81da9b772b141738ac69b730a841dd4db795422ac26dacaf319922bd26d5cb671b5536ce15783009b630d0c1db4daf8fce0ef26d6c5a50efd363e6c78b709b57363c5b74da98e321c5c3c74d818c0a18043058d810efd369e1df87d5076d368e6d184c29b4b07743e981d89b471ff42624da18efa0d841ae81349b3f16ac2d24d9d8dce10dc6c54d9b891e116a6ccc4f71969365e1e88d9582ba0eea6c9c3d1077536460ae83c09b1f2dac6668b6c9b1b10dc6c44d8b897a202425f4d898c02124c25e4d878fd20c0a6c2c5350e75360e62d8cb09b0305b40ec4d7f82721df26bec16303b535ee2ad880f0ab935e64ee81b713bd357e6af87809aef094c1268cae9aeb07ac0b181de9ae71df4284855a9ae332ec278853309d535be17282e3196535b6099877c9ad719343324d6986720f026b3c3431acb0f7c1db4d6387c61d843bf4d5d8d7e35726b0c2b9057632ba6afcc990d32) (ReplayFast.packedGroup 6 0x1c0a7f7c1d90f96077a7f6cc8318ee3bda7f5c4c7100e13027f4c4cb08e6130a7f3c78302c63f961e88cea9fc7150c6704fb19f621dfa7f0cfc505b1374e18a84cb1ba53f7e77d83e10efd3f760478091195d3f6e31082390f013f663a0873c9faf0dfc01782729fab3aec3e28eb89fa7141477b4fd182da3e0a7e7c78307c2369a7e6c78307c2365a7e5c7831c1605747084fc98efe06b40638fa49f8f14f429c8cb09f8b334c03684bc9f8731842608c511f553f0610281e29f7f19943348c9118a53ef605e80cf1dad3e06158808f1f013eee05e80e71dad3ee63bf81af00ce3aea7dbc5311b893ed623384cb094d367e3bf85051b3d3ece27c8cb499371c0464d86fa9f6311c42d68faf9b5a20347794f8381263e0a7d6c3e10f053eae38d871d19693ea609f8fa7805a3c1a7d2c77f1cde1ec47094fa38a6a1d1439f4fa18402084c3c64f9f845e3b727cec2431db92f7e5f08bdf1df53e6e3c183d102d238426cbcd970f053e662fe877e9f2f05c40b78cae9f2b1e0c1e7816719d53e260158f889f27033476b4f91868e0d146574f8f8706030c7c6c10d0f92043a7c5c13b027e32ca7c4c237070609ca7c3c3411f0b0f341e04f83840a07bc07481e29f0301ac02d8df89d0314d47404f7f83ea02f40874f7d8936339a7bdc62b1dcd3de6644870a9eef322c3854f75959a2b3c6dd8ab9154a2aaa7b9caa915753dc65548ab69edf2a2454d4f6d94ce29da734ca6714f534ee69d8e689ed7278c4fa4f6993c627ea7b3cd2513993d964db89cc9ec726dc4e94d239a46269a66bccd713053d864b489829ebf335c4be4cfb92d225f2689ccdd1a2627da66ecd1519ba279268acd251a2a273a692cd2519f626e2692cd231a4a26a2691cd2b1a46264a695ccd71a5625fa66bcd3319ae25aa7aecba1173e32dc01b8d770051393614e86730cf60a547264e918ae2052c7484f5b843608627acc32f00e9397e197803e9a2f0fa41a74e6187d2036268dc3e900e534a66948d1a9cab34a447c8e551cc22442699cd291a66345c47d4dc19b82397a731ce631cbd3c8e6e08f229eaf398c7914f5596322ca27a9cb1b164d3d4658c8b269e9f2c0c5874f4d96062c327a5cadb1a013d265618ad29e8f2b045694f4595862b427a1cac115a13d065508ab29e7f2a8c5584f3d95022a4a79dca8315253ce65418a949e6f39945384cff940233fa79aca0319fd3cce4ed89ee9e6327644f74f2f93b627c2796c9af13853cae4d889c49cdb39b44cf4f299cda267268dc8f91a6534a66948d1b11a534a646788e69a832dd46a04d2796e63502698cb7516f134e65b98b789e4f3c9c4c34ce99e4e2612736cf271cda262269acd3512d93c9e7938ce91a7234c46938d29126d3c9e69a89709e4b34d44b74d4196ee35026c7cb691b1d397e5ac8e5e9e472d5c72f4ea796aa3a9a735cb531d4d37065998dc09cc72cc46e04d2d965e34b2697cb2d1a5d34065738d009ccf2b947334db595c636d47318aec9b6b36d457b4e65947e399269bca3d1a6d3a3e51d8e8e9cd328e47344cff941e33fa69fca0d1a7d34f65058d3c9a77282469d4d1393c233764e58d15936a33ee4d28d25931e348e4bd8d2b99ae259a699c90f1ca9335e7308cd71a6634ac497890d1a45335e66b895a9cc323dc68bc8cf11c534664318d189cbb218468c4d419a82397468b8b829cbb39745c54d419a82398468b8b809cc339745c44dc19b822d147308b3c9b8337045a74d2d9a5a2d0c7308b3a9a5b37045a64d2f9a5e2d047308b389a5f37045a54d019a02398c5784d019b6a2bea733ce671cc62bba733cdb515f139967328e671a02292a733ce6714ad39967328a629a6f34dc6978d01149134be7338a549a6f39945304e8f9d1e34dc6808a469a6f399c5294e8f9cca297a734ce691d1e34045224e8f9cce2942734ce6514b933fe67f8e691d1e286a734ce69144d34fe69f8d371d1e286269bce69144934f669e8d371d1e285a69bce69144534ee69d8d371d1e285269bce69144134d669a8d371a4e24cc6974d3599ae257a72ace551a6a34b469289309cab335c4ae4d199a32395467d8d1519ba344c7354e4b95c20c5c56f4e498b5216b42d785ab1c92189c65a842f0cd2390c7254e3b99f237dc65884331c7535363c183dd1a993c863c183e11a993c7e65d80fb019a02ea745cac5158e385c7454f1d9972016c02b4e79861e39e278dc6e7060d37ee18a8dd29c0306b40608e011bf53c6665b8e3a9c2b00b470a4dc5997637126f2ccb900d6015a6fcccb91bf137b63bf80c71bd9379e38b87191bce379278bccbb01f2033c05d4dcd9b9a1df278ac6e71b65366e65c8d9a9e27090c12287129e2333cc10a4d679ace1e0a787cbd9179e0b6a786c2e10f5a0b6a785c4a5100612aa784c1db0f9a077a783c1110f82044a782c3bd0f053c0e1df87829e0333040434eff8abe1df277ec3bd0f053bee1db87829df30efc3c14ef78b461dfa77ac59f0efd3bce2d0877e9de316743bf4eef998e1832776c5610ef93bae2b1877c9dd30b043c04ee7997a1862772cccb0e91333666687629dc733143234ccf999e0fd2770ccc109193b7e34b87809a1f334c6874edd997a08aa76dc6990f013b6665f844e999333243764ed7997602ea76ac2c30f013b4e16287809da30b243c04ecf99920cda766c2c70f01))) (q (q (ReplayFast.packedGroup 6 0xac46f25073992e1e0464e907320e1391e19d82ad0486391a8a3ce0b1c213d867928f60a28b33cc2fe81dca28736a46f385eb094d422e845877ea2830274183513f98161e3289ec7831be633aa89dc0a10605399e56c8e66a27310dc6ef5137870a333a89ac1ed03ca1e32899cf9120b544c63be85fb1f7d44be0508caea25b3eac27c86fca25713d475e51298efe08140668e12a24f413c65a51258cfa18bc88051218efa448482e512388c2366a890c62b20d9447e314902119693e1e19f8341195d3e167c28f87067e32ba88ec42319c5446e04f8ec8a23307a40ca4d71984e308c2be8d70a22f025404c8cae9e973d2c7a6511594ca29a2889d0ff22061e32888cd2b1a4637448208976a21f2f3c5e881949b6b2b24858d0b115ae36d27eacbb117561dfc6f480651fa944361678ab4a2173f543bf4bdb97b22f740ca4bd597aa2f6c0ca5109894e1fec25450498ad24122883c5350bce1784882c5890b0e32c275ac74f1d69440e542829b150d440630e8ee6a1ff2a1c14b8a84a1fb2a143f28a86a1f71e0c67587eb1df943e621b8668a1ef18c46b550f5822e1e9408a50f3861e1e02878c57f08f63fca877c0f101e632ba876c4fb0e8a1bea875cbff196543a60c88bd7032d439e3bf89c71d2e43964e889e6a1c734b4806d0af201937a60d68de8a1c30f441e04eed8efa140c74e88131dd93c163c183df02ba3c12746c9ed1d1a271c4e850df886a14b42128ce2a1bb33d48158cb4a147277485189dea1b705340a8878ca1b32b345918ad9162a399c86bd0af16113b4e3ef8ed2a1ab119c65a50d38bfa3a22868c5e508d2128a867c37f2189433637e880b0e05432e36a8fab219332fc863c2f119654316017810e9b0718bc7734c3f987e32346c150c394ea2a345328f6ca1831e0c0b68d52a17f262c4c6814b02a632ca703c4cb1c0d42f62608805098942ee21b84c0a173125425350b78186337601580f3021d34d66618cb4a09b1e048398ede9c972cfc7258afd15222a7c545904c9a3334644bc877d12ca410469a89811329403e59f8e4b15fa403a803cb3f200d398e59f8e629e97392c7a54d2f967e34ba6dace4b1b693c9668c8f249a77405469d4e8fa02a3a3a72ecd191cba33744fd4d37a02a34da79bd0151e6d33a668c8ce8a16b346469a4cd79cba346466b4f279a323c9a7b3cd191cba3d9a68acd191cba34527afce5d1a323d7a689cd191cba344a859ce5d1a3233744fa4d239a3239746914d2b9a3239746954d339a3239746994d299a3239746944d259a32397469289d29e5b3ca47964f2b9e523caa7abcb3f1ead370659f8dc09e472cfc7914d2d967e34b27a7cafd1e9d3d3657e8f4c9ccf392c7334d019c962b7468050b195fa2bfa857cafd160142b60688ed6a14317948504bc1821e2f0408a50ab81fe040465750a99b9e27aa853c7410e861e3a852cc2f085a3822851c5c70b8632d27e3ccb51f56189c3874f798b0e16243be85fb0a1a3de46588fc7187a3472850c6010a7e178284fca851c9a2a1a84ec4370cc9426e67986051d7142664ee81c313bd425e17582f30f19425612a8259195d36563c183e11b29424e0788ce0a123242c2698908a11f232c24a88cca11b08140f050879b1e39ac6d59086a1173bc440b8e88a113024c0f58f089cdb095c18a8d879b0e0c12794cd191e5239b482089769cdb33a47364d19925603144964e5d9cba00c468c508796f63502842ceab12c94046049901098b7316c62c84bc9bbb02246ee508399a611f416d504fa09e1c42840c247063e0b826b8ccb10a1635c261ccc39186e12f283fc4c3188612f283eccd908d23b3283dc801094941e626784d10f1d41de2658471098d41d63c0862108d237ba839c8031b9141c664e8c971dbd41be65a842f1c1141b63be843719ca3efa835c4cb08e2130a834c38f06f5419e23b8d9aa0cb0c7c80e50638c621c52830c0fd20bf08346d2505d886e199282dc2411db9416618c86db0f01415e2179052a0ab00ac763505388fa362a6bdcd7b0ef941463168cb0a09f32543854e87863e3a1a826ca9d201f2abc55e900ea09711f42d350498ace32d2823c61b1dcd395623b8ce499eb27742dd89de9a5334a467a8e54a08b096412a9024a08729a453c50419316050c4c6503f958a0bdc563503d8efa140c3888c811dd540ee5838b12a04340843be50399a72349a622c77d1a3a14346225037931615dc4c65035936626ea819c77d0efe140477b8c7f1dd540c66318cb4a05f030c0c8502d879e0f02815c9dd0b7a277a6f0cac51bc22b1a62fcc6518be3b6a814cef318ea3a22813c77d0efe14046d68c7f1d3940960af8161195d408e4c58571131940862868d1d188b3114775500f9e923dd47a58ad91e9a399c807501f99a60b6280cc5a92031407637384370cd13f4e3bf85ab1fa5406e65a8d5d0c4a1aea80cc5af0f1d405e55e8acc98a730bc6158c4718a5405651a8fdb146d404e04983150606096412a8ceea0230c44181500f9ea22c04803900d9612402e58a8b22a01318c433650079eae34b46c78e6b1a7236ac6934ddd83de3772802c5ad1969400e2d68ee0a003083c3c64fff84c209746774ffd860e1f8c1814ffb937627427fcc46319cd3fd63708ff49fef32f46584ff588fa10dc25e4ff388be339a7f8c09306220c1a63ec6fb18fa) (ReplayFast.packedGroup 6 0x42ce84792212165348e84792211a4534a68478d289ba348846e84d25a442423c6924f2da4423cb2794d2211e5226bc4e24d8f9bae363a6d5cdd71b5549e68cd8a9ca4ef48844d65275a44226aa939d19b153d49c68b7878d063a0c22880c62d2201446e0318059223549be0188553021d49b60f8813d0229496692c8278a4d7030c1e78354a4d311a42f292511892128a928c5e51d5e494478552678bfa381c932cdcb0985498e285870aa4c31b842198664a42f0dc490b4ef98f060f0c1ea8ef8a4bf1d6c3188712a4bb10c48bf525b86061ee41845259a0b2481a92bc327013a0c0292ac5030e3a478a802c5ab20093d760158f5ca4a711a42f284931c0e12ac75792518062493e82c8272a49b1d6c8ba51c580564712925c6e120b949261918db29907124c3708fe920dd31d663a8c830e1d3f5e18a8fd6a10f375c7919086a48f488484789b31a2a3da472e92459b9e271a921c0c121ea2fbc0cb5241818a1bf291fc9e913663d9291ec1071cf543161c38745218948ee21b8c611f7d48e6910908f1ebe41046e85237837e1e3291ac77d086e3bfa919cf691e4d48c666f8ddea45f0cac752522da1fa29d26ebcdd716c61d7c5b24dd79bae1dfa795d221135a3caa746c9d71d1948ae0e181c1196548a63bf922787ba1d7c8ba522582c63cba911c54301de1df2910c9a102ca268a90fc77f13922754854521d8f060f341528ceaa437024c18a8302a4331e0c15783e123d9485e3c181631e5d47b63c191ed1df548561a0833f225d484e13e8278a4230a7c7e6520fa1ae2c52906c03104e5482e38d8702a4133dac69d52078062128a902c71b2199480e16f87b105c143964d98dcf13764392900c207013a3fba8ffc3cf032d47f6193808b060947ee15e83009d3f0f8474f4d2ba11e23d48488d2aa3f337a47094d33a11e34ca8fbc9bd13a246ba6dcc3e11b7147d68a78a7ca3e7022c18351f187c20a846cb51ef995e01ac16c51ed8fde38428f5c5810b0632c2699d0911a6547a623e86baa3cf3e4478b51e58a8a3af28f1c70f103a1c428f0c0c501861bea5ddc4f71c55347e0f481631a3d2efe5df8bbb04e9477e25484a7221200c40fc810ea2df0c348b74d3585e21b4469a4e23950a388c54351dd9e4e279c4fc51db950a45268a48a86a3b3058c8ab51d797c6396a8eacc811d39463e141828104e9456673491589a7f081c69ec15703c12f667748bd91da13c9e7938d3c99ff3c9c79989d719fe27ac79b89fd1e7a34fc6db914f1e8629f47a58a8f1ea22a7c8c790069a773c9c69d51d39e4e34fa79acf271e6947467938cfea39f13e47034d359a6a32ca8e6c53f0c023bfa8e5c23b1db92fa65f48be7022947260518302a38f0a941878e2ca38b026c01a8ec6a387027424a8ff4a3830f141e49192a01b1dfc302850d08e2422a5e6cbc9179a0b625e9c2e117a60b628bdc1e922f53cfe5348a7f1ca23ce454f8f3f155a3d0c55e8f4b159a3d44733900d200d46fe06181e9204a01740c851bd892617942f04c279852309c3be843722fd46ee0b482b700d23c7281ac9eb1d1a3a5c81a51b987c2142c3bf51b7879e0f741578163078146d63bf85fb220a32c42838daca3671df421b86011c4946c6542867b150d46be6e789e69feb18147fa4ccf8796333a86ad0d50f0146b62128cb097d71dfc1038eb917d6396a6afc4790979435686a8d5ea35710c48b3504d8f021afc82651a99f5618a438951a7836206ac3c651a599be3aea8d1c50b1d7946861b7873aa2c7458c3fd8fb4a33f01b419182d89deb1dfc3aa85af1de93c9e50381f914093d3e7a78f27233a2602793cf27133146764c5898d12f21f444bb519b95320acc54b51998e3a1e047d584671abd3e6667981e31b4a055c7cc51978f0635147f25195893612746585193828204f43c64f0188c2339a887c25b06052f566598de900be2f545ed910f1e01464639e88110e69463e5568b23157a2c545668e6721ad463614f831f22d1462e4b28f61132a265c820897719f546263be8cf3086e3bfa6decdbd03b9461e18b8edaa2d3093c8b451858eb233428c1c1e9204a076a8c0c75f07ba1c2a8bfc77d19ca377a8bec77d086e459a8bdc1571f8145e62fe8493098545de824852f0ac945b62c9916ca2eb143438551738062338a8b6c5050b2245b28b8c5f7099e131a826c61f20993c666128f18a1bf37dc86f516f86261e328b6ce07098d45ae0f5809303b545a61878308a2cf1df43028d1ca2cb024c736516388ce132c25450538dc2414a8b0c1970f5606628afcbe1225d418604e90609e3333e478c4dff83d237fa8aec9dd0382277a8adc7811d9a1eac768515995163a64861515783b61edc0f04f2f8f060f3c87d4f339e663cbc4ee89df13aa27243ed89c6a2ab37cc77d4f039f0e0f34781515383d639960b181e29d1f2e8c5d48d07047e0c7c16c50af91ea423c6944fe187c23f82680cd01215d3d366808f4c9a7b34f47474ce999d226627a7cf27133542be8578f4ea02b42bc5854d379a6e40547328a72a2a334dc537514f9a6e29b2897c09f225d45366dd87811bc215d42b98e8aa25b30b48965133974e44ca850c4932141429661690a4a03b0c7c80e4fe38a7e3f8a7efc7830b0a15ec7ef514b8b06118c7be4fbd81ce3ef26b8cc291ae145263398e230cf634d2838c16b013e)) (q (ReplayFast.packedGroup 6 0xdc46d38c190f060dd41ea91d50f06058c04e83710f0633ac1e58e0b253a441c7e7877f1b4e0d9c3af83d51f460dc470592171c1a12541b7837306ea1ca46348e070126173c9458f0b08ce38ec2138f209f4717f490b836707261d7c706838918323b6c24a837106de0dcc1ba873f1f4617846ff85e3227e49b47d480c5017a35448978edd047618cc7898cb325021c646608e43214e1b9483751d582c633ac93f83cb23a9380e6178c331c75375e835906e980b30bc837510786e2485c24a8fcf0efe17f46d383670ebe38343c183d507120dbc1b983750e5e1cac325864903aa441c6758c051c160f2c0188c691bae381c05e912f1dba18cc168926306121184701529d86e2369c3c183d5071230641ba929d06e63f5c24a8edb0f060dc46d383671f9e1dfc3af85350e66359c1ea809f0142058c2e6913d0796382c90b8e0d0e5a0e241b7837306ea31a4703928b0d1a47846eb529d82c633ac93f83cb23ab0dbc1b9913ea1932b14563903f21923782706cc2d186238ea6b3cee719aa4a3e230906698d3187c9054ee78c3a18b4773525da4aa435682690d4a20318746f7527d992a4a028b6c5710aee32d262bcc5718da309a76dc16506e23b6c70590faa53318046414edb8f0605941b88edb057a317494c916d24fa45b43be853f06e21e0c76d82bd2532059477d8fcf0efe1d7c40c91752202347293ec77d06e21e0c15e8efb06e633c46798fcf0efe1d7c8ba850d24fa322c92e5229886232c2880c62d220145b61b887831db60af494c81651df631748b6837306e212543c18edb057a4a640b28efb06de48a40b283710f060af477d8c5d08ce3f3c3bf875f0b0e38ec6fb842f18d148a67e780930b961dfc3af928b099a48a28b6c09d02ca12541b8837319e20814093877f1f761d7c8978cbd1dba18cc789918124c61c6c219916ca453132c71d4f21806230125dacc331862381c26387ff20d531a6617858718ba059424a911d197a3ddc66f916d1f763ac294cc1651df60f743c14edb8f060abc76d506993ba48ac4ef4edb9db6315483492990efa0dc40b28efb1f9e1dfc8be875f22ea18b46724f1fa09a495486a8c259c0e42942169061900e131a94cc78302ca0dc41579298a20310d4882506986e2059476d846718aa1e0c24a836f06e60dd483482af1df644046789061040a049c3bf8fbb0ebe44bc71d8edd185e10bc319916d230144060b28efb1f9e1dfc2c3875f1bee38ec8808c25219d44068809104a19f10ac88eccd5223a32c271dcfab0e261c4431385051969315e370877d086e12f462b91219bee448294cc78307ba3bea94dc75f0e213b6e04e80930f06059424a837106de0dcc1ba81e91db6416413c8ccf25364a641ba837306e2059476d836f03d21e0c82c8ccf014238ec1c88edb06de0dcc82c8279181607a43c18ccf04e602840498165092a0dc40e985cb219e4a2c05e810709a6358467583c702fe3adc89f4e3b99e249fc0938fbb1ac238ec87d52998efa4a642eb85d10b964a2c2658f1f055e0c2294cccf1055e3074679827918161e0c0b28ceb06120f1c373913f214a07f421b8d9d0efe41dc2c985951f561c4276bc0bd1dad3c7e3be86e704fa10dc6ce8d731e3d4a6e3c1929b017a3b5c1b282af1b4d3b6e1b881651fca02840498783092a0dbc1b9837519323b6c94c8c690efa2ed405e912f1ac23bec76e86331e4248a25dacfe50f062ed438e8503251e1c443bf875f250f0abc6d34c69a42e0284049878302ca0dc41b7837306ea31a42e58cf124fe049c7dd8d6121f60f1c1e59286a533485c1b881651fca32640508093092a0dcc1c7929919e233cc94d80bd071e1df421b837106de0dd46b38bb50efe389470685010e5a4754715529b81421e0c8978d611df60d8c76e52998bae172c8d98e07094d4a5e3ad8d0aa52b313c2548c4118963bfa5ddc5030e1d313e6218c4f1dfd359e3c18d67215a3582634c4952516128c63480311892301465a8fab0aa62eea949c5050e214a468cc8712980b09cc7838313027a301271dc3c7250d30163c1827305f633ac77d83c71832301278fcc571bee3efa5dad1df1932381a7f2c783054a3f92867c3731fae1e0c0b28495242e0dc41b783750712433c1b7837106e60dd43c181650bce043c08a926d176a046476b8d6119d60f1c1e59286a19f4a2c26684cb1f56433c82c8ccf04e62ed478f877f0b12161c87d82af078e375c866861d1c75433e86784a30aa64a4278fc3711e3e3c82948c5511c554a3e3c182af1f9d4a3614f8d46a5173c2c018924ea2431df421b86e118c24482927d24f094d4a2665e912ea427484c184527d9976142493e912ea50f0e241c89270a50b079c0fe81e0a4c7498c658528388ee367a940c66b0ffe19b293fc1e703fe078293ec70b0c663b7293dc57f20cd44463398cb4a11f00ac763827f04e93c4e319870f101a3c4a79fc43522e539ae7358daaa4bb4974658513fa40e45bc13c52079816481a602c27304ea301489f5207a2de1e346008308a19f043c86792069baf0e449369270a337466c6eb8f3ea4434884847911099ff466c6eb8cfe9c97466c6eb8e4aa01f375c80750079bae401a7b7d19b1edd397684792211cb93d068cd8f409b6f466c6db4cd7a11e335a7b3d08f24423d9a68ad08f244234527afd08f1ebd344e84792211a25) (ReplayFast.packedGroup 6 0x2b1c81f8d349c4b1df43bf853f22f9417e191809d1ced4c260f4930901d2417c0ab8e24a0bf4c243c18965216a3d3c795927711c234cc8c5927513823ccc4f991d10efe271c4ea903513fa474c69b80e920be424447a9221137a48fc4fc8f2722a229945348a7f1e7239449398f41208207a456a8b2b02c60784784811d025a028404f8979260634ec7349307260a030c5828de316222ad487e8b511c954c1e8619279260d389610281e0976b11c45da500f9a5e3a9c6d54d3f8cc6131a984d3091a7e259485a8f4f1e5649dc4708d33231649d44e08f3313e647449118157240245f490f89fd23a634dc4e4909111ea4a748fb89f91e4e45443be897715aa403a816c3e120593dbe7b691db1edd38be7178e2518be118494a92b8a6031bcc388500f82ae48046e789f316222cac5a89219160a378c5328a6914fe3ce4807828121fa0a0c9804fad9bbe362c7d68e36a62329ac53c4d358daa34d26dfc4670daa37c269fcd3f0f0538be3be8ce51c5d300e14f8308a61b19243be8df70a1245fa918d2311d75403e53a8a7d156a25945328a691ca229e49398f41201e392c93c8a85150e430c14a86731e224c32980cf3b156a259453292e5061e29a45528a7f233636dc7258e69158a2b1c8ea8d3b0da23c449804fe1951649e45554cff980e303408a530f9d1e44ba69fc8e11a66462c93a81e9261234fc47a9091253a26f44bb930f0ef9317e2658c5f098d4c3e0f48d3f07c20abc6de809f02ae02848168de3160a42440f081fd183a23d46e789f315aa2c445958b511b2a3f3497583cb154a444c987831f14ea299467f530f96562c4456a8dcf02ae07a469f88f521220abc6de809f07c202848168b051bc62d447e68aa503c207f46ca83cb183a4bac889930f13e60a0c53a8a6519fd4c3e67983091b2a0f2c0ab92eb22263f345528b5107c23f2c6f18b0503d236f424a909111ea373c4f98b1116564c3c21b83e1050a0b8416c8fe11806334c32f878d098e301c60684cb099a04547d580c50e1e35446df530f94ea299467f530da60234ea985c2850cb63f82984c7832612488c8be877ea613058c98481e923b207840ed8cf3092a028404f877d0efe14348be84371d3a1dfc21b90770a1a3b9c6728477098e45c46c592dd09a2133437292e31f8e30d495453098f061dfc0f481632612076c911917ca61319243be850d092a0274302917d086e339483b8477097a131c32b84cd1f561c3a983cb11156a2d4496e8b051bc6403a97bcc1d25ed2fc660e8c0d17e245ba982c1e901d243d2981c9c70efe238447a92ef212242cc7b58e9713654c069778f6a9e23262c4c690bf198245b28abd15703c243d45f88f10a5ff42dc7c34cff92ca42d47a792771a66462c93a89c11d1a27f48e9914f14fa3cac79991d11e6e3cf46db8ab519fe392c81f91d514f242fc5348d2523b94bf60358caea5f726f491f52f9a1b2401a97bcc0d17e20e847888f5b9eb60ea285bc1e9216d40ce819877ca47f271c87389d1247d386e17082dd047a386a97ac9f91e4d4bce6e889bd13a14bc6016828d04e92fae0368beaa5df238447a90911ecd421e7338f5121ae2c545918d2d210d4bb60318ec89dbb08fc76e52eb87aa0f1c70852e9901a1d649714ccf83ee333a973d12f03c54b9613c87a504ed40b67c3902ca5c71d0c8538da90eaa1c42970cd131a75449e81e9126a0173d4486b900b200d37263788dc8a5bf0d047c39095238939f60f481631cf94a6e8f686f52535417e04e905ea3b307a48ec52dd8f063e1c79752db963a1c7c58f52d983e6044296bc50b22554b568ca8cb10866338a969c4ed09fe4792968c2af062a024c18552cf83f60c6c66752cd9962452e23c914a9abf1df489084370dc2357a965cf6d1edd447e3ad877d223e45d2964c16322d54b1e2be857f19614b1618a8272a587187c38252c19bee498295fcdf71dcd4af689e87e9242d37ae7e48dea9b9b1df421b8dcca0cb4194648905ca577109c2668f0aa08f188c82352b9993232d295bc6e7254738349514d5b8a0e3af2682cd050efa32d42168d5aa56b027492450df9842437a959c8f52122344a958cc971c51354e1578d52a55f07fc0f281e0a55b381c7854f018b123c02955c80d1c054aa665a8fab18f238aa953c28d1d7d4a764bb929d0ef94a96373877d19ca10dc3028d9d1c4211c46fb906ca547380c6eb52a19892129a94fc72b1c713c8682e8c911c113b6e3c18edb1a3e124c76d87831e42347a89ed05906053f5e29d85072255390e3c183dd1f3a3c4e6778efa9e431e0c1578f20a49b18c49264f0188f63c02790cf2102c61e0a790cf210efe0dc477d8edb0f060dcc1ee875f1c1a380c18085fd227d39f61068e7ca27f1b9c1918dd69bff09ac7834f2186e23bec1f08782a53b3d7c94e5217a0b20c127bdc61d1ef53b6e76d82af0f053e8e23084791ef9366e23c867f1b35441e37286df1b5140c605090249cb340fc65991d5958a0bc45634edb9db60dc41b7837306ea1e0c6d3836723aa1df472c91d50efa0dc46d383671db614fc7e7877f0ebe14343028c452065396604f80a103d2058c6788cf31f9e1dfc3af91750a1a18cc82787111dee3a2476e871d18c632bc65a80bd204210b42978e9d0aee0452819d0331cb2413c8188e88a53b3744842922099a31b8c66851d58712)))) (q (q (ReplayFast.packedGroup 6 0x336c70851b9954a4cbc79391b90efe096c73e911ca37339f48dc4cc79c4a03a43bf8a6512ca42d47a78f2b24ee2384699918b24ea270479989c713aa40d479a8f3716a24c9453a8de3160a0abc712904115aa2c445958d3f23a6453c53e8f39198e306c60c8db3061241641878aa51b6e4cbc793932d018a030468992f913ba30b4282871d0e1e38ac319838705b22f4c1708fa9264234d46e88df1137a48fc234930aa65b2cac5888b051bc62d4453288e11a7e474c8a78e7d12ca2384699918b24ea1dfc4e38a7d11ea424491089bd247e4cb49824cc794ca259485a8f4f1e5649dc4708d33231649d44e08f330efe271c4ea90351e6a3cdc7128d3f23a6453c9928a7514fa3ce45a88de3160a2b545888ab51656331c8818c07181a302c5478fa925ca49cc1878f41154a4c1455680c1157a39649944cc794ca23847128d3f23a6453c984877f0926259485a8f4f1e5649dc699918b24ea270479989c713aa40d479a8f3716a24c9453a8de3160a0abc56a8b111656331c9848b51264a29d45828e2515aa2cac7ac830f154a0c341898a6512ca42d47a78f2b24ee2384699918b24ea2704799877f138e275481a8f351e6e378c58883d50ebe464c7018e0d1ca64c7c8e9914f14fa3ce46db92f901824c127acc2af11c229d41d183a7074a3d6468b8eb702c64baa75bc77f055e369c1878aa5061a0c4c5328965216a3d3c79592771a66462c93a89c11e66271c4ea90351e6a3cdc5a88de3160a2b545888b2b232645bc98e81f1018a030405e834d174e32f45fb8d131d6e1b9c19182f909264514848931f23a6453c53e8f391b6e4be470685050e3a1d643aa8e2b0e1e0e1c3a18741022241e401891790982165423b86591ace468c96a4eb7855e36cc16c8bd31a1e080c75b4cc7a4b60c2497288f50dce0c7484885fd244241ac4de923f25461d7c6638aa522923c9c0f481631c220f2c99390f525d6464a8dccb51138e1dfc4708d33231649d44b288f5212248844de923f265a058c98293271c2144763af8e0d1c063b9c24985fd1c0e375c3ff9077098e32d423b911d257e161c8dc8ebd26021ce2997ca7d1e7236dc5328ab514d2466c53c8ac5158e392c36a914915094cb65328965216a3d3c795927711c234cc8c5927513823ccc4ea90351e6a3cdc79c8db720822ad409f8121027625e497c8e5925de33d4995d23323354ca67a48acd1e96399c80553279a2606344ee930b93663d947b4514994fa3ce46db8a65156a29a48cd8a79207e45247254cc787a2058c7084d3fa1224c7a75bc0a71d6d344e0bb817f1c214be655a909f21922a3c7a192731e962ab47a88abd25f14c7e699918b24ea1dfc4b290b51e9e49dc4e089c713aa40d44ff92fb1cfa23d49105325855e3894984831f071a0e6c1428283231a36cc184849520b20c4c186932502ba0f848d3919f24060b64669931f22de464c7d081f11d6e134c68981231f4a17f469f91789a2746345528a6512ca42d47a78f2b24ee2384699918b24ea27047998e2520820abc142932507c2467c6958dd1137a3a3479a8f3721fa373c141831f1b661254984830920b20c4c1cd830d02ba0e348d39203263e464c8b781f11f423adc2698eaf13663d8c4f389ff23a6453c79d8db711ea2f4c1408ad51a26331c157831f20ce17f495f87350cba4c2a689c9c921220e3418683130736469c6e790591bc62c14532904111c22c4455a8965165645bc8c98fa1263a07c475b8e711bda031426981291d5e25e44d992471a263c9c69d8a691cd23944545927324f22ab45558abd15723d247ba8f4b1cce3d4486b8b15164634b46e08d8f207236ac7538d2f16422c4c58390b115922b1c72c90cb26464bc298fc3c705ea37c466c846903261f040ca5323870e38aa992ce2501d20abc8c693090efe0a1418f8e25050636cc184932505c24c8c5e9828107360e346638285063e0abc9848e25050636cc184918d264a2f341708bd30efe4164140839b071a4c7c1c392f104ea00ac99380c5018202f46598caf05e232f46f88461257e1cd43258df7220a468a993d31d05de32cc0f48dfca647058c9754cc78ece20543b2905922de4c7466380c501824c8c1c3872525e209d47738cb300620bc46f884610bb2468c96a53238e7238ac329865b1b52379c991532191c202ac695532581d21dfc3af838d07360f548b78cc7092a4c943b28e7d26414c96663877f0ebe4c7c3a18e7d26414c8e8658cc8a643383470185fd1bae197c8838712a63f1dfc39e873b0c92192c95f9105251d3e3e0f48f8ea63b0c34189916f232607c487a531ba25e4c6605e9304a62f37444de53158232396a989ccd3221548d68858bfd1bd13eb68b792e4a0cf11842c490669c5f23d48488d24a57f151495f8cd49c4b1e0c71293091c5e057490c82af1b2a0f848a3877d0a7e17542ef917d1f5a07a41f0815d0efa14fc0eb809d03a648d421b8ddf19be38dc7dc8fa5098e05fc2658e9121e93eb673b86e7063e0c8c8d9843718c238247df87251c7138be71293090efa14fc39a864b0c920abc249815d07c21df429f8ea11f9638bc37383230c0246cc21b930d1f5a382423081d30c3e471c89e8dee9c5f0abc3be853f1cee0c24300809d20b20c3c21b8e2e9d173a2c8cd52b98c0244e262fcdd11ec93de67bc87349c4b38949845307958a) (q (ReplayFast.packedGroup 6 0x4b247ad87c7055e397c73b4d3585ee34d26e5cdd71c0e372a7e0d2c91f823d6a667c313199d3f06157825b072e1f1c1c581e902c603a472f81e31b0e07fc975916e9cbf058c157809f01423e447dd8d1a9eb74b247ad877d0a7e1cd472f8fc09beb0ce46fa4e5f8efa058c29f83dd03a2397c373831f0646192421b92a51b1a18049358dde9cbf075c12d8db2a4d738dc3bf4df59bea49aa8ffc0c323fd3f069648fc1055e0f746d34fc1977e3d6c3be853f0e6a096c7e086490efa4b241ac82af07ba467c21b8345068e44bc72f8e4e9f834b247ad877d0a7e1cd43bf8649055e0d141a3825b225e3f0473b92492549397e73b8c1b211d343e01792c4a54b4a3c9524fc1855e0c7c1a28347225e39da5dfc783177e488c1c3873a977f0e1c7ad8e2502c63d6c1c3864921d632e412d82af25922efc32483870e7614fc66a877d19723e449478fc10efd2efe7ce8bbf0efe42b46578fc11a1d343675d831d234d343e3be853f1a1d2efe1c3928f21d7335439d4fc183d202847e04bc5978a43aa763c99524e9331e6638272a34b060c75d4f5b9eb646943c1508f81420964847802b1d8e09d45df8d0d1816397c1d3839ea34b055c96483e5055e48046de922301e603a40788d0f0efa10dc39a8ea10c92393c1e08d1b1f3a3fbc73b90ef19e60c7c65c806b1bca45fc95281832349393e157815707ca07a41ac835b068a3e448ab8fb9225e01ac6f28e4f1aae44f416d8ebb19b246240d6817d1be238548634dbd855e055c0f48dbd013e02847c890ad1a353d6e3c1877f25920abc78b922301e603a407887350c92096c8ab8d1b1f3a492473b8caf063e32e49525157855e0d147c8912f197249245e6ce77063e4a9278bc2af02c61dfc0f481e103b6307404f80a11f223c5c0b181e903c230741cc828717993c5e68d80bd1e2e33fc8ab8f5b073d346e04f912f259f42547ce51ef9a0e47ba687c3870e754c0e9818d3a979b058c1ee824703d20abc12781e123b20b645e981db033a2f340508d0f259e346c05e821722ad42b605e90aca46b3a444c651bba25e076a7eac06703514b3e6a59133195d4b269648782a64b2a2c93c4cc784f609c2964d2c9198e07d40179325198e096c18a80931b0d4c967128387264a205415792c5062a09541388c0b259e3f54092812301ce42547ee816900b63c748dd8d57060e029466984930bfa1b9c5f94fd581e23e025f9c4d309854b3e12a8315055e4b3c01781f51e0e3dfc84a8fdd02d2016c18380a525d6306c18e8bf30f194c967128387005e1cd49119324a48f1c6438b8601086e13046308d039a063eaa833c25b070e4b12992cf7f257e32e484a92c4a23b0a448d3530999f6374292dc16702d232ba743c2af1d0d4b2666392c9244603a407980f11a963e068be921b212a3e043bf52c9a592331a7cad0c9233530265628ac71cb20bd417690daa5bf01a416c528f8b124a3a712c739102a1cf2663c783198e0f3c1578d951c493e3e1918eb11ced389671280e9198e0e0c06182af1c4a3e3c1918e77012e4b7c9358c091b4e3be47ca8c19263a425492d4f8f9c4a331c1578f8f261244743bf4f8f879e369c70881691f0e00ac7c7511d8ebe17f4249911d254619243258657220a4a3c9314cc79c4a03a466383e1055e3f2c0ae932514ea2c14712930915aa23848339247055e3f346635247954a491c19182111d3e01b48cf8fd51bda337c066923505ba18cc65f870f21963eac2338e771d62461c12a925aa48f29944b290b51e9e3cac93b88e11a66462c93a89c11e66487c79a8f37139229d46f1904116222cac6958dd123ee27fc8e9914f248e40e44708d2b1ba227246e78f691eca4bbc10289b312f206046e050399e4e2d449974dc1825239ba923ca6512ca42d47a78f2b24ee2384699918b24ea2704799921f1e6a3cdc4e490411a5637448fb89ff23a6453c53a8a7d1e7236dc6e78ab51656491c7938a691ca229e49398aad157a3d247a58f51260a2ad409f811902763ee472c8acd1cce435c58a8b231a5a37046c790391b563a9c6978b2116262c1c8588ac915722aac93c8e231515491e82089651ed24bbc982812112f1419e1f0815d055e2b5483392bf16a23f346ca8fcf154a491c12d82550e720e1c7d48d3f064608440368e7717fa3ac46f480cd035134fe2498d3ea48f0f840ae82af15aa124c69f8323042201b4924919f01362ff404b8bf7195e02f406681a9035e05e47c590f49a7f373c6f18b0514ca41044b290b51e9e3cac93b8d33231649d44e08f3316222cac47a8d2b212217f46e889bd1d1a3cd479b8d3f018a03040c689b31ec6279c4ff91d3229e29f49978f391e4e36dc92392f912f2383438e84370eb21d542cc8e2b098e1d0c8dc4d3f94ca259485a8f4f1e5649dc699918b24ea270479990411a5637444de8e8d1e6a3cdc84888f51bc62c4469f89e713fe474c8a78a7d265e3ce47938db7260a04840a1813b12f24be47659246a3731d0483c4ecb8a0a1c7427c85ab1d9534fe699918b24ea41044b28d2b1ba226f47b18e2f136625e40c5812121e9331e9928a751c4a4c2466380e914ca259485a8f4f1e5649dc4708d33231649d44e08f330efe271c4ea90351e6a3cdc5a88de3160a0abc56a8b11165634fc8e9914f14fa46e412c82af07a23e6c3bf825b1cfa44727cdcda71f36) (ReplayFast.packedGroup 6 0x30c636c11d2609397e55f8e5f15552f5670083d117a9426e1f08deaa23f07a40b181e0a21f3ff4887924aa07b40f488f4e4d88e63b82900c1572401448e23c9122a0c3381c8308e08a05f0f3c81751ff83d21e0c0b683cf23fe39343c1816d013e02847c38efd033633ac0f080f11ac1307e5888b051bc6402a726cfef03b6066c07880f31ac2455a7c0cdd11ec538161278e049ed73d9c6e78f6aa3170a948b44ecf85d23b3a6ecc4cf1c0e13442818dd923c54976157831f049e45a473b8309092a0c5c25184a7189249726cdc77d25921e0c6cd89b302c60abc935918b0126424c7f18f80a31729944f98965216a3d3c93b89bf11c234cc8c5927513763a344fe91d3229e1e0c1578f2b1e66474479b8b5112ee1df45888e95165623d494790911ec639c44fc8f2714d2394453f92731e723d0472683e122ae373c9088b05154a378c5568f4515aa3d2c7a8900716462c5486b8e67159a2afc5559279183e456453c8d3b14ea3dac18f8f651cee470c4e44e4d8efe143494b4dc98dde372266dc387234139863a990a69a5f05b49004d9b8f061df496482af1d4e0f840b692011c224b243be8ea702da0f8415784690ea249546cd8d2f0dce306c16b831f073a492c1d28631086e39843338cdb04b61df418783c50792471c9728495240e393462b81b52135336e8268e0719b632ec2be8c6d18de35cc6798d109a5f4b2492a8d2f209a381c3708dab18da31bc8f191b91dbe461c378830904b61ce26d5cdab1c66368c3558479230e331a66dc6491bee38cc7cdc4791b4546e635286a90e1534be964830f1a5e46349254ee38c52187c771524b8c62492a697c25b0611366e96492550ea211a46cd8d3f063e34bc18b830f230e43546d586ab0d461a9435484cd0e16368c2848e329a7f18c492586491bee339469f4d2f88d2366c6978ce51a7e331a697cd2f224934fe284912a998f33947198cb1086234bc39c9173070e331c31892609a5f096c1844ea78efe1d6c23e86050a1a422a6d5d125190a096c6f783170611370671b8ddea073346493a50c7a31649d270aca8d24f1393e37c8e24a4d70abc82f51ef94d247ba7d6cfad13cd397e8c68aa49f3b420c73b4dbda12a4152952c77d0c0a4a92841c6051b393c3678682e121061b9c6c54fc1885a131a70ecaa5265d3d7604c8f5ca1b7436c6594ebf827e3afa819c77f0efa14fc2fd850d2065324618f8fff1b65314e3af901d8f060abc8f64c6598ca368a7d6ce9713913fde7fb912e9a1b43bc0ed530da61a3434718528f91c2259447a90912441376e38d86270e25419e95f90669f673ecc7154d79849e35e46ed928f1f59455e3c1816d23d937e60158274a34b30d46178c331f8d44c627c8e2aa35f46bc3bf528f93ba277c0dd81b91a8547ce19191f2a0cf1cec8338734a5b304f496c4e21a02a2c52968c31f049e4b4278bc2730062128a724d0190dbe3922924ca850cee2a1a90ecf872439423e33982951a763c4462f8f6a983f2a2c542896522b22a2c69d8a871ed619cc14a8f111a294b5e2be92d6a3632a1454391b122213436672919f8c5a42728acca6522b1430e21790bca5434a8425152f7823a4bda6eec77d12f2410468a50afa15e34cc6ee88e0a61325943be897920824c2287ed27921fa430a670c09319c147be53c93249ce34bec6e789e69aaf3e2c8c9831d17a54a962838c26a5bf0c8c96f4bbf8f060ce49124ebb958a2b1c17682f50f1948969128782a50f1e0c1ee9286a4fb25e40968976993f327c93e51bb82c60d1c1a291baa5934b243c183dd055e369c1ac835b068e0d1475d8bbf254a355c9644ebb8efe05746ca92eb07963aec1c583971ce21e34938831d04b247ba75dc3dd0efe05741ad8ebb06b20f74157919f02ba0d141a380f3225e09646869055183e301c21c908e9a1b07a48978e7703c634346c34ebb9f2201ac75d818320e139c63bf82011ce13ac675892489aaf355c07980e91e2d355e3c182af07ba369c1a28347225e39dc18e8c1b02c638441e592eb0b9e177c0f4881503c6355c73b831f0dce096482a8d87087204ac6e98e21251e44c26abcf17071607fc3c64f178f060f741578da7068e205478b51319bee44c2952d2c9254a03cc0788d57254a03a407880f324464b243c18d0707ba3c5c6d34d578efe055c1f287831a963534708835b1f22355c03581cf234a37e27dfcd9d08e23efa78bc77d1e2e1814683834522ae44bc73b86e7203a0c7c629905d086e324470e4ed793fa474a952d2a525923b5c0af90451f8236f41ae92c89b7b36f46d28c1d1f3a415421c812b211d3e760af90251a0e3e727e0c09d1e2e369405890549daf4b240f481db1dae0d749644ed79b7a0da476b4fa798123e9c72c52a5a54a1e0a78bc323013a341c73b4dbd8142341c68d4ea980be3aa2952c385180e0e1c96483dd02c64a946de92a525920f741c38f1701e603c40748d4b0e72455c6d34f179e2e4b226dec77f1b7a03cc0788d4b0e72096c7e083c11a360f1c6d98fef221e343660d81fd22dd3f06079877f02c60f741ac835b068a3e447e0806b183634328abc25b0c92455a952d22325923c5e6de8f16977f2efc3c14f5b963a1c7c58f4fc181e603c48f74bbf977e4b247e0873524463d6c952831d199e0abc1cb87c7071607a40b18e5f03c607fc975878ca54b))) (q (q (ReplayFast.packedGroup 6 0x192c31886492496380c3bf4fa39f4638944d98ad51d2a2cac3b391250efe27246e7815d1eca4acc7b48d3b1e4e29ac8ac8e5124f249cc5578f411e8a307c5558aa5054a0f846cb4fa38e6a175c7d191a6a24b1d0c3a091250c621d6c94b925f1e02492c706850b0e321bbc3788de7219e38ec8908d5d08ce11d477086d70b6a1e3a75ac6d91d69380e0ae8e951656307c5558aa5054a0f846cb50f1a3c61c4c3ae8e36a4971d6c9254ff3a31e366c9648cdb1fe643c48928e030b06160496091ea9c07380c3bf815d0c623894892838724d21d0c3a085e508d23fe43b3914b18ea1d0c3a085e508d2498263ac271006231d42554ff99c4a1dfc3a891a7040a32e47fc909519a6033494850f1a592366c318918f1fe63894892838724d217942348cdb1786494492c8273006243c489285830b024afc96a50f19c4a1d0c3a08e030c6243c43b38c74a1e338941c3877f234e1cd41028ff92446334c8784c1f96a2307a930d1250ea218c494092610cee19ec65884f525a6162c88885bf0b8a1e3a948ce131cb635546b186f30e2531d66f387130ea641e28bdc0e922f549a63a885e508d20c5c3f0830f21a237c46f792691aba1bdc3788c750e26162c35091eb186e19927f9d2c91b36096c7f992e525220e1c928864b0c9247ac8a584cd099637dc9699110a523096c9648d9b1fe6380c3bf863119b64a443b288150ece312470183830c9619248f5877f0ea21794234863102ba452c6fb84f5225638ac37d8d550e0e379c75786e10d221aec1f09312989349441398de700561c4c3ae816d229637dc65d84f51ac247b471552918c96366c32491eb04b64b24701877f0c62336c10290eb0e763fe49118cd325224b946248cd30e76488c3bf82051b9131265e190f09fe7192c32491eb0ea218c418b830f252243447578ff3189237dc96990d4a1e3302c3bf8ccf02ba43c40bd8181223a43d460c9314a16742cc69d4dc98f4a0e14603877f02ba43c40bd8181022e04fc08c911d1832396a878c77f07c23ae2948c75108d20c5c18790d11d5e37c462486a72521380e3a885e508d218c43ad929724be15ec70190f10a164afc6fb8739224a1bcc931858b219e40128c7cd9b05060a04972830f154a29944b290b51e9e3cac93b910f1a3249d44e08f3311c234cc98489bd1d1a3cd479b8e992592463c4d98f631ce227fc8e9914f1e7636dc18b8cdb071a0e6c4bc8e95165637243bf89c91af205747b28f691e4e29a47289273155a3d149598d3b22b249e472f52b3936641044b280e91cfa4aca6e4c6310eb64a5c92f8f011c1a142c95f8df70e7244946e49263219e35728c7c28305024b94187831721a211a42f28eaf231e31241c383830ea243548cc9130a3fb093c18a91fca34f1cd48928cd4a38b03ac8e2524d8bd2178c6d450879e962b34843524b9e02498a887ccdb2592443c925924d0efe04a4096839b071a093c14092e506260c340ae91a71f49443e964924d0efe096c66d8129025a057488792c91b3649343bf8cdb02ba49540948317061e44f46178e9f2531443e9728c0b221e302c3bf815d025204b41c2925d183630048d38bd4a21f2f0c667925d183644745eac3e11cdd49761578308a06717ec2bd85e09e3f396c5e88e6e9bff09a46ff4cdb8f061df49648cdb1e3e096c9254f1f9b363c7c24f9033062a361a78fd0331b360c549648cdb1e3e4972888d1111dc53c7e15791f299b740cc1278e86a06740cc3c15259a4b209d28c7c28124b2463a88cc9e724653eb67d691f6a4bb1df492e8601184d307e55f8c1ea27b49546ae8df108ce11847e385091bed44866ae8fab08ce1a7a88ed11d1bd1397e5a88ad51cbe307e5668e671a02486460f51b98dae429a771cd5d1f563b8c65a50339b36124c819525d8efa18046af5033a066366c964925d237249ac3be860122421df430080f301e235840eb81cb1cee1b9c8528fe902da14fc127918d227a44641c3838319b6173c78f5119a5e24462890cc571f46448288cc16d24aa446465a8cc517a946e692e80f301e235846cd81d7237249ac9648d9b0efa4284300914b0eca1d9c8879121231a0c5c7578d3f1bb14976819816d1b361df429f92c924ba17442e585d919b63a848dc81e91d66315c8c692f124aa30946ae911910060c5c94592e50996381c1478fab1dc546e66cd877d0a7e17642c185811ce94976819925d03d23acc964877d24aa366c3008c251aba3e8c890918d049e40cc0b691b90eca1d9c2e78edf231a093c3be8d9b0c0207a4819816d25920e1c1c18f1f062e4b9413e82af06113b7e978911910060c5c94592e51bb2379c1478ee29e3f49546128d5d1f6a3c7c6f88fab1c16336471580c5032146e69649255049e366c0b6853f19b64bc488c824f062e0abc9094c25985e309288ccd5d1be2435466c84671c16446465a8cc51bd13de61528d08a4bb4b2492e8d9aa2431df48908c278a12309a69fc7512099397672e8f26a4bb1df48a585e508d21d4492e8d3e9d6702747595033a592366c3bf875b20431df429f877f0bf6408481985d91ef136ae1e78d119f0e33aa69ec1e91a79366e6cd8782a58318c49604d9b9b3603a46888205223d34466cd80e925921dfc0f491d9223e058c67981db092a1b8483fc47d0eb641ac261907f1f56478c38985050c52381a637c0e9223e) (ReplayFast.packedGroup 6 0x176c2ef8734987319fc33e8d4f0bfa30e2687d16b18b61e0c6ec82bd005e0c5468782550efe47cc2fe81f51efe42547ee849302d2016c73b8f1d014a1b9c6698bf29f5f3ebc3bf4d1b8bfa375a8acd079098545ae62d878301d207a40b1911f023a3c248b5838f2632456415e91bb1a3545ae3c18c5b01d245ac76d8b2b231e27cc8208965215e3d84763877f138e42d47a789c113aa40d476b91d9251e47dc97a915124fa31745358e511e523ccc79a8a7f1e7249cc0f4816303b612540f08c1d19e649fc6378b0514ca39a49458de3199e0af456a816316222ad45a892eb2226392a7bbc67d0cfe1d6c3189262a36b2a3c93950218142027c7c88d1b02e63da262ec8e111ea4bbc8489012a5ef12545da5013a4123a5c887518f9db6463a7ffc1e91ffd316e3be8c5b20264bdc29f8dd91db61dfc3be85fb1a3a31742ec90210e6a16542c68c8d187a46d297bc77f0efa376462d90131db6059462e917d0f060af40f4854319ca476488f81db197a322c97b912f26262f8487a51aba3561df277bc1d51921404e809877d0a7e45f43bf4c6383aa02848aa5013a02645f43bf4c458efa1dfc2868c451d12318c77b501393e61df462d8b111bb2259485a89771302271c3bf8f4f1e52150c3c182bd1db62cac2a0853b1a9e2d4456a8ab520be23d43028d2919f649d44e089d51e6640d476b8f3520264a3c7bb8d3b23ee4c5488f81e902c64bd455292f703b647b48a890f5160a03045ef8de3225e29948118e8f2336334c21b902721913dde3bf86050a1a3ddc7f65013a02633827f6ce551d11318e6318fec9fff030c08a5133a056426684c9234a0b730ac6f04edf9ed23b7c6984c5b8f0637643bf82bd18b60a0c82d8d3122663b7a62dd26b254a1df421b8605250e0d1c1a2912f1cee1b9c62d8fff17993b7e1a3912e9fff37dc64586649bf3094c6fc505b863e3da482d81731ffe44bc8fd4d4183d246ea5e6d05f17993b862338ee0a0b7097482d4fed8e22413c7f68cb4a047299453a8ed7229e29f49978f3925ea36dc8fb92f92046374277fc77d086e46cc8a68efe9b1f363c6a0528b8dc241fa69fc34b069234fa759c47709793a8631886e12139376676d91589a7f44bc68f4bd58c661a941704c25985a309286dc2f121b5306e1508fe6a4bb081469e513d8bc6129a898c7091d39449e8a88a7c9dd71df42868c451dd61d548935199997237ca651cca30979358e6b18d369dd71df42868c451dd6498465a4e5f87a20a846c84d7981ea347c3db911ea1f7382c87d531582c6364a6c1c61d1b0530662bd90050b1544768e9914e9b93453c67a53139b4e3f3c69d877f0a1a1c2a693ce0b19d534e669c8d26a5574aac8d24c49a25e45ea888cc4b1ddd4afe68990f4a52344bc78a4cf594fa3ce46db932f25f233d4919508f94ca4c9470a8a85150e423c7b64d938542364a627cc4f1969439e87392f4a4c315b42b7878e98eb1df46278fc0987311f43708c3925a93f967f287f11a6d3fe61b3835d1df549a684a8f78a2431fc467550cf9a5233ea92fca7d234f2a3c93b4d9785720aec8978d0c9ed30abc7b44e03a25e3c226b2cd611ac934de1528d92a317093c8c5830f1a6d49e63a890d4a11b03a48465159a31e0d74943918ea00f2d449258f451e963d448038b23162a435c7338acd157e2aac1578fcd15493c9e2c384ef09fa4792959c57b23793da61ee8efaa0a710dc3029052a4fb25dc93e8fa381d2447a73ec0e91cf9436e17b82ed21b539c64d989bb1ec639c27f9cabf159934664c5814f13193c1619c83cf1e09443e4d98d1524124914859523799a63632780c4971e01395e4ee89df1cae48da833c0c1029643d291ad235131542b607890aca24b2c7438f8b1e9e83262c8b6898c9a630c7c6d94d3784fa4b9282dc2b920b53b8665a8d5d1dc1479e0b98ba523cd46fe5d38b9f237d4b4e2c092d2a2d7058c8b54f359e6a34da8e8d1d11a6d3cde79a8f369b1f363c6984d399b1e34e2939d2731e81492e9398aaea4ef49cc5564ce999d249da7a7cf4f24ed474e4ff91d2a4eb265c93a4d3b8ebe0f9c3bf502d82ba40b290ed21d0f053c0e7818782a2ab45543c150ad82b242b2975d2eb0f053dee33e8f7aa1bf308c86f4e9f9d3e1dfa937c38724dd47c68f887829b7336e43c151b7867246da8e6d1cd0ef93c666108f18a25b30c48965133974644ca8c4c2052311333e1c28cce9faf15f47eb527b88be49ea8d0c38723413ede2c3850b1f6d3eb67d692faa3ef47dc97d4f5d81e63d727b5cf6b1a754b1621684c099b7142c869503d8efa17ec3ad903ca1a71dfc23e90d29b370f3c675518fa31e1e0a8e2c2592389463e8c784931b354a5e2859296a31f463c9648d9b19b64b147e8877ea58b4b14318864b0c92492a962c02f1c4a0e1c9628f7f212a32e4892876720cd3dfe0738f7e9e5717f4641518fa31e29d45328965216a3d3c7959277221e346493a89c11e6623846999309137a3a3479a8f371b364b244bc8cdb1fe626cc7b18e7113fe474c8a78a7d1e723e8c5328965216a3d3c7959277221e346493a89c11e6623846999309137a3a3479a8f371fe626cc7b18e7113fe474c8a7918f14ea29f479c8d9b259218c44bc8cdb1d2a192c324924b0efe27246e78f651ed24acc7938d3b14d24564728927924e62abc7a08f4515aa)) (q (ReplayFast.packedGroup 6 0x46a66198c2f235135b60198d6c978b1e041e882a51dd12ef673d8bbd19f93b063e48ec097b32f645e28ed0a3f347e43bf50218f060abc8ab4fdd9926327433350198efe40642bd8fae9c03055c0f48e0098172ea45d18d4b07c20b6267acf0b0956129466c90591dd1431e7638eab218d3eb67d68e709e2f484c97a50b1959642c292cce8524b137266598cc997ae332286dc2f521b54cae09d80c71cf53e9e5ee8cb29bf3031427d811498d71dfc2fe908a9dab07e40f784a297b7017c5ed82ca9ab715f46ad4c398efa03a461c4ed38f023b4c76a4cc98f022f747698cc898b33c943be897913023162744c9bb243e275c81a4f7799be143472d4cc997ba2f5c76a4c47892a0c025e5c6e7060d2f265e48bcb0601338e6fb92d497a70c7c1238bd2a42734cc79289811d8e26f46928fad1ba13b266968ec8a31741e48bc524598e21bf2859c9c921653b267918e6b1a71339e2378ce69a8b2e7c6a2805d1d91397631886e10cc937466998f2513023b1c67d8dd11ce226cc68a8e5d248a48ca749c15d0efd481630f92049c7f1d1498e51079b6e3d0a8d1cdd3061130e68c98e7aa63b13dc38e8e2aa1a7084c917500183fe4002824d0490ac944163bf910521a53bde30e90ec9caf374c37383089b333eac3808c691b314ab62f392aca2d313046308d02a10f03f41bd4ec5828a3b127a4ca691ca229fc93b8f39157a49cc7a49086a59b353c9664c0782ce3ef262cd0411d8d305e7db8cb09d0f197c7bf4f1d82d23c72681c7170e32340a917c3d9245d43ae21c803b0979343e3bf83df01a6396a84dd09b0efd34861bf8d2099ef17f467b52c98ea213d489584690bca337c6aa8e6ea2d7279c8e94dd9870e3892967d2cf195d3dfe389880d0e1d316e62d8f7f1bb219fc33e916b0efe192c6fb910519b71dfc3ad8cda9eff3b6c7bf83871c4a45aa92fd14f24bd316e76d8f7f0f0645ac62d8ab52592343c8758e8707063dfa743ce7d04b60e1c743877f138e0af418f830920b2124c6f18b05182e1dfc2fe857b0bca11a47578fb10ea213346348c58982f26cc9478f65208225944708d331ec23b1c85a8f4f1382275481a8f291e6647dc8e98f35182e0c7c56a839916220e6c15e8387180e2cac8b4830d154a395c532914f24662d448cd80e91dee2b1c97586850d0e478498e4c59983232d2875cedb1efe0e1c712916a9a1f1e0c62d8e7d1db61e0c96482bd1efe343c1c1916b070e32343258b51160a1dfc8828a751656316c82089c712ca23d46948f611d8e378c8758c590efe17f4646864b220a3ebc63d8c3918b217f424992ab1b9543ae66a8cb121d64b5c8d1876509de30e44d98a6512ca42d47a78f2913823ccc4ea90351e6e17f42498ad504b62c449559107012638fa883d28f220e44fc8fb8f651d260c248e99233061e453c70e4c3986ba4a1a63dc71d18f638aa687cedb1efe0e1c712916a9eff45ac6ec8f7f0cfa3b6c33f8cd5103e316c687877f0f060af435a86b30d5e30e41cc92630e161c4c282918b049e484c82c864b0e36126471287350e861bbc37887671c52379c2338cb50846338c7858c471992493261ccedb0f0637647bf8c5b0efe45ac61c864b1eee0d749434c39892619f433f8cd51c4a1cd43a087430ece1abc35b86b50efe39f42ec85d5187245e4744928b2052381c83c8c6b236e187c64f874b0df93dfe3c1916b1db637647bf82bd23162a9462d904112ca343c4708d331ec23b1c3bf89c7216a3d3c4e089d5206a3ca47998a651e6e0e6c141921306260e341868e57092641641408275006243444d989bb13a2279c8e9914f1bf234c41cc8de316222ad45958b51208225944708d331ec23b1c4dd89d113ce2b540748e7d1dee07a404f8dfd251e4b747d38f65160a4caa7bfcf7f06ba4a1a7bfc9c718b6343c7bf89b30efe45ac76d87831bb20af453a8b2b2556372412d8f1709262b542e48cf5154a0c3c98a83090ebe383489f4f1789262b5478b8aa519e937264e38c5b1a1e3dfc4d9877f22d63b6c3c18dd914ea2cac7128dc91c4a2cac929825525560af46054dc9a4a64aac24982bd1e2e2a945a88de3162241044b288e11a663d8476390b51e9e27044ea90351e523ccc5328f3715aa03a473e81e902c6302c6fe928f174e2e8c8fb8f6525ba474c5828dc8a20f17f49558d1b1b96195c8838c590e1e142c6fb4cf596a2378c588904112ca23846998f611d8e42d47a789c113aa40d47948f3314ca3cdc24980e91cfa07a40b18dfd251e17f48fb8f6523a6453c67a8b05244a314c19f834125224a8a78bc68f0d160c3c78b52538b9e173439a4c0b96a2378c588904112ca23846998f611d8e42d47a789c113aa40d47948f3314ca3cdc2498ad501d239f40f48163251e37f42fe91f71eca474c8a78c0b0a0a383494d875f160a4c545528cf4981707a4703913f1e1639dc93780bd225d3dfe8b58d0f0f0637642498c5b0efe17942348f7f04b649646059253072e3f72929c4690bca1d449558c1924a53dfe3c18dd9057a316c7bf83dd01d207a40b190211c22078c0c68c6c9eff45ac3c18edb1c4a343c62d877f0ea2179423492ab18321d0c3a080e9092611a42f2857b1cfa07a468d8e070dca1b7c78590191efe49ba7eec3dd057a03a40b1902125d63844716818d2639306661684f918313dfe062858aa3e7) (ReplayFast.packedGroup 6 0x49347304bc38c5232d47038bc319cd2ee65dc85d9181e175c95991eb0c921cd2894c4d11c0e379c3148e619cc21cea959cc0f1772175c2ec864b0e69303e3c1834b069244ba8a5c4fb0aa947067b38dcf2465387e2a292d69773028404f8bb91be61e0a5dcc09d013e02845dc85e51e5e075c0ea81d3093e073470f90a10f063e448e0914b181e0e1c3a2915f08be4acc894928919a94ace7978e1f0f0607340ea81d71772027c0508f912382452c3c082a5181e0c3c18483870e8a4acc16b8dc897871ac435684c2a2bf024c0eb849f039a484c927810f17ea457a6e4c781061e0a9404985e503ae07540e9849f039a372413c8bc320f9303e7978e1f0f06073424f81d503ae2ee404e90a1013e02847c891c122961e04152830f06121b9c6078cc90ba644dc66a4cc99c3e1cea89bc4790985303e04e81d703aa074c24f81cd197a44bc39d912997c62f843c082a5061e0c24373877d0ba614d426184c121ea334c23e8439027a44a45f2877f19fa303c1da83db226e33249038f8b04664b928a5c09d1e5e33440498bb90bca127c8a58eaf1e161b6436b8fd9187636a42fa91bd18fa187466a4c3b8ea2452c715870309ea18749668cd518761cda7ecc3871fb1470666884cb099a133c26891c11f561d448e787430e82429c7398753199a17046ed8e06a3831e0426884cf0bca33448e090a70ea60c3c3c18bd91bb6381a8e0c4cd09963eac3c090a10efa470426684cb1f561e04314920b1c161e0c1528c011c21470670384f90e021e0c70582a51c2234ec318871297b31d3427c85c1225a162c7ed8cd9178933463ab860319a1300669d8712a4173eac3c0878324161c0464d82a51fb6031418790f506124b9409d8c0117b20c848e04e1f813e028479781d703aa07343b287670f063e4470f912b1bce473c3c082a520fe18a43898d3b0ea6451c83c920b0e02326c64b80c51d463b9283fcde71c0e13e438091471a7618c4389512b9c3e38943c187670eca17542ee809d0126179479781d503a6127c895914b1d5e3c2c36b8c3b18fa32146588cdb25ae0f84964512b9c3e389404f80a10f063e442ea85dd013a2ee40eb81d503a6127c3c082a5061e0c2489586e717ea3fa4261907f098244bc66984790efe10e461e8cbb17c62f946588e131a760ed43178cc904661c4c7d58cbf184a3fda895c781054a027c0508f91013a2ee40ea81d3093e0c2437384c320fe13046698479187a44ac72d8e13076a06147744ea39d4643d28e7c75118d2473c7154c7d8ea231a4234870318fa36a48308c411f5616fc7264ff79d5a32ca895ccdf17c644ac7fb4e1f813e02843c18f910ece1d942ea809d01262ee42f28f2f03ae07540e9849f039a0e1c3a28e1f0e82379c83c874d0ea61c4c3148e07248a170427c8fdb0b16336423490f31789387e7ec8781054a0c3c18486e7098641fc6698dc91c3e3a1483ed24f20fa2ffc66c8ee9076a396c75c8be91f4d37263c082a503ae07540e981cd045e08cc8978be117c62f945e081151c260ed45f78dc89fb3024c0eb849f039a49447858bf522be49ba5dccbb917f207540e9849f06ee027c04e912f1fb217543c18f9120113f661bb8fd9068e1e0a7ecc25b0dc23f6431890f70e6a389421785d30e864a2c7f4877f1f56331c8ac8712a0131d9c3b2825b049e1b84318928b21ee40247f48e250efe10bc6528fab0e264566878875322b13cbe7978783067e0d048974d17a32643d298fd0411ba13d6673891f72566272297fcbe5225d46fe1c187ef237e4bfa994cbf9177232ba606c53f0e6944e689c877c9ad30f346b4530b8c5e1c32742c27920b23a12927d213249d48fe018854f021d3a1613a80311d0a12926b6c77d027e35b273fc2371cfd393626586c31c993cbe0ea8f2ea6433e2c7ff502d855e40b2996c31f0611331e31887570e252f3623c877f0bfa1d6c2c4902899c325e43be88e1212248e2627d1b3189d31fe63c8c7f0b15314663084c118a232d27f6c77f019a3a7a7a4c781154e36ec7a44edd8dc233da6a5cf87195e352c1188edc9ad30f746b4525988d249626d8c3dd1b613e360f48f8c9dfb1e0c69d875b1dfa05b43bf50278efa39ec3d38d7ea113058c84450239bee1ce2637c77f1a7614348454c458efe1d6c6224c1d84ae486a93eccc51f15476612f8d30993713ec3a28c9aa1ef093c87b4f7b8c923dea890c78322423842857c783067a489284dcd3b07ba1c2a732c1e91cc93a4e749909a9ae71df421b8d72a5831e0c1a19286a42700c425552cf86423a9270dc3e11c35366e6cd8782a057373c815877e9dc330cc6158c311dc1401e803878299d333a44c58f4f216a25943e7898ca59316049644d079a0e4b3a671ccd519c5348e69192129e2f348c78b4dab9b561e0a60ccc351831308661092c09a8b05a46a2532ba6561df2690c2511a4137661bf8dd89a6f34dc3c14fe59fca1e0a98ad3150f05364e6c987829ed33da43c152b38bfa4aca6d7c7831b5e3bea782cf050f053c0633f8f00a29719fc8a551e79742479a78dd0591e35431e8638c589f130c3c7c4528582da4a12769c05f1da52fce2978e4098db33cc2fe8e5aa3af1e0411982e322b544f6267913c99cf117467352458e3a49143884be597ca475a7e3ccdf1f8d3b463a28d98a39708b48e54c63813e318a730ce610e25))))) (q (q (q (ReplayFast.packedGroup 6 0x3cae5dc81d51ed23cac85686291efd3cae38d90ada15a0274795530b8a0a1c7438650ada15a1dfc9858bcd03aa2ee47b44bcd8a0a2f34856877f08fa17f43ad85051de216ec65b90290bb231ac5dc8f2f03aa127c0e68cd1232e1e0463d809d19cd465e3c1919707a202f40cb4c7b8efe141477885b30b72429c63d530b9e4e1dfa5e6c77f0e3a2f343ad930b196142b68568c710f060f7c5dc81d503a6028404e8d652386034437092371cb542b692a8c718efa2ee479781d703aa074c6388bb903aa02848568d6498e31c74318870f0e261e0c66f8c711a763bf46d78efb1c161e0415e87010dfa38fc1c38fdb01420bec6b082ff231e09cc91e8f92a09717f48254d659aca1e0a7ddc0cd1f752ee65dc8782988b2ecc5d780c11f164c125dccbb903ae07540e68c4519820f44921809f01422ee40ea8cc11ac60f440e681d7184a31146fe8bb3175a37cc29a8c770bce07340eb8f2f177230946228dfd013e028404e8df3012607540e9849f20c2439438d8e711f56180c2fa924d1f6931de63b8197245637a43bf85fd08fa3edc77985892045493636b924c998307340eb8f2f177230946228dfd013e028404e8df3012607540e9849f0f0241846608ca721ca3eac9068fb503821b5c6f681cd093e07540eb8f2f17723094049809f014231143c081d3013a37cc8308ca71986439438d92ad084a48340e08be117ce44bc7708cbd1e0137b60cb83b51bda17f483585b50dc64932780cf01182d439629a8dfd17662eb471580c509e6439471584f31986382c1da8c690e0637b4956861d1e0246b2872c1971bd21dfc7809022994f2ecc5d780c11f1643d26fec3870e8a37f2660cbb3175e179c0608f8b260941866618c2f099a41842fe877f1bda03040d683b5032d41868308c41255a3c2c6fe85cd0b9e0e1c39d4c45977226cc04988e11a663c947a789bf013a424447a8cd7218e3a24797809f01423e446f18df316562c447968f33184a2c1424f8c450f022a9474a8cc1194e1dfc4e48dcf21ca474c79a91e3099a320c2e4860125763c2c4bc904112ca31346e892e114ca2a1c8a88a6b1cd23cec728932515aa36dc8034c83813a33146168c82a3c72ee44d98f2d012623846998f251e9e26fc799809d212223d466b90c71d12329c3bf89c921ca474c79a8dcf198233145d88c450f023a54797809f01423e446f18df316562c4458291e319be3b840d98e4d196a38fc2818c7312ca25e44c691c125c229948a88a691cd229fc72891db1e7249cc9928ad5200d478e049809d1982331462287810142027c6f98f91093e478c65a8d0b19062f1437086031fd12f163a985d30b9217542fa8fb523721cea726c4671c993b860ea81d31f49478e38e91e2994f3304662809d0142027c7c8849f0eb6329c770849f013a330423e8cc5185a499a770ccb50a0a342a660cc45013a027c0508f91093e33046598ee1194e1d6c5e28cbf196a14146854ee1988a3304659809f01423e4404e8df3184a075c0ea81d31dc2336460783e10efd303e7378cdf181e4ca43884ca78bfa2ed2926d24d1b523ed46538eb499b31dfc65f87811f2206cc9068cd89dc31dfc6228cc1196632fc3c0809f01423e446f98c251e5e075c0e68d3b1dc206cc1578fcb1a262f3c7e58d1318d248141c38bc0979f37545e74ee19a7632cc04e8c2503ae07540e98e6f19be478c6079328979f2f3c71f8ee11b312f3e09f9304a41b1c6c38e8fab1dc3381c2398ee0a6531c6c38e8c82998330940e98bab19821d6c7494cc19982027c0508f911a15330604e809f01423e4466081af0efe17f428293289983337c6608781013a2ee479781d503a6127c0e6920d013a127c0ea80a1013e3e4466f8bab03a62f3c8fc85051bb611f4933520d832a066470583b5018a2f846a88e6f225e17f478085050a1632f49068cb4a653376c641520da0c210a46584bdb849e0c22622cbb903aa07341e882a5188a43a45f0912f17ea0c3c5ed4c45813e02847c881d51ac62f14622809f01423e440ea8d63054a0f446f9920d0e3a18c4389520d813a027c04981d7093e07347038233241a096c9948e2524a62f849378cf4a41b08cc1878e071906174c2e485d50e7633d41c3920c988b32cc0ea81d7184a027c0508f911be6358c6078cd91ce302747384c0f8ba617546ea873a9ce31c746414cd98c621c4a5e2c6290e361c4a63bc49f012602745f0809f265244bc5fa878301423e446f9878103aa358c3c08ddb0c62342c3898c77061e320c7038bc50ba617242ea8cd90e760e1c9274dd5870e1d147d44c25984a028404f8f910f0530963be8f2f24aa14fc5dc89b31e5a25dc67489bf1e6607540e9849f0142027c049809d11c223d48488d330c024a747928c25130237548638e891ce2474c79a8c0f0bb21d943b38c4515aa1e0c5a88df31fd62cac6e7877d24aa2c4429f8de3160a132c26784d11c0e379c81e91a923c6272469d87531ac63d947bb90a70f022a949198c6914ca45447e5910d23353fae21b8fea981f027424f877d0c02309404f80a124aa14fc6688c0f0efa180429f8d72981f303c23c8c550b961e0c6f98bc319ce398262accd10c02027c05092550a7e127c2f08c550f0637cc39a873b04b60e1c3a2874322be133c8944c0f813e02843c1877d0a7e37cc73a4ce789a21b742614e618bc6) (q (ReplayFast.packedGroup 6 0x375c83785050e2141be7788627093e02742fe906b20dd375e04e85fd093e375a964c5451c3e4b226b6ca6512f233a404988e11a6631644e0809d11ea33844de8e8d0efa41044b28e2f1f5a474c8a78f291e663cdc8488b2b16223cbc6f18f2b156a2c140eb81d3263e311456a919b1cb235b453a932ea19b179c8668e3f240a4aec9568e07196a1094233916319621a242368f7d0ba2130a636c783076a382c79781d703aa074c24f8be117c633f421c809d18da4c2426584cd1da14c263be904112f2259485a89811d8e074c0eb809311c233f421c91a116223bc431981d5093e23d46368d29261226f47178fad1e5e29944bc8ce90efa41044b290b513023b1c4e08d29261226f474691d3229e3ca47998f3709a6424479581d703a62ef473d813b1cb2050409e809311c24b3c5958b510f06378c55a8b0503aa127c0e68ad523364c7c63891cf20b20e1c9758ccf1f1a355c9388c3904c60bf476751a18f0607547b48347068a44ba97fcf2b03a64bfa602cc2d180942f683c90bca63f25e43be8965263d45d662d878097fb429c8e74ef1893e3bc43c18bfd013a027c0508f9122ea0f843bf85fd254545d65fe8ef1013e1e0c0508f910e261c7438d8e070e16337c24f81d303aa02748ba877d1be6075c63684391afe33f48d08cd3096e4a8c72d51a1893e0754049871d0e36381c04e8c6d03a645e42618fa51cb6174c2e485d517a2361439a91a104b6457c7c58cb71e16119c6208faaa2eb45d4389870b0efe1c7438d83e11c0e38dc6d14bfd8f063bc47958ab51e5e075c0ea81d3093e073469d80a1013e024c04e8f911be62ff430090a518ca1dfc7ac831f1b3a38dc21b870f1f86199a7acc601214a31943bf88e11a6623d48488f2519ae431c7a789c1243e3ca47998783055e34ec7088b5114ca3cdc7ac909d14ca238469988f521223c9466b90c71e9e270430090a518ca487c4e48d3b1f6a34ec6548759139242a27dad0a90b9e1d947da92c50e1e31ec2ac929d23ee447484e8e8f0b9e1d9430090a51f6a4b14387843718f53a3e606825b0612416429f873b0e861804747913d099e319c6d192c5246d3a3e606825b0612416429f8e8f0e761d0c6c289650c022c447058f4923864b146d486f118ce1b347144f599a6e1e025fecad5012623846998f251e9e3ca404e88f52122335c86389c11e6602843c18ef1013e37cc7c88b1103aa3cac1578d3b16a22ad4797877d12f233844de8e8d17fa174c2ea85fd0c0617d47ac877f1392474c79a8e1d14ca453c7478f491b0a35925fec09311c234cc7928f4f013a23d48488cd7218e270467089bd1d1a25e43be8ad51e523ccc05087831de2027c6f98b2b1f222c440ea8f2b055e34ec7088b511e5e378c58281d703a6127c0e68bfd063e0c8418e8a7514ca3cdc6928783055e34ec7088e0b0e8a14d42f38e811c4a17646e28d370f0134964b290411a4a3eb48e9914f1a6e1e04552932f1ba2063497583cb1a2d2ff6778878303aa0abc69d8e111c16024c04e8f2f093e2fdc5fe87450bce433438084f709e6364c3c0920525764ab430e8e07196a10949534bfd83aa34ec69b8f2f1e563bc40498783055e028404f8df303aa34ec708809d1f222c4456a8a6511c234cc7928f4f11ea424466b90c7138233844de8e8d12f225943be90411a4a3eb48e9914f17ee3ca47998f3716562d446f18b050f022a945fe8a75265e3dfc9874c65a0d63bf67d58f7ea13b4164184825b049e4272854c8e11a6623d48488f2519ae431c7a789c113aa42a47058a650c02429429f8ad5165630346c2873b04b6259494783091d1e47dc82c8aa523a6453c77e871d0e363eac3788e0718ce31947144efd8c0242945888de3160a1c3c8e185031bc2466a91bce370e1d470e30090a511ea1c3c63d8e370ab2155c6d18977131a31c26b2c96520824702747c30f0612096c39a4f49954a1e0456a8b2b1bc62c14532919b158a2b1c70b86cf214e1cea70ec9790efa2cac5888b511bc62ad4582831f14ea3a045328965229e41048e08d371c3a3d226e2d205257638fc7038cb5227e130c236877f1bee38dc6e252a7996211b4261530f8efe27248e04bfd954a1e0404988e11a663c947a7809d11ea424466b90c7138233844de8e8d12f225943be90411a4a3eb48e9914f1de22fdc7948f331e6e2b545888f2f1bc63cac55a8b0503ae127c0e6824f061241645fe84cd09a64c3c66990eb18e2466c81f91d5260e3e2c01692a6a61f3cac0e9930f1efe2f925fecaa50f021df4820896512f2027447a809311c23cac55a8f2f160a127c2618eaf19a637445fe8e8f2636466c81f8f8a98e342444708dd1031a434493791ce97ef027479581d3093e1c7438d8e070986334c16c8bf7225e375c5f24d858e8a3612673cfdb04e931b626084c519a631b297fce8f25fd31ee286877f18c212f47d58e371a761c4a870c3dd21c136c66d88782a22f1e0c8608efb0efe143484d4daf8f060f746d752c59f56340c9624fed83aa3fb488b4c1b98361e0a8cbc2af0f0531ae063813b204d3bc60ea849f013a3bc2814c4f30e0132de3c0829f061e475a778c7831ed2354c778877e9a0f08bc6834ef18bfa3dfc6ebc71b1bad2f366a987829baf1c746eb50ada382466a5dcc02d027e04425f6cbed17de0452795cf2b0efe2ee40ea8d530f05) (ReplayFast.packedGroup 6 0x1dfc1f08e11182a382c97f8cd303a6302c300922f03ae073424f8bfb1822464c87a80c51aa22f842e78cab0eca374c331865f098e340c5dd8e0697c3196c6064be3a25e2f8c5f08fa521ea304c8c9528fa5763662635c783055e1e0c8358c6b0692196c7128745251d31ae79587830efe0f8483586e703a607545e881d718d635fc6598e111c36304417481d30f0648bc83586e703ae44bc1278be30612409c60a91929aff075c0e9813f006635fc5f1912f20d62fd45fc92f10cb63762917c39b245d2f463bf806717a23ae2605c77f1e56302c7f6528f92f233a4794903913823ccc90f896503ae074c3bf8c6b20822724049809d11c24a3c47a909123ee474c8e08f3522a23cac3c1809f014237cc5958b511e5e32246f18b11160a41ac55a81d7039a2b548c68a65154a466c32d8e591bb22ee25fdc23f17f6480a644c1d5191207547b44c898f0635341a3912e9a9b2ea45d18783068a353279dcc35186245b40a1877c980f0d1c6034f399e723cec9168a7c997718b43324c0b865a01b411f8c0a99f734cc67d4be588fa1b842644c198bca11a43a88c189b83050c2b251afa35e4bd2759c9811d8d46568ca8eb319612fae5f5877e9de31e0c1528e10a463442c9184f0d85c20b6c78686e71f8a1dfa6c4c1fd04121e327cbc7831f2e354a76cc5691db146864ea89ea97a32f445ee82dca0d741ac8d0849f013a180421b8c60a0d702748d081d5093e1804852906b2342127c6c487831de23cbc0ea81d31b820d1c5f28601214a3eac65d853f0f0614343888d3b0eaa1d646448765055e451c83c8ccb195a1d0439c87010e06096c6478cb51dd613dc98c813d0242333c97592cea0f3180483c843709813226300853f181a1cec64487430e82462c83c8477245213025f2c77f07c22f946698d8c9b8344bc6e091a1093e18048528d890a7e1e0c1a28fab0a1a1c443aa87591b0a4684300853f1de2127c3b28c59086e338485e4d858e761d0c3a09079086e1302835cf691f564afe3c18bcd055e1dfc77d850d209334ec38852cfa59e49c26e0d1a10a7e3bc40eb81d503a607348978bfb0f061dfc1f086010c4e363421b8cd31c6e370472d8eb92092046c95f4d898f0636241a4834b225d36263c191a103aa127c6c4809d179a0abc3bf8efb0c0214348358d3b214a3eac38850498a5641226c4c1d51ed137063008dc11b113386281856f0ac931663138d1a9cbf37cc72f4d37a3b64c92602cc2b1809375e71f8cb4a3431e0c24f91a11bae34dc04e8c631a760f843bf85fd254534de15787829baf1e0c157809d1bae468477881d5093e189c69b8fcd1a761dfc7068d1a9baf1e0479587831bae0f847978fcb14ca25e46748f29013a23d46948c5913823ccc55291a116221df477881d703aa074c24f81cd0126238467089bd1d1a3cdc6c28965208238bc7d691d3229e2b543be904112ca424447a8b2b16a2378c4bc8ab5160a37142e985d50bfa180c2fa873b13921d0c3a091c11d1537166e28c2b180937163be904112ca1e0c1f08fcb212223d45958b511bc625e455a8b051b8a424447a8c3120d637844e490ac9b8b3eac991919b263e47042f28469139230643138cb4a64740fc8ea93071f1600b487a8111018a4c8a6c2c5e70e8a14d46c292bb1c4a17642ea8d9904b637148d14dd78f0202747978ef1093e1dfc2fe906b0126375c2f38e3f2576189c65a4dd792f2271c3c0809d0efa410424f8f2f1e562ad45a891a11622375c55288f514ca024c4b292ef18b61dfc6948c5919d227044ea903519c24bec8e9914f1e523ccc79b85fd20d62cac3c18de31de22c140ea8c45199e2b5431392a3180a437469d92331df64cbc8cd8bf514ea2b14563931b0736436a6ebd1a103aa375c77d90c11a7602743bf849f0bfa4a8a6ebcdd70f0246840ea849f013a31b46eb878107a21e0a636ce111b7234ec3bf85fd2545375e6eb8c6d1bae02742fe91a103aa127c69b8d3b254531b67e6877e9baf46843c181d5154a375c79791a116a21e0c0ea81d3093e382c1da8c6d0126027464a85e70e8a14d46c28e250bb217546e28bf6992b25e46748f291622024c4708d3318b227047998f2f0e3a3bc464a8e530efa027447a9239137a3a3482089651c5e3eb48e98f351656378c7958ab5160a075c0e98a65229e2b54995871d1de2325424f85fd227e2fda995c77f13924cac8e08f9498db382c7978783076a46845a881d503a631b49648d6d0e8a40a2636ce0b1e5e29944bc8ce91e52024c4708d3318b22704799809d11ea33844de8e8d1e6e1e0c1da81d31e564b3c5a891a1162231b48978bf517f232f4595877d1de22c1424f90cd12ca41047178fad23a6453c6b685e515aa3f648e7838724b211a42f2909114ca378c55a86271c0e330c60c877f139247048cd932f207e350c53a4fd9839a3cbc04e80931c161df42f28a65093e43343c183b5165646845888b511bc63cac55a8b0503ae3f644bc8ce911c234cc62c89c111ea33844de8e8d0efa41044b28e2f1f5a474c8a78f291e663cdc6158c311bc230cc3be904112ca424447a897915aa466c98f90a31a3648cc4e48f669fb33f649288f0b0e0231a41c080c509f232d487a8c41027a41bc3c18ef10c663cac24f85d5097a334c16d82d918220bf46679270a0df38242e9873a9baf384469d83e10efe))) (q (q (ReplayFast.packedGroup 6 0x10bc5a89219179a38447058de3160a23d48098f2912f226045f18f631e66487c79b877f07c20abc56a8b1120d6081473b92c9063e32c453a861d01d23f4489690ed1d5a238484f89651a523cf48fa8db725f22cac1b88e6d1d82132c7e351fba3f641443c08bf50efe05b4102926b18461ffc2178fe90c622fe47d592ff259147ee5fa90510f02195433191fb1fd230142198bf925a63b8a8fdcf2b049e0c9c8fd91fc9a5323d46948d2b2026487c8208feca3fb1e043a885e508d247f46218327049e3cac70292171bde434493c861d186e466a828c78320a22fd483c8497054a417c23b87ff098641ac26884cf1a8e471c95192e91c4941468288782a00b40147225051892641e45fa926b0ffe10bc2198e1f20a2319283cc77f0ffe41ac8bd52038bae176439a4bb99fda3a5c8b54feda62e3202722ce4519693ae6992924aa4bf194492f4f9f84aa3e7a93bca6924ed4b3621992cc98831a2c7575279a4f21e02621cc431881484e783802f24252fe67bd92cc97eb17f43bf84bb20d645ea93bd1c124ed39b6736928d0f0139b612b8e6d257a3aba86ccf5121b1409e64386fca4bf19745438a7524bd310662084aa9aff0f447694ec9991227ca86cd0d91d91304e6e791dca38b26cc91752dfa5be47147c84fa59d7626cc7444bbb9c164482683ca691a0d37be82c830f1bdd39a65358e689bcb056c6f24d03a1223d925f0ce0b224146762498e089f5303b41bf8fa899d30dfc6745275a36a48b49394bd19a662f444b25277a34e49dc916d22d14f142ae3c183e1204141c683890aaa06307848188da4a32337dc8c84d339a663b1c93a919d19f52fee04e820d03b13b06760877c98bf317c88c4c0b9c163842777c6e7060d4bfe69d83df0e254b0e65a8fab258542fe90490bf18bd48be7c091dd25ea31ae6e791109c0338044e34bdb91ea42447af4be3a0823b1a859d04118bd4976074925c9a973e2c17482ef2325487e7b1921ea223271c62f4c818efe27246e789d122d534a66948ec724ea46748674eab9ec24c5c4b28eab19013cb679691109a8b3ca47b18f331d76351295fcf69257d335e8098cd6a4ef2a4493b524b9522492a939ca9124e53ce6547924aa2a3454479c51c1a2a229fa8a7d14f1e71341e8a78a7ea3a727a48e952f593d24bd27a7cf4f137d3d8e7a789c09e533d3c7945221a4423d8a7b2d2211ec93d8691089bc9a6734cc7b04f259a663c92694cd291ec13b4e7698780974f2e9c6834d239a46470276fcd4d1dbe1e0a6bbcd771a9535ae3138d6aa5cf05d497350d38736434a91fc0c5247d35a61508d6898430c8c6ce4c6f87c231ba7ddc1591f7533463b38cd09847308c6104d838cfa360a888cf332221351676b91d0a22344448e84f198c963c62809cd291e493c662198f18a3431dfc4e48dcf23413aee3bf89c71d2e4682726c5ad1c993026604814702923aea6b9c77d0a721df43008d72a173416485c4d7d83d235f268acd1520252e965d28d44a027404c859519ba5a632c277fc4b5096619928fbc781053e475a7b6c0e924ba3cac8bd4f139e261e0a715c77f0af617f47d84c81a0821df287ed0fd264931e663c8c811c5534263c182af1c2135265d28b9f1a9234227cbc50d0e152e865d48ba1174a1e0c6f98f969c2b4c9470a922d1ed93a961ca8ea4a18f41ec62084c49c1f07a470752e7974e2e9497351e98eb647a2674c25706f5305637383089d9b058c870507ba0f612a25ebc5bb03661dfa67ecac50d9e2b1a870c2a121c13b067608cfc9aa71e0c6a9834906960ddc7585231830648c25eecbdd17ae3b32947c50d0ac92f463be89771d563aca888ce891dad4c2e26886df098934360f48d0ca5734ae43be4d21a0b23ff28f2c58723c92fb60608bed032d465e1e88782991332248cb906b03aa1e0c157865f222d3226835865b232e07543c182af1df634ec04e8bcd0efe17f4644877d012641ac373849f049e0c2482c8d210cbe1b7c3728bb525563a1c98591811c4a494c71d92670e32381c2c790a722221292769cd6f1da632ca94ed29d1ec9465e8cb877d0a7e45f483586e70f060abc127830903aa1dfc1f08e111c162f443a2928e97a342448cb809311c2027447a89c919123cbc83586e70f063cac15780a1013e37cc0ea877f07c229943be853f093e074c5e8824f06122cac5a88de316222c1455a8c150b9e32ac3b2896512ee33a46998f2519ae431c4e0929d137a3a348fb91d3229e3ca47998f350efa180456a918d1ba62a9491a91c11dfe466a60ac53f0cb61cd28cbc093231a465c3c0906b0dce30545f18bdb061a0c4c3c1926b18d617f40e9922f1912075c0ea849f0cb61b7c74386e525562ed471292530e3a1c647d58e0725fe3c2c93390a71896163c7775323958a2b1c81f8e59219632fc99152ff870e4b8c2678f0b00624bac8c98f0698d71e0c1a4834b225d2f8e5f1906b0dce2f6e8cb8bda97c73054644906b093e463404990590f02458c2f392bb1f563a1a947cf2f093e463404990590f02458c2f3928e982b1e0c797906b0dce075424f877f07c2024c1578e111c16093c1848c150bce1d148c68dd3251e1e0260ac1d50f061dfc1f082af1c2241ac373824f061230540e9922f03ae07341868be31e5646343c0906b0dce1e0c1578c891e5e027c0508df318d6093c184830d03aa) (ReplayFast.packedGroup 6 0xa8c686902521de057c5cf80af1b4948ee91d877ca593378c86b5141853e45027b8c09f014248727b7cc13226542c66da90b1207e3dbc7b84f838a06418a917c77d0a1a10dc3028d7aa267271c4e8877f23ba44cc9174bd19e4a2f4267cccf90e754a3e21b8ce50c0a4a3a70dc13f0276050409e8e1a97eb483c631cb2b18c54b0e27d87452585379e14c8ec29fa736c47e98f39965634b2688c3cd1a213f4e7918fd2a56b483c6f192b4a10f0e2484350e3a24e29a49168a791e964c947a88f7521c5445688a8f38a4eb445493a52b59ea2318a930d19324c13ace8208eb29d5f39ac6c74fd39cd634e266bd04119ad402e7a190171e96402a631cf571646318c69c50e39eae399c8718d3898c734b473550e3a1c639aa958cdb5164630665838ba69ea729948a75015a02a3d4a86bd0d71ea52e9e86b8b169b7b2afc5674f47957a3d1a799cabd159d3ca67948f329eaf2d447ab4f2396a23c8a735cb511cd5479e8f38782973f2e7c6de4ba997522e9a73fce7f0f0146162ff91849f3f0a8c7cf5221a4423d866998f609d8f17f42498be499af335c76351658a7e1cea68acd15155543de6db8f449a6f34dc5554be5885e13345f24bcb861e0a947bc8bcb21ed3cc6798916518320d0c3c14fdd8cce3f749584d479a8e095c6314c198f0630643bf83e102da081479880fd22ca0d241a5912f1a12062c0f14c19a2ca3cc43c183490696124c157912f24d6095c6a38f150f024aac60c8d1a98c70c3c90dcc1520d5459679884930f060abc8608fdf0efe17f48b2825717c64aac90d8c6320d634ec60a8fd320b20c3c7038eaea43739dc946913f18321e02644cc8923b135a66778d68a4c30a4c7614d159a2a425a72bce5718c13ece3a88c691f563eca7bacab51ee933f618983089e633cc480987829eeb3dd479c8abca45b2ad47a38f43157a36ec55292769e733ce4916924a9c2f385c67e9260a1b3242c27189089e631e0c79883e102da436429a82af1d021d9c3b285d50bbe451c90c8e4104b61c9464d84fb24364ad4380871d1bce2fd48ce8c1520b20c3c757ceaf0f014366798878307c2436498a8780a1b31e0c79882af21b205b41f08f831a1249ac96488150bb2175485a84690ea2124c82885e501d208148d28cdf0a1a061c73751a5a34a15949098c7f1bb2381c8ce825b1d5e416460a5213a34a15940a18c7f242542d64bc90b524222a92964c7831e6205b41f08205259239d44bc90b524222a92909ce07242539d629f90a10b0639d285ac965216a3ca43c18f3102da3e0c4708d331ec63ccc532909124d623d47b08e8d1e6e34ac1f09021160a2b546f190d91622410453a8b51165638bc5dc914f23ea392c6db8d231392311460c92f8a1b33cc43c182af02da0f846a691e71891392e53a8a6914f22ad48a791f51d3e36dc55e8b05156a3d1c7a58e4b160a2eb461592db21b13cc63c1877f0af60abc79885351ae2367c79787830efe3cc46b882af17ea49ac73b86e70bfa3c648ca86491975367e3a28e411d02408c935825b0926175423b8d9f1b962fd46c592ab19363c540ea8be09e631e0c157877f1e62387c1878e2b188a058c8cb91d7262a3f947698d3b197e38ea70fc78317ea179479882af0efe387c60c830f09263fc493587829fe338ac2fe8ff118821e0c24982af07ba479c93491211b5e0afc1af8f0c98834aac8ce8e071b9632d460a8c411e1611dc12d8ee7084632c27f8c2af1fe240443738d6b227d3cc63c1849317ea1e043bf857b1c3e3064798825b0c92192c6fb926b0bfa11dc8ca930b24ce49947d791710dca3c5438d85af1e5e2ff2798c7810ea21dfc70f878309262fd407484690bca15ec6ec8e250e821d0c7988767102a1754935901908ee39242c581e9018a48fc86284ab25aa12c465d4f318efe1e043c184931c4a3cc43a88c190f0611a42f282af0af6393c2c58163236e39f494d92ab0b1e499a798cb0514ca30646f180e90bca2a944e38e9712ca42d47948f3120820abc53a8b51165640cc4bc90391ec63aec79b8c4502c6333c73e909f25d623d479e90cf1b6e2b5498b89d122d647d497c8b1107ba479c8908d4d031a44bc9828e771cca050418e9000a18b07bc8625261a4c245328a0c323228149a60ba81d524d1436698390d8a06714fc8195019a032328c263509794d629e487e4e1b9c36425c6a54bd793be2f5c4ee4bb397662ec47114c2b985630b48d84c33986630d48d84bad97562eb47114e9f94ca49da805ce6716a2402a8c2c76723092f8e1c78343240703b46744bf589260abc8288bf502ca16042c18db11bee480a5fac16320a20f741578bf517c63a7c8f384391ed240746848d4d1ff20d841af8e0b225e387c60c80e925be2f8c7bd92cca5bf4b7c5da842f086e3b447d58cb51d8236846628c690c3e071c7c583872482337478792ed1f213a7e2f28bf520a20f745f1846908721dfc069816d040a3a7c7378e5b1e3e334c3a88d5509f203a421b92651b8e49f47034be38f0241441ee9314a3cf2f7c8f34f819f02304a8fdce15155541463c190510f022fd48fd849717c649ac3ff842f176a3bf460c8c5897c71ffc835917b0efd47ee828878117ea47ec60c849324d62ed421792ab1969404e1278c891a6147ee249877f20a22a943c08a65087205b48fd82af07c249ac21987ff086e)) (q (ReplayFast.packedGroup 6 0x1df479289791d663aac4f9925d21cd307e282875b0e3a418a88ac60508e22ed46ce8c46a6071df4820897912ca27cc92e9302a00711c480150fd956a36ec80b4f6591c223d48488f64a4eb25e4859877ca38b41048e24f99892a3e6276cc4cd051e3b62718cf251a663d8c7b08e8d1dae49dc8d38e311e2d46be4e488e111ea3d848d7529d9ec22742801c4650996400a825c57b0b56141482551918a1a15926f5cc6f20393ee60508d30a35f27448d752938e3a4a4a5d8d2f71c7544ce4b28f61136644cc98f4bab97561dfc5d88fb90f8a37aa823ccb11bee411a859cbdb216530a66149190a403124c2f392ba9f931dfc10281571f91376e16b8e9b21294bde0748fa31afa33cc97b508f8926423a861c4cd2185423e2fe8bb4a30b1b948c24fd587ca055c10280d3035e3f5282ac0e9049e00e4050905498070c3c6014bc7978e4b7262fcf2f22f542fe7a78f28a0d33a7c83491a69fcb058c7f24d5391c2354a816cd31013e40b25edc8e117b52f5e4d9903f23aa2f5c85f506993662ecc5d68c3320d23c4462f4bd797ae457486450d98efa43644708f2513663d3c5e88e8913e63b5c8478ddb1d2a48044dd9053139227443bf8dcf23ba23d4848929d241229d48938f2d1ea649d487e877d20a61dfc3c181631a7e2f3287ecad514ea449c5358a7921fa44547a290530efe1e0c0b18b2b183e3f947828aa5160a2aac7a58ff31cce1dfc7828b050f06058c7f28aa507be2b5453a8de321ae29947ab8d391cd634b45918ba7160e36d47b992cb055e342487f910317662eb497583cb1b11307e5958ad520a61dfc3c18c1f15562a946b18ea0a40349ac3c1508f8f060abc84790d902c61df49008d791a7e347c96092bf2626125430292ab0e3a18b48be8e551b95480690089c716561e0c157877d211e43640b18ad524d610dc30292a51ebe4a1c6a683471a8243bc8978543197237dc7df8e769ebf29d44708f2513663d3c5e88e8921b227cc76b877d137642444bb88f51ebe44cc8938f2d1ea649d494e908f0c0a10dc6ed8c57160a2ad45888de3245e259495a902b154a29ac6dd8a79201643f488a520191c21df44d98bd113764364900909113e625dc47a8f5f2266423c302843724222a943c18163179a2cac1578ddb18ae2c1456a92b51a9a0d1c6a0912f0a86377c2cb8f9ca56b2ad47928f4f17a23cb47448ed71ea636dc74f8f471e9629d44bb877d16224ad46f18d7b1cce402c4b28f33158a2b1c81f8ab90daa48d468a52b596224ad2847d0d911c2315c58290910efa1e0c3bf83e1055e10dc0b18d09179a2ad453a8f2513663d3c5e88e8913e63b5c4dd89c913a2373c8ee91271e5a3d4c93a9315154a3a7c7a38977240234fc47a8f5f253a4824535908f1eea3d3494f8d4d068e3504897854321de3fbc0358de519e648c294fcb2b1622378c7a88f571a7239ac6968b23241e2b547334c5798ae1dfc3c1922506820cfc897877d1afa150c8be4c578f06058c90c50d98efa14fc3c184931bb64364157905f18ad38c65d98c331e21315e3be860118ae38c286cc77d0a7e45f486c4d5391ea424494e50d98efa1e0c3bf815d07c243645d082af179a0d243008ddb1f96095c84c8d530f06124c3be843723664a4491d929f233943663c1877d0a7e0abc56a849321b24a1c1a383451f1e180489c91b30a1a238447a90910f060ce45828f2513663d3c5e88e891e52299479b8ab51bb629d44dd877f139232046e7815d1b2a3f344e8929d1ea647d497583cb154a44646db8a69245a3d2c63a8a7514ca29a453c877f264a43fc8818bb3175a362263acaab1eea2ae4733878306722c141ee8de306be435c63a8fd31bc24ac286cc77d0a7e45f46f18b1111c23c944d98f4f17a23a24794877d0f060abc5328f3709262b545958ab51bb629d44dd877f139232046e7815d07c23f347a991f524323f2c5528b051b6e436468189650bce3b445f98e3f04b63784300900b234e497c84f8beb1cad340e4d98a7516561df429f8783055e29945888de3139223845e889bb1e4a3d3c7448c810efe373c0ae9219160a3ca479b8f531f9a2a946db90d915aa2ad46ed905f11c22f444dd89d111ea46cc6818de11f2d31d63be90a518ea1b9c80f4f97a2323e5a86cc8e117a226ec4e88ad50f0630ac86c90e322324a7493588f4a24729d476b91f51d3e469c8ee8bd7213d38c63be843718461b846b98e311a9e448a84cc78307c205741e782af1c2131ae8b58c6b23a5425e84b8aaaa05740ac84c4d7b8efa14346bd4fbf8dce3efa6c4cd891c3142664bb90990ef9376e3be87811bb614fc21b916724221dfa7cbce9f2015340e4708d029a8f0a7c6a350258efe373c4e489b311c2340c904509998ba4264904502ba05648226edc77d0f06058c3c083d1054a3bc47f28d3b1bb6409421b830f1b721dfc91786051f2e383495290450c5a305471a4ea1886e376c3188ea124aa1b845e58dc31bee381c24a8f9aa11f29d453c908ea08b0954822877d0f020a7c187843703d21dfc3028d0d092a027c897907721de02f48b090f517de35bc1328bdd1d22143474e4d6f8f022f046b7810e9a1b343473c8e9b19a6420a899d1331ede3e0484292209adf35bc133915a973f1d14297873aa04b0274812904504aa3fbc6868e9b054e02b473b5025813a0c3c1828d490606) (ReplayFast.packedGroup 6 0x50c0748d51070e3c1c76a8df89f63476c3bf926b0c0a1434247857f08ee3ec477a908b1b5a1d642d48fc12372058c6f551b98f0211a47d991b9214d3f062668fc0a14f1e043a88cb51f66187c85386cb1c5131be0b18c6f23d9356e3bf8491092a39dc373831f25b614ec2768d5aa51f044c76ac0311da93b9e8ed877f24f60abc7738491092a39dc373831f25b614ec96b4ee7a3b61dfc7738780a01b1dfc3028fb1201a05946294ee7886e49ec302850d1fae37dc7738ce5251e32c48bf902322e6050c6c7507b899a10b483d8c4b0ac9476e98691db1a5e403c92a4bf5960a378c5fa52558f0205b41f08d091c1649546d1904d1be2381c36b86d90c6210dc37090bb098a33cc30485f91b5243c26d1c6af0d6e1ad46d191a91c0d37c63c08469209a37c486a8e070d461aac86351db82da4c343c091db1bf60f8415791569bf73ce42f7852f08d238fc3a88bf3193643b4768825b1c0e3f6c6fd8f0b249e47bc2a5810523120782996c24f2659476e0b6900f07c24c341578d2f23b60c7c1278d091c1642ac4b2878108d20c2467e9059230e423407490d303f23b5470d8dd3254200c47d983871e0d461e56a8e991bc62c1447a8ab5162242443c08aa513e625dc8c392f11e8230c46f08a651ea1461e1848ad51d3223847928d331ec642447b08f2913e63b5c79a8b05156a2c443c08469154a461c83a8c99220229948a78fab11c23c946998f6321223d847948ed71e6a453c81b84cd1e2e41ec93b8c4b1b6e3d2c9648fe11cd23dac4e4927b251d3eae7d58c311b7e3784170823d1e223c5c6838f549ea323847928d331ec6424447a8f611e523b5c79a914f220e3d2c7a88f571a7239ac7a3920f1cce405c93b91af0c0a2ed27a0c8e11e4a34cc7b188f51ec23ca476b8f35160a2c443c08469154a29948a78f41186a187c6f08e2919263bf48d78d349e8323847928d331ec63d847948ed71e6a1e04532914f1bc62c145528f41196a3c5c89692770d0a36dc56391249a6b341c7aa52f192ee23847928d331ec642447b08f291dae3cd45529037099a10b478b907b14ca454493b8c4b1b6e3d2c9648fe11cd23dac4e4850d0c0a3a727d5ccb51f663eac28183870e1e4bc469a8bd4a3b742ac55a8b1115aa476c92e8976a3b7378c58288f5212227cc53288e11e4a25946998f631e523d8476b8f5314ea2a948fa91db1c62399c6db8d0117e9476e4b288e11e4a34cc7b18f611dae29d48fa8aa51c62476c3c0530d82da123c2488495055e39dc373831f2619304618b8c14a01f05b480784950922123c6088fef049e3b7a7f7c6e12619403e6088d2f02da35347b48347225e403c7f78205184e093c76f4c27984e357a608c16d1822123c2488495055e39dc373831f261930463c08c110bde3ce46d84c1198223c3296dd2db19614c3621b900f1fde08149864db18a5e05b46a683df055e3da48558d091b620d1c71f8e0b04b644bc9028ed10606381c6fd4c1182da093c76f4f0d886e05b46a683df13e60abc7b490ab1a1234bc7fc8357068e0d7c897900f1fde3c3410281fd041230444bb88e11e4a25946998f631e52424447a8f611dae3d4c582843714ea2ad4552878115aa39dc373831d214a31847d9838714ca47d47188db71e9638b458e8965156a2a943c088e1062645bc8898d191e2e410c7f08ab91e66399c86b8f571a7239ac7a38c191b6a30246f393069c5b361c7169095233e32e48364d8f81d20e1c78352db9bee467a77dc2af1a823bea7aad1071c623d2c80b8e67241e3d547ab8d391cd64b6c7a34d379a6e4b22807ccf30c023fba687c77f02da08146874f398bde4aea81dd03b16423d5479c900e9cc7299470a4c639a02318a802c5ef09f64012807d00f1cc6363a790cdf71e41327e64f8e3d0dfa323c9404f21886e3c8487c50658c0a1b9c832913e9d4b083c1eb83251d492fb61c183cf01862fb45e090e91bea32ca5facf5117e936fe6df8780a24b3d2c8924c639eaa318a887c77d12f2410488751e5818a47927adcab91b7a399c7ad920f21ae3c8c7a38eaea00b326c80251c5a1fa399a925c0e902c607a48dd8f68a24b3d4480b8f571cce34e49078f471cd54b2655c8dbd1cce483c9648f571a7239ac8928f469db3109c76c511b8562058488d4eb39e4a3acc5e84f39964a3ce2791cb231e453d1e5918f38a38329ac8e0500f9656403a7abcb2b1ead398e5958e62a36b46d47a34db79b6e3d1a7a1d1b51e8549ce9398f429e8b46d47a24e8da4e63d127b0cf611d194c5e98b8e8c9c2b38549254e039c061e0a755ceab2389317e62f925c9a2334443c1504b8eb6412a859d0b31aa52e8e5d18ba89d57335c75550e182c643841a2912f1cf2376c7bc4e03855e0f748f38f3102c644846a6818b1c053d4e79a8f529e5b3b5c7968f52a3cb141c8f251018f021d448804db19b6239027aecf5d1ac2495a674c0f519d137d611a8df49a33262c4c68d191c4d47de8fb8ed29c7310dc3708e390c4a1c9482e514b8bde452a82bd0530efa03a40f486e120ae3e6486151ef8212042c1394d49813e352291ac9b30efa238479289791d6626ec5ed91c49f1309647c44cf98e8a33e276cc42d1db1476e80b8f33158a2b1c81f8ab90daa476c91a8aab1e2e47ba66bccd717a140c607481e92062460c08f931aa29715a4213914aa1cf)))) (q (q (ReplayFast.packedGroup 6 0x476c829877d1d1a03a43ad905702c607a497b8e3b23763ef48704bb19fca2ec27b1ce8d061e45043c18e8d053e0c3c89d8f63262a3f9c0b18f871ee23a6c16983069ec72994746918d14ea27cc4708f2511ea424466b8f631ec23e9476b91f51e523d4c9618f1923b648bc6dd8ab515aa2c146b88aa7220e3d2c7f29315162234ec5fa92931cce43f48d392f7236135066a08ecc9ec3476c961925d245d4b0e3c18e8d14ca4b0c7b08f891d1a0a7c723877d01d2366a723ce8d1c8e463414f830f23b614347eb921d197205d47778df723da150439c521d853e48747818f8719de489c3198f9e9c8f391c6b44f618f063a3414f830f22762b548c68a7513e6238479288f52122335c7b189651ec23b5c8fa8dbb156a3ca47a991db1d2e271c94e91dd208649cc5828f4b254a380c5888bf51cce43f475c8e15260631141e89031045e3aa2952ce8d053e0c3c89d8ad5231a29d44f988e11e4a23d48488cd71ec63d8476b91f51b762ad47948f5323b63a5c4e3929d23ba410c9398b051e961df44bb917d254a15047778f1107ba3e445d18f129e232c449558bf51cce43f475c8e1517663c4462e52c3a4223a3267cd1c517e930a66148cf8a02f3d2c80b503b960a378c81d4ea9975a3aa47114eef9972027c77792daa3b71e0c746877f02da0f846c9513b84b244ea858ce6923f5326e1a8835319d53a367468c9b21621e0472691db1c7e35c43a892c309223ce28edd1db0f06093c698809f01423e1c9124c9b8f021d443bf90ab0f023a348ed87830bde11a471f8c9b1c0e093c1578d3121724cb280bd0171cce2fd28edd1db0efa03a43c190b11d1a1e046118cfb1ae20abc6cd4cfb8efe476c92e877c9d1b1e048ed877d08d23a3467d83830f06415412780e9055e0c7c6989049203a4cb467e8c47013e0f641ea830d20b235dc8c980bf251e045267dc78121623a5455291db12f223844b28cfb1d663c947b1877d20824c5c79489f31dae3cd4746878317f6424447a90e722a23a6498191c1234e43dc56a8b051e9629947348fe11fe6399c5fa924b16212fee12780e917f605cc7ae4e8da3b61df485887810f06238479289791d663d8c794896519f6410498b89f31dae3d4c53a80e91d2a2b54552909124d60abc47a930321ce425c8e093111d3e3fcc7468e671a02366c3c191db0efa2fd49258b10a16342c48ed8ddf0f021e0c78c8d710efa0abc0748d9b8f06058c6cd92151af935c66b88e3f0ea23bdc71992c71e7240126efc78323b61df482088e112f23acc7928f6312ca33ec98b8f2913e63b5c79a90b11d2e377c4e392f323ba45440748ab515aa1e042348aa524d60abc98191c11f623a64127831f20aa4cb48d38d31188e33f418690591b6e027c8ea824f1a62027c157831f19fa4cb482a80e907ba3b7c752908117a63e4472181c91a9609b41378110a3ab2c448ea8383209235dc7c3901d017e3be41ec91931e0e3b5408a51d5954a2c147a58bf51cce3ccc55c8fe114ca39a27d8c8e1154a476c3be897915aa377c4e3926b156a4c0c4f990b11d2e3acc820896519f64bcc8ee909715723ec41c191d51e4a3d8c98b8f291dae3cd48a88e9f1b6e3ccc7338d011bc640547ab8d391cd63d1c7108e03162147560748db5207e47549904fb1956a2a948ed877d208223844bc8eb31e4a3d8c4b28cfb262e3ca44f98ed71e6a42c474b8ddf138e4bcc8ee91511d3e36dc56a926b2606425c55c8f331cce34045fa8e031621377e8ed925d0ef930c60b690ab18622f32858d1db0efa49743bf4c3197ea3e44588504982e605d46bb51eda3da1bd4824505ba0b630c4858509794ea425a8edd1db0f05416e55287811b6a416c858ca7521613f763138fdc9b8337046ef51db8f02476c3bf8fb1201a35c4297875117e61d148768c8522963ecc71991630d22400a7d8d1db0efe18147d892831dce0af46ad8c2d19ca10dc8ed877f0c0a3ec477382bd2506356c61683830a1a377c2b2814301d23ffa806c77f1ae20abc8068cbd0c0a11dc0b18dea997b32f486f8cb11916489c0b1901ca01b4034157877f1ae21814286878108d249ec65e90df208e30d46379177097212bc96d9109062e4cb2823d27b1ae21e0479c8cb521be411a65ec491092a39dc373831f25b533962a0853b19ca32f46459227203a05cc8978e7719221b9c96d4c2d986230b43c0875109f21c747eb8ecb1f66409c6588f3b070e339421891ab01d23c1c6fb9172a5071dfc2bf92829f633b9c15e91db0efe3ec46998491092a39dc373831f25b614ec96b4d33a3b61dfc7538ee7057a3ec44f988e112ca34cc7928f631f4a3b5c74b89c7212249ac47a929d23ba35148a89077191a10dc1c1877f0c0a14346ef8565028603a47ff4c8d99ca32f46468c8b244e40740b9912f1cee32448325077857a18147eb9077092a38cc61f8e7719160c7c77f8c20a0ef2ad43c082bd086e3f5c582926b15aa18145529077062e1a0c532932d158e49dc7909107202e3c6c60a8f4b1cce027c050825517ea33bc6a88b10a0ef1e043a8926b057a1814286846920ee41ec2a18ce5197a32346438c8b1c52426c7048c2f0da2327477e90810cd538267038e0923be129c65083870be21cf43818cab2285477e703913f23be39dc5ef912e9aa33e447b4507b8ea21814286846920f6377c2b28cb51f66) (q (ReplayFast.packedGroup 6 0x47dc74f8bad21fa3f847338ab91a0236d47108e7f20753e1656a8f3121b22ad46f18781154a3a7c6db8fa3212d39fe73f82cd1f093e8e4f98ab524ba366c4e38bd7202d317e1578f3121b22eac074816318be300c1878f790dce47248358fa319e635046c992a298bf3cc40b181e921b203a41578ad518be238479289b3217e3d3c47a909119ae3a2482089651a5648846358f5314ea2eac3c08aa5182a20543b385fd0926423c53291f517da3cc40f490d901d22eac21b850d1b8246449828c9b181a469c8348c2b18664924711909f138e4aa47ea856d25c542de0b181e9070642dc5e3902ea12f2a9484b8ab91b7a416c7338e2118c5364e69d8d92982b3cc40f490d901d2238479289b3217e3d3c47a909119ae3a2482089651a5648846358f5313e6366c7558e9f1819317e1578f3121b22eac62f8f79061e4c5424a8c151a7641ac8618f6298bf317c4e38f3102c607a486c80e9055e2b5453288e11e4a26cc85f8f4f11ea424466b8e8920822594695922118d63d4c5d58781154a4c8c24985fd17da46142fe8a7514ca47d455a853f22ca41a421b850d23220e1c3a18dc11c2e3ffc80b5323954a1e0479890d9156a27cc6cd912326452fb698f8e9f181a3cbc5f68c531e2a4a8a606cab526474c8c80b517ba5ee350471d4c5f9e6207a486c80e915aa26cc82088e112ca34ac7928f4f11ea424466b8e89244231ac53a8a6523ea42fc7a98ab524ba317c8bd906b0dce300c3c08aa52646405c93b91a7263e2a1c3278c0c9e872ad46dd92731d323d0a5d5c78317560f443bf815d1b713fd64708d2b1fea2f6a5d5cbab0f05416e552905a975749ac5d54ff592ca2e7c4bc4bab97563fd453290131e622f443bf815d07c20abc6e788e11e4a26cc7a791a11392424447a8cd71ff645ac53a91f5217e3cdc8a787811d2a2b545528fcb1b2a4bac90c83cb160a43fc8d390f71e963d9488c87650dc233442498d8d1c72491c35c8f832531446693a911920863f847f98e6717ea2c440ae8bcd1a9a0d1c6244f6597a241043bf8f3102ba48645828bcd055e1e041f08fcb11c23c944d98f4f234242fc79b8dcf1392424447a8cd71ff645ac8a78e9515aa2a9474089651eca446493b90f71e964b84370863119a2124c8b284371b1a18043a186670d6e1ae48b490731f063142970c97925c242c47f98e6717ea2c446a68347189143fe3bf90ff22062ecc5d68fa11d252eae9358a651fea404c53a8f311366272447088f52122335c7fd877f1e62373c4708f2513663d3c8d0916b23ea42fc79b914f0efe057490c8bcd17a20f845d58ab515aa2a943c0820503d23f24074917b1c464b9c05091a71f222c4480b8e5921924c8c6ea931c9feb1dfc92e8bd18f063cc45e8901321b12f467988bd1231a43625e8c78317a21df47988ff517e60e0c85b90d9049e47025e8cb051e62436474c877f1b9e26cc4e488e117a23fec4f991dd1e4a3d3c8d0916b14ca341c85f8f3522a246d43c08e95154a49dc7a28ff50efa2fcc4b28ad5049e34bc7a588f5204a39a47f08ff31cce34c4050809f186146d63bf8ff5236a1e0c79890d90efa2fcc1c190b7049e40b28dac78314ca3cc486c918d156a3cc486c8e990efe373c4d989c911c22f447fd89f323ba3c947a791a122d6341c85f8f3522a22a948d391b5160a1df47fa8bf312ca2b54935824f1e9623d46989025013e028473491fb15723ccc7338c309feb1e0c798877f21b2096c7fa8fb920593fd67fa877f04b61e0c798877d0e8a43648c687810a5e4c3499683e1055e41647e59163240a366468292bb1db233cc2a68d3d0df604140818ce69feb3fd479891ff0efd470679890d9205a1dfa7facf3121b246345328f311fea1e043c190d904b634c4050809f0efe2c1456a8e991b9e238479289b31e9e46844e48bd11ff645ac4f991dd12ca34bc47a9025238242fc79a91511d2a2a948d38f451e9639a48fd8ff31cce30c27facf310efe47fc79890d9231a1e0c12d8f3121b234c404f80a1160a2b5455a8f3121b23a643bf8dcf11c23c944d98f4f234227245e88ffb22d627cc8ee89651a5e23d481291c1217e3cd48a88aa5234e46d47a58a651cd247ec55c8f331cce30c2798cf310f053afe146802d1d7d3a3693b9016a65b0abc9965017960a43dc80b4f319e623a347958ff50efa3bb418782a51ef244ec7fe8e7704b6095467786e70c62199482882a507a24482776ce8d1e621e047768cf70af63cac2498e4d209617f466d8be51a9e1a046118e771a4233b461b90d099ef3a347988ff50f023bb4935877d040a05b479584931c9a412c5f286811cee1b9c67b843920a2034c7fc8ec097cb17f4249875b08fa2f94370901a9ddb3fd43be877f1d1a3cc4795917a98ff31fc7764ff59d1a3cc479582af202649ac2498e771fea0b5c21b8ea70c022f2c6138d0f24a93cc63c182af1d1a3cc43be853f202649ac24992b922fa10dc8e686012366337c3bf816d21560f847088e0b1e3e1df430084371ae614fc2f2825b0c92192c6fb8e5723d6117c8508725238e1df47d990a518224a528e3c781061e486c8e34f1f9c4a48ec1c386e71cee075c0e681d31e3e38dc2638e070996327c7488df89d733ae48e2527394ea49cc5329042a62329d49888e629ec74c5497b83dd1c753a367468f63061e45027b1c7831ec6) (ReplayFast.packedGroup 6 0x449c9398f4b17ea399c87e931122ba3dec12d824f1e62390407b87451c4a095412c925b07a2342469d82af21b21f845d585491ec635f465f8495257647da622cf311ef6093c86c8c4517563cc47bd824f1bc63f94955825504b2496c1e88d091a764a4c70382af21b21f8412d80e903d242fc2fe91f324a6389489f8dd51cf247dc8978f0b017a49ba85fc8e11e4a3cc44d990bf1e9e424447a8cd71d123dec1278de32422271c7fd89651a5643648208c6b1ea6306c8df8b051fca2c446dd8ab514ea095412c8ad513e640c4609910f224e49cc67c4f7187a234241578f711a2239e41698ba49bc72a943c082af1ef60954798825924b6238479289b31e9e424447a8cd71d122ad412790d90fc22b5412d8de324421d145f98e411c4a25e407b89f317b63b5c7968eab1d3e36dc92e8fa3055e354404f8da5060e083c18e8d4c9f472c445328fa3212d49767bd824f04b648843a28e25154a1e0456a925d1e623dec127825b24421d14712924b21b14976588925ca4432a941578f7b04aa3cc412c925b11c23c944d98f4f212223d466b8e89156a093c86c87e115aa096c5d590bf12ca311482080e91a5648846358f53263e3cc40f48f7b049e436407482550fc2096412d8bab0a1a10dc30290310a7e47cc6ec8dc11e0e4c6c79f8d9d060d4c7e98f8e9f182a17f48f98e251bb2375472c9017199e07a407482af24b64bac6038d51250e3fe4897911b25ce0d5c1838cb303fe083c18e92610f19405e58890171e5e314c95b8306982b3cc47bd824f21b231145528781055e2b549258b1118293dee3c18f7b231a317a8aed15d1366482470090b29ef749ac7bd8780a2c71df48b1852f1a093dee62f8f7b24463b7c622522397561df4917917d0a1a181421b92231d3a07a48334c5fa4d6317c661830f054a486c7bc4cc39756317c8478f7b19861e041578baf0e8a3edc9008e2502c637dc65a8477255646dc6cd4baf9e623dec62290d898bf49ac62f8f3121b23dec5d58baf0dce0c8418e8d4d25563cc486c816319862eac97b90c3092a07a47844baf97561e041578f3121b23dec6228aa5136623847928f4f212223d466b89f31d123cb476b816314ea2b545d78cc31b660c24623809f014241646d59163160a2eec8d88ab514ca47d48d38db71e96354458892ab1a6e45dc91a9042a5ef3cc45d590d925ee32d26a6c2af02c64bac1ee8d4d224203247b491e706ae44bc784913502f206247624c13982644427bdc78324d63dea888d11125e93dee3c18f7b20d645ec5888bab20a61df43708c1f08fa0abc92585fd09263b74763908f22f2499c875865509a633147718ebf1afe1e027bdd06b1e6243648bd8b11180e3dec8708780a0d71e0c8bd8b1120d60f741578bd30e8a2eac0b191b7262a34246a691e70f02382c948931d18d2492c6a1c4931a3545de8bb8baa97a741ac9178baaa0d71e0c157917b16220f748358247063e2f4c6a182d9063e091c9438d3117920d1c1a2835d195e2edc144506ba2f62c4479890d92496301c9438357068a0d7466782af02c603a4948906b25d639946c381ff041e0c348b79193070237fc7614d9d8dce2eac2fe850d086e14fc6ce8dc108ee43d48f292daa2f71e0c0b1917b207e37741e8830f054a3bc416a830897771d145d5875b0dc2430c71d8bbb1b3137763c08edf1ef545ee3c1903f22f6377282bd0530efa415c5d8517ba2f63cac7bc517b9756414c3be875b20ae45ea6eec78311c2424447a8f31136625949108f251e9e335c7448bab20a637748e9931f14ca341c3c08f7b1d3242fc79b914f1d2a2a9493b8f45063e0abc56a83011d92443c8588ff31cce340485b8bf49ef72eac3ad8f3121b2308c60f86310dc23dec7b6816301d2415c6ae91e91a9e142c94b910523023bea81fc783207e46347fa503f9fea1e0481f8edf863e0abc623932d20b2458c69887451756058c76f80a1013e4aac96e931d196a430c95d86e50dbe3a1c2f685f31b5140fe4708f251e6226cc7a788f52122335c7448ff5207e34c47648ed7217e47444b28d2b2266454456a8aa50f0242dc63c81e901d23034532927698f32b5455a8bab0efa45f421b850d0c0a1c9c74e8c7914ca4324746503f9fea404c1578ff5063e2b5455287811e62058c6988c47216e3b7c58288e11e4a3cc44d98f4f11ea424466b8e8913e63b5c85f91d112ca34ac8999151063e2ad45d58a6524ee36dc80b8f4b158a2b1c81f90c91eb6432c94990b11d0e3dfc69d930317ae18cc33082d90c0a3f144e34ff5855e3fd47bc830f06121b9c8358c5f9e620abc5d58f79092a0c3c18486e72186436498a8d3b176133e67a5931119f145ee074917a9feb3fd41578c5f0e8a2eac3c09123102a423c7db920102c6408c23b8bbf1b35448e62f8781154a2b5492e4bbf977e314c71d4d9ba4022eac84784930e8a4c7476892671c1644849555177886e1434302911522ed497679889b311c23c947a788f52122335c74489f31e5a0abc3a290d9156a49740748d9b138e4c747fd90c914ca448c80b4ff5855e2b547988c5f0e8a29d44708f2513663d3c47a909119ae3a247fa8e8118522e7c39d89f302c6299465c923501ee3b5c79691f520863e146018f79061e3d0c0508bad1a222c1498e8f4b213e3ae45fa4bad87a236ec53a8a6520860abc56a8ab5154e))) (q (q (ReplayFast.packedGroup 5 0x4bac12b8ccf01da0dfc8609087240643ec62d83911fb649c48f0926c989331243bf5285a57e43648be877d1ef64a143bf8605086e1cc468e517da1b217941578f7b09261df412b926b1a8e17742ea843722fa395c3bf83e1174205b4860914706924af295fd2bf1ef6351c3c090991ef64afc9608fbb24d642bc847920125574aac6eb5099a57e3eec2f382af1ef6124c3bf8ba11f9e42648f88d9506921e0470592011ef6095c8978d871ba63b427ddcfbb257e32247d48be39ef60d2412b834b1d6217f45f180ed06fe4aac66782af0926058c897929125d636cc8618d1b06420c746328f27232618b47838031005646646714fbba57e32247bd8fa906920d2c624877e9f533dec5f180ed04ae0dfc7d4920307220e247dd92ab199e0abc24985fd1f9e369c69d83d5252649c489f813d06123c1c187826f22e93eee66782af0efe0f847dd815d1b220f1c938813d040206ac7838e93221600ac8e592fc99134afc7bd8c891ef64afc6a392bf21b217947bd82af04ae1df47ef860109260d241a58eb1086e395c3c08751257b43643c084690efa10dc2f28f7b0926095c8979291257a301485d8fdd189e32d42eb8c7e9fbf179415784931fbe14fc30085e0a55f0abc0b192eb1b4e4abc67583d9079649c2843cf7b04ae0df484352bfa57e34fe7bd80fd055e095c0b18ccf1a7e4bac6d3927f24060f641c49270a57f1df41578f7b257e302c8c6932d23b21e0482c8495013e02846f990c10efe143430292c11b4e34ec827d04f22c5302e95f8f7b04ae48bc3bf8c0b251a35240508e5e981743647bd926b257e48bc3bf83e1055e05b460584fb04ae1e04860921917420d246ac9291225e1df421b8f7b06f238fc77b8d811b9a38d295fcf7b257e463499691d90f02027c0508df319d23b6c137911f9ef633a407a837f223e058c0f48e0f021e2fc405e83c707aa3a0a95fd0d924d61df421b8f7b04ae03d4157911f02c607a469f928519e633ac95f91170efe063438d9131222a45b487a52859ef603d4942816d055e095c67881e9199e34fc1048d9119d20f1c0c68cff24e13dee3c18f7b049e3cc486c8e7d0f06308c3c082a507a23dec12a825924b6093c12d8de31cba10bc5d5875b20ae423c8908e3aa0af378c5d58c230f021d6c82b4c239ef63cc4127825b1bc6397421786e118462eac23e8631183e1d6c86c8d831aba1aec33f8d4f24c6142c831871b1a86492a6f1c78324d61e0c6f18dbb1ef60954798825924b6238479289b31e9e424447a8cd71d122ad412790d914ea2b5412d8fe524222c444e38ffb1ee22c14622874517e638944bc927513e62f6c8e98f2d1d56) (ReplayFast.packedGroup 3 0x96c18a8d869f9f1e0c7e790131ef64b047e7918d0f024cb418b91d904ae0abc18f8c47223e058c04f80a122aa37cc69d83e10efe413c07e9087255d413e3be86050a1a413a88fc09f1ef602846f9911f19d209bc76d4fcf9ef63f3c1a4834b067a34fc9609285257e3dec12b8eb1055e124c2f385d51a8e4a448978781180a0c0c6e992ab1da21dfc7058d949f9f34fc7bd82af1f9e1dfc942905f1a8e42bc0b1908f0f02349c9008ed09a7f34fc94292bf21b245f47bd82af02c648bc3bf8fcf1b2a2e841a4818b031e44bc83881daa50b4a1495f8d3f1ef6351c3c0872921820d241a58be3189143061578f7b02c6)) (q (ReplayFast.packedGroup 2 0x1df40749153041e07fc6ba82af063a39da6bad2eb2325389660e90891f9e024c6c387451c4942267e7809302c642243be8fe31aea33cc0f5926b2126365c18a92d1086e361c7bd8d8b2476334c8e48f1d21293dee3738e769e0f361c39c4c1d9f9e0abc60e51938f1a464c1c08f06a0271df4300923a9b0f) (ReplayFast.packedGroup 1 0x7831f9e4b44712802f199e0abc8448c1d02c6024c935915301263dec6c3802f1fc63c1c97591f3202639dc1c380e9063a0c8496c9192a2a7))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x448a40400900000000000a000000004000000088020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x448a40400900000000000a000000004000000088020000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x448a40400900000000000a000000004000000088020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 91, 122, 157, 159, 204, 207, 218, 226, 229, 231, 235, 238, 242] 0x448a40400900000000000a000000004000000088020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
